import Proofs.Aeneas.Elab.GenTypesCodec
import LLBC.Import.Meta
import Proofs.Aeneas.HiRel.StructuralAdts
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.CellAndArcHiRel
import Proofs.Aeneas.Stdlib.SpinMutexHiRel

/-!
# `#aeneas_gen_types` Elaborator & Layer-2 `HiTyRel` Synthesis (`Aeneas.Elab.GenTypes`)

Completes `M74` (`Wave 4B`) atop `Proofs.Aeneas.Elab.GenTypesCodec` and `GenTypesDecoder`:

1. **`#aeneas_gen_types` Command Elaborator**:
   Emits user-friendly Lean `structure`s (for non-recursive `Struct`s), `inductive`s (for `Enum`s
   and `Box`/`Vec`-recursive ADTs, with field accessors), `toCarrier`/`ofCarrier` bridges,
   `crateAdtMap`/`crateAdtCodec`, and `TraitDecl` dictionary `structure`s.
   Supports both `#aeneas_gen_types myCrate [as Ns]` (zero-`unsafe`, `compile := false`-compatible)
   and `#aeneas_gen_types "path/to/foo.llbc" [as Ns]`.
2. **Layer-2 `HiTyRel` & Typeclass Synthesis Helpers**:
   Combinators over `structHiTyRel`, `enumHiTyRel`, `HiTyRel.iso`, and stdlib containers
   (`Box`, `Slice`, `Vec`, `Cell`, `Arc`, `SpinMutex`) preserving `HiCopy`/`HiSend`/`HiSync`/`HiPureDrop`/`HiAgree`.
3. **Silent Kernel Sanity Tests (`0` `#check`/`#eval`)**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open MiniRust.LLBC
open Aeneas.Sym
open Aeneas.Std
open Aeneas.ITree

/-! ## Section 3: `#aeneas_gen_types` Command Elaborator -/

section GenTypesElab

open Lean Meta Elab Command
open Lean.Parser.Command (structSimpleBinder ctor)
open Lean.Parser.Term (matchAltExpr)

private def sanitizeIdentStr (fallback : String) (s : String) : String :=
  let cleaned := String.ofList (s.toList.map fun c =>
    if Bool.or c.isAlphanum (c == '_') then c else '_')
  let base := if cleaned.isEmpty then fallback else cleaned
  let base := if base.front.isDigit then "_" ++ base else base
  let reserved := ["where", "with", "let", "in", "match", "if", "then", "else", "fun",
    "def", "theorem", "structure", "inductive", "class", "instance", "type", "Type",
    "Prop", "Sort", "end", "namespace", "section", "open", "import", "private", "do",
    "return", "for", "while", "break", "continue", "by", "have", "show", "from", "at"]
  if reserved.contains base then base ++ "_" else base

private def mkIdentSimple (s : String) : Ident :=
  mkIdent (Name.mkSimple s)

private def buildAdtNameTable (krate : Crate) : Array (TypeDeclId × String × AdtClass) := Id.run do
  let mut used : List String := []
  let mut out : Array (TypeDeclId × String × AdtClass) := #[]
  for d? in krate.typeDecls do
    if let some td := d? then
      let cls := classifyAdtTypeDecl krate td
      match cls with
      | .userStruct _ _ | .userEnum _ _ =>
        let base := sanitizeIdentStr s!"Adt_{td.id}" td.itemMeta.shortName
        let nm := if used.contains base then s!"{base}_{td.id}" else base
        used := nm :: used
        out := out.push (td.id, nm, cls)
      | _ => pure ()
  return out

private def lookupAdtGenName (tbl : Array (TypeDeclId × String × AdtClass)) (id : TypeDeclId) : Option String :=
  (tbl.find? (fun p => p.1 == id)).map (·.2.1)

private def buildTraitNameTable (krate : Crate) : Array (TraitDeclId × String × TraitDecl) := Id.run do
  let mut used : List String := []
  let mut out : Array (TraitDeclId × String × TraitDecl) := #[]
  for d? in krate.traitDecls do
    if let some tr := d? then
      let base := sanitizeIdentStr s!"Trait_{tr.id}" tr.itemMeta.shortName ++ "Dict"
      let nm := if used.contains base then s!"{base}_{tr.id}" else base
      used := nm :: used
      out := out.push (tr.id, nm, tr)
  return out

private partial def llbcTyToLeanTerm (krate : Crate)
    (adtTbl : Array (TypeDeclId × String × AdtClass))
    (tyParams : Array String) : MiniRust.LLBC.Ty → MacroM Term
  | .Scalar (.Integer (.Unsigned .Usize)) => ``(Aeneas.Std.Usize)
  | .Scalar (.Integer (.Unsigned .U8)) => ``(Aeneas.Std.U8)
  | .Scalar (.Integer (.Unsigned .U16)) => ``(Aeneas.Std.U16)
  | .Scalar (.Integer (.Unsigned .U32)) => ``(Aeneas.Std.U32)
  | .Scalar (.Integer (.Unsigned .U64)) => ``(Aeneas.Std.U64)
  | .Scalar (.Integer (.Unsigned .U128)) => ``(Aeneas.Std.U128)
  | .Scalar (.Integer (.Signed .Isize)) => ``(Aeneas.Std.Isize)
  | .Scalar (.Integer (.Signed .I8)) => ``(Aeneas.Std.I8)
  | .Scalar (.Integer (.Signed .I16)) => ``(Aeneas.Std.I16)
  | .Scalar (.Integer (.Signed .I32)) => ``(Aeneas.Std.I32)
  | .Scalar (.Integer (.Signed .I64)) => ``(Aeneas.Std.I64)
  | .Scalar (.Integer (.Signed .I128)) => ``(Aeneas.Std.I128)
  | .Scalar .Bool => ``(Bool)
  | .Scalar .Char => ``(Char)
  | .Scalar (.Float _) => ``(Float)
  | .Array elem _ | .Slice elem => do
    let eTerm ← llbcTyToLeanTerm krate adtTbl tyParams elem
    ``(List $eTerm)
  | .Ref inner _ _ | .Pattern inner _ => llbcTyToLeanTerm krate adtTbl tyParams inner
  | .RawPtr _ _ => ``(Aeneas.Std.Usize)
  | .Never => ``(Empty)
  | .FnDef _ => ``(Unit)
  | .FnPtr _ _ _ ins out? _ _ => do
    let inTerms ← ins.mapM (llbcTyToLeanTerm krate adtTbl tyParams)
    let outTerm ← match out? with
      | some o => llbcTyToLeanTerm krate adtTbl tyParams o
      | none => ``(Unit)
    let prodTerm ← match inTerms with
      | [] => ``(Unit)
      | [t] => pure t
      | t :: ts =>
        let mut acc ← match ts.reverse with
          | [] => pure t
          | last :: revRest =>
            let mut cur := last
            for x in revRest do
              cur ← ``($x × $cur)
            pure cur
        ``($t × $acc)
    ``($prodTerm → $outTerm)
  | .TypeVar v =>
    if h : v.id < tyParams.size then
      pure (mkIdentSimple tyParams[v.id])
    else
      ``(Unit)
  | .Adt r =>
    match r.builtin with
    | some (.Tuple _) => do
      let elemTerms ← r.generics.types.mapM (llbcTyToLeanTerm krate adtTbl tyParams)
      match elemTerms with
      | [] => ``(Unit)
      | [t] => pure t
      | t :: ts =>
        let mut acc := ts.getLast!
        for x in ts.dropLast.reverse do
          acc ← ``($x × $acc)
        ``($t × $acc)
    | some .Box =>
      match r.generics.types.head? with
      | some inner => llbcTyToLeanTerm krate adtTbl tyParams inner
      | none => ``(Unit)
    | _ =>
      match (krate.typeDecls[r.id]?).join with
      | some td =>
        if isVecTypeDecl krate td then
          match r.generics.types.head? with
          | some elem => do
            let eTerm ← llbcTyToLeanTerm krate adtTbl tyParams elem
            ``(List $eTerm)
          | none => ``(List Unit)
        else if Bool.or (isArcTypeDecl krate td) (isBoxTypeDecl krate td) then
          match r.generics.types.head? with
          | some elem => llbcTyToLeanTerm krate adtTbl tyParams elem
          | none => ``(Unit)
        else if isCellTypeDecl krate td then
          ``(Aeneas.ITree.CellId)
        else if isSpinMutexTypeDecl krate td then
          ``(Aeneas.ITree.MutexId)
        else
          match lookupAdtGenName adtTbl r.id with
          | some nm => do
            let argTerms ← r.generics.types.mapM (llbcTyToLeanTerm krate adtTbl tyParams)
            let mut appTerm : Term := mkIdentSimple nm
            for a in argTerms do
              appTerm ← ``($appTerm $a)
            pure appTerm
          | none => ``(Unit)
      | none => ``(Unit)
  | _ => ``(Unit)

private partial def llbcTyCarrierIsoTerms (krate : Crate)
    (adtTbl : Array (TypeDeclId × String × AdtClass)) :
    MiniRust.LLBC.Ty → Term → MacroM (Term × Term)
  | .Array elem _, x => do
    let y := mkIdent `el
    let (toE, ofE) ← llbcTyCarrierIsoTerms krate adtTbl elem y
    let t1 ← ``(List.map (fun $y => $toE) $x)
    let t2 ← ``(List.map (fun $y => $ofE) $x)
    pure (t1, t2)
  | .Slice elem, x => do
    let y := mkIdent `el
    let (toE, ofE) ← llbcTyCarrierIsoTerms krate adtTbl elem y
    let t1 ← ``(List.map (fun $y => $toE) $x)
    let t2 ← ``(List.map (fun $y => $ofE) $x)
    pure (t1, t2)
  | .Ref inner _ _, x => llbcTyCarrierIsoTerms krate adtTbl inner x
  | .Pattern inner _, x => llbcTyCarrierIsoTerms krate adtTbl inner x
  | .Adt r, x =>
    match r.builtin with
    | some (.Tuple _) => do
      let ts := r.generics.types
      match ts with
      | [] | [_] =>
        if let some t0 := ts.head? then llbcTyCarrierIsoTerms krate adtTbl t0 x else pure (x, x)
      | _ =>
        let mut toElems : Array Term := #[]
        let mut ofElems : Array Term := #[]
        for i in [:ts.length] do
          let proj ← if i == ts.length - 1 then do
            let mut acc := x
            for _ in [:i] do acc ← ``(($acc).2)
            pure acc
          else do
            let mut acc := x
            for _ in [:i] do acc ← ``(($acc).2)
            ``(($acc).1)
          let ti := match ts[i]? with | some t => t | none => .Scalar .Bool
          let (te, oe) ← llbcTyCarrierIsoTerms krate adtTbl ti proj
          toElems := toElems.push te
          ofElems := ofElems.push oe
        let mkRProd (elems : Array Term) : MacroM Term := do
          let mut cur := elems.back!
          for idx in (List.range (elems.size - 1)).reverse do
            let e := elems[idx]!
            cur ← ``(($e, $cur))
          pure cur
        let t1 ← mkRProd toElems
        let t2 ← mkRProd ofElems
        pure (t1, t2)
    | some .Box =>
      if let some inner := r.generics.types.head? then llbcTyCarrierIsoTerms krate adtTbl inner x else pure (x, x)
    | _ =>
      match (krate.typeDecls[r.id]?).join with
      | some td =>
        if isVecTypeDecl krate td then
          if let some elem := r.generics.types.head? then do
            let y := mkIdent `el
            let (toE, ofE) ← llbcTyCarrierIsoTerms krate adtTbl elem y
            let t1 ← ``(List.map (fun $y => $toE) $x)
            let t2 ← ``(List.map (fun $y => $ofE) $x)
            pure (t1, t2)
          else pure (x, x)
        else if Bool.or (isArcTypeDecl krate td) (isBoxTypeDecl krate td) then
          if let some elem := r.generics.types.head? then llbcTyCarrierIsoTerms krate adtTbl elem x else pure (x, x)
        else
          match lookupAdtGenName adtTbl r.id with
          | some nm =>
            match classifyAdtTypeDecl krate td with
            | .userStruct _ false | .userEnum _ false => do
              let toFn := mkIdent (Name.mkSimple nm ++ `toCarrier)
              let ofFn := mkIdent (Name.mkSimple nm ++ `ofCarrier)
              let t1 ← ``($toFn $x)
              let t2 ← ``($ofFn $x)
              pure (t1, t2)
            | _ => pure (x, x)
          | none => pure (x, x)
      | none => pure (x, x)
  | _, x => pure (x, x)

private partial def isLlbcTyNonRecSimple (krate : Crate) (adtTbl : Array (TypeDeclId × String × AdtClass)) :
    MiniRust.LLBC.Ty → Bool
  | .Scalar _ | .TypeVar _ | .Never | .FnDef _ | .RawPtr _ _ => true
  | .Array e _ | .Slice e | .Ref e _ _ | .Pattern e _ => isLlbcTyNonRecSimple krate adtTbl e
  | .Adt r =>
    match r.builtin with
    | some (.Tuple _) | some .Box => r.generics.types.all (isLlbcTyNonRecSimple krate adtTbl)
    | _ =>
      match (krate.typeDecls[r.id]?).join with
      | some td =>
        if Bool.or (isVecTypeDecl krate td) (Bool.or (isArcTypeDecl krate td) (isBoxTypeDecl krate td)) then
          r.generics.types.all (isLlbcTyNonRecSimple krate adtTbl)
        else if Bool.or (isCellTypeDecl krate td) (isSpinMutexTypeDecl krate td) then true
        else match adtTbl.find? (fun p => p.1 == r.id) with
          | some (_, _, .userStruct _ false) | some (_, _, .userEnum _ false) =>
            r.generics.types.all (isLlbcTyNonRecSimple krate adtTbl)
          | _ => false
      | none => false
  | _ => false

private def mkFieldIdentNames (fields : List FieldDecl) : Array String := Id.run do
  let mut used : List String := []
  let mut out : Array String := #[]
  for (f, idx) in fields.zipIdx do
    let base := if f.name.isEmpty then s!"field_{idx}" else sanitizeIdentStr s!"field_{idx}" f.name
    let nm := if used.contains base then s!"{base}_{idx}" else base
    used := nm :: used
    out := out.push nm
  return out

private def mkVariantIdentNames (variants : List VariantDecl) : Array String := Id.run do
  let mut used : List String := []
  let mut out : Array String := #[]
  for (vd, idx) in variants.zipIdx do
    let base := if vd.name.isEmpty then s!"Var_{idx}" else sanitizeIdentStr s!"Var_{idx}" vd.name
    let nm := if used.contains base then s!"{base}_{idx}" else base
    used := nm :: used
    out := out.push nm
  return out

private def mkTyParamNames (n : Nat) : Array String :=
  (Array.range n).map fun i => s!"T_{i}"

private def mkRightProdTerm (elems : Array Term) : MacroM Term := do
  if elems.isEmpty then
    ``(())
  else if elems.size == 1 then
    pure elems[0]!
  else
    let mut cur := elems.back!
    for idx in (List.range (elems.size - 1)).reverse do
      let e := elems[idx]!
      cur ← ``(($e, $cur))
    pure cur

private def mkRightProdTypeTerm (elems : Array Term) : MacroM Term := do
  if elems.isEmpty then
    ``(Unit)
  else if elems.size == 1 then
    pure elems[0]!
  else
    let mut cur := elems.back!
    for idx in (List.range (elems.size - 1)).reverse do
      let e := elems[idx]!
      cur ← ``($e × $cur)
    pure cur

private def mkRightProdProjTerm (p : Term) (n idx : Nat) : MacroM Term := do
  if n <= 1 then pure p
  else
    let mut cur := p
    for _ in [:idx] do
      cur ← ``(($cur).2)
    if idx + 1 < n then ``(($cur).1) else pure cur

private def mkAppTerm (fn : Term) (args : Array Term) : Term :=
  if args.isEmpty then fn
  else ⟨Lean.Syntax.mkApp fn args⟩

private def emitCrateCommands (krate : Crate) (crateIdent? : Option Ident) (nsOpt : Option Ident) :
    CommandElabM Unit := do
  let adtTbl := buildAdtNameTable krate
  let traitTbl := buildTraitNameTable krate
  let mut cmds : Array (TSyntax `command) := #[]

  let crateTerm : Term ← match crateIdent? with
    | some cid => pure cid
    | none => liftTermElabM (Lean.PrettyPrinter.delab (toExpr krate))

  let crateAdtMapId := mkIdent `crateAdtMap
  let crateAdtCodecId := mkIdent `crateAdtCodec
  cmds := cmds.push (← liftMacroM `(command|
    def $crateAdtMapId:ident : Aeneas.Sym.AdtCarrierMap :=
      Aeneas.Elab.mkCrateAdtCarrierMap $crateTerm 16))
  cmds := cmds.push (← liftMacroM `(command|
    def $crateAdtCodecId:ident {Eff : _root_.ITree.Effect.{0}}
        (fd : MiniRust.LLBC.FunDecl)
        (tyCarriers : Fin fd.generics.numTypes → Type)
        (constVals : Fin fd.generics.numConsts → Int)
        {layouts : Fin fd.generics.numTypes → Aeneas.ITree.RustLayout}
        (dicts : Aeneas.Sym.TraitDictTuple Eff $crateTerm fd tyCarriers constVals layouts) :
        Aeneas.Sym.AdtCodec (Aeneas.Sym.evalHiCarrier $crateTerm fd tyCarriers constVals dicts ·
          $crateAdtMapId:ident 64) :=
      Aeneas.Elab.mkCrateAdtCodec $crateTerm 16 fd tyCarriers constVals dicts))

  for entry in adtTbl do
    let (tid, adtName, cls) := entry
    let some td := (krate.typeDecls[tid]?).join | continue
    let tyParams := mkTyParamNames td.generics.numTypes
    let tyParamBinders ← tyParams.mapM fun tp =>
      let id := mkIdentSimple tp
      liftMacroM `(bracketedBinder| ($id:ident : Type))
    let adtId := mkIdentSimple adtName
    let appliedTy ← tyParams.foldlM (fun acc tp => do
      let tpId := mkIdentSimple tp
      liftMacroM ``($acc $tpId)) (adtId : Term)
    let implTyBinders ← tyParams.mapM fun tp =>
      let id := mkIdentSimple tp
      liftMacroM `(bracketedBinder| {$id:ident : Type})

    match cls with
    | .userStruct fields false =>
      let fNames := mkFieldIdentNames fields
      let mut fieldDecls : Array (TSyntax `Lean.Parser.Command.structSimpleBinder) := #[]
      for (f, i) in fields.zipIdx do
        let fId := mkIdentSimple (fNames[i]?.getD s!"field_{i}")
        let fTy ← liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams f.ty)
        let stx ← liftMacroM `(structSimpleBinder| $fId:ident : $fTy)
        fieldDecls := fieldDecls.push stx
      let structCmd ← `(command|
        structure $adtId:ident $[$tyParamBinders:bracketedBinder]* : Type where
          $[$fieldDecls:structSimpleBinder]*
      )
      cmds := cmds.push structCmd

      if td.generics.numConsts == 0 && fields.all (fun f => isLlbcTyNonRecSimple krate adtTbl f.ty) then
        let mut carrierFieldTys : Array Term := #[]
        let mut toFieldTerms : Array Term := #[]
        let mut ofFieldTerms : Array Term := #[]
        let xId := mkIdent `x
        let pId := mkIdent `p
        for (f, i) in fields.zipIdx do
          let fNm := fNames[i]?.getD s!"field_{i}"
          let fTy ← liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams f.ty)
          carrierFieldTys := carrierFieldTys.push fTy
          let accX ← liftMacroM ``(($xId).$(mkIdentSimple fNm))
          let (toT, _) ← liftMacroM (llbcTyCarrierIsoTerms krate adtTbl f.ty accX)
          toFieldTerms := toFieldTerms.push toT
          let projP ← liftMacroM (mkRightProdProjTerm pId fields.length i)
          let (_, ofT) ← liftMacroM (llbcTyCarrierIsoTerms krate adtTbl f.ty projP)
          ofFieldTerms := ofFieldTerms.push ofT
        let cTyTerm ← liftMacroM (mkRightProdTypeTerm carrierFieldTys)
        let toBody ← liftMacroM (mkRightProdTerm toFieldTerms)
        let ofBody ← liftMacroM ``(⟨$[$ofFieldTerms],*⟩)
        let toName := mkIdent (Name.mkSimple adtName ++ `toCarrier)
        let ofName := mkIdent (Name.mkSimple adtName ++ `ofCarrier)
        let otName := mkIdent (Name.mkSimple adtName ++ `ofCarrier_toCarrier)
        let toName' := mkIdent (Name.mkSimple adtName ++ `toCarrier_ofCarrier)
        cmds := cmds.push (← liftMacroM `(command|
          def $toName:ident $[$implTyBinders:bracketedBinder]* ($xId:ident : $appliedTy) : $cTyTerm := $toBody))
        cmds := cmds.push (← liftMacroM `(command|
          def $ofName:ident $[$implTyBinders:bracketedBinder]* ($pId:ident : $cTyTerm) : $appliedTy := $ofBody))
        cmds := cmds.push (← liftMacroM `(command|
          @[simp] theorem $otName:ident $[$implTyBinders:bracketedBinder]* ($xId:ident : $appliedTy) :
              $ofName ($toName $xId) = $xId := by
            cases $xId:ident; simp [$toName:ident, $ofName:ident]))
        cmds := cmds.push (← liftMacroM `(command|
          @[simp] theorem $toName':ident $[$implTyBinders:bracketedBinder]* ($pId:ident : $cTyTerm) :
              $toName ($ofName $pId) = $pId := by
            simp [$toName:ident, $ofName:ident]))

    | .userStruct fields true =>
      let fNames := mkFieldIdentNames fields
      let mut ctorBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
      for (f, i) in fields.zipIdx do
        let fId := mkIdentSimple (fNames[i]?.getD s!"field_{i}")
        let fTy ← liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams f.ty)
        ctorBinders := ctorBinders.push (← liftMacroM `(bracketedBinder| ($fId:ident : $fTy)))
      let mkCtorId := mkIdent `mk
      let mkCtorStx ← liftMacroM `(ctor| | $mkCtorId:ident $[$ctorBinders:bracketedBinder]* : $appliedTy)
      let indCmd ← `(command|
        inductive $adtId:ident $[$tyParamBinders:bracketedBinder]* : Type where
          $mkCtorStx:ctor
      )
      cmds := cmds.push indCmd
      for (f, i) in fields.zipIdx do
        let fNm := fNames[i]?.getD s!"field_{i}"
        let fTy ← liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams f.ty)
        let accName := mkIdent (Name.mkSimple adtName ++ Name.mkSimple fNm)
        let vId := mkIdent `v
        let mut patVars : Array Term := #[]
        for j in [:fields.length] do
          if i == j then
            patVars := patVars.push vId
          else
            patVars := patVars.push (← liftMacroM `(_))
        let mkCtor := mkIdent (Name.mkSimple adtName ++ `mk)
        let pat := mkAppTerm mkCtor patVars
        let accAlt ← liftMacroM `(matchAltExpr| | $pat:term => $vId)
        cmds := cmds.push (← liftMacroM `(command|
          def $accName:ident $[$implTyBinders:bracketedBinder]* : $appliedTy → $fTy
            $accAlt:matchAlt))

    | .userEnum variants isRec =>
      let vNames := mkVariantIdentNames variants
      let mut ctorDecls : Array (TSyntax `Lean.Parser.Command.ctor) := #[]
      for (vd, i) in variants.zipIdx do
        let vId := mkIdentSimple (vNames[i]?.getD s!"Var_{i}")
        let fNames := mkFieldIdentNames vd.fields
        let mut fBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
        for (f, j) in vd.fields.zipIdx do
          let fId := mkIdentSimple (fNames[j]?.getD s!"field_{j}")
          let fTy ← liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams f.ty)
          fBinders := fBinders.push (← liftMacroM `(bracketedBinder| ($fId:ident : $fTy)))
        let cStx ← liftMacroM `(ctor| | $vId:ident $[$fBinders:bracketedBinder]* : $appliedTy)
        ctorDecls := ctorDecls.push cStx
      let indCmd ← `(command|
        inductive $adtId:ident $[$tyParamBinders:bracketedBinder]* : Type where
          $[$ctorDecls:ctor]*
      )
      cmds := cmds.push indCmd

      if !isRec && td.generics.numConsts == 0 && !variants.isEmpty &&
          variants.all (fun vd => vd.fields.all (fun f => isLlbcTyNonRecSimple krate adtTbl f.ty)) then
        let mut varCarrierTys : Array Term := #[]
        for vd in variants do
          let mut fTys : Array Term := #[]
          for f in vd.fields do
            fTys := fTys.push (← liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams f.ty))
          varCarrierTys := varCarrierTys.push (← liftMacroM (mkRightProdTypeTerm fTys))
        let listTerm ← liftMacroM ``([$[$varCarrierTys],*])
        let enumCTerm ← liftMacroM ``(Aeneas.Elab.EnumCarrier $listTerm)
        let toName := mkIdent (Name.mkSimple adtName ++ `toCarrier)
        let ofName := mkIdent (Name.mkSimple adtName ++ `ofCarrier)
        let otName := mkIdent (Name.mkSimple adtName ++ `ofCarrier_toCarrier)
        let xId := mkIdent `x
        let mut toAlts : Array (TSyntax `Lean.Parser.Term.matchAlt) := #[]
        let mut ofAlts : Array (TSyntax `Lean.Parser.Term.matchAlt) := #[]
        for (vd, i) in variants.zipIdx do
          let ctorId := mkIdent (Name.mkSimple adtName ++ Name.mkSimple (vNames[i]?.getD s!"Var_{i}"))
          let idxLit := Syntax.mkNumLit (toString i)
          let fNames := mkFieldIdentNames vd.fields
          let varTerms : Array Term := fNames.map fun fn => mkIdentSimple fn
          let patL := mkAppTerm ctorId varTerms
          let mut toFields : Array Term := #[]
          for (vf, j) in vd.fields.zipIdx do
            let (toT, _) ← liftMacroM (llbcTyCarrierIsoTerms krate adtTbl vf.ty (mkIdentSimple (fNames[j]?.getD s!"field_{j}")))
            toFields := toFields.push toT
          let rhsProd ← liftMacroM (mkRightProdTerm toFields)
          let rhsTo ← liftMacroM ``(⟨⟨$idxLit, by simp⟩, $rhsProd⟩)
          toAlts := toAlts.push (← liftMacroM `(matchAltExpr| | $patL:term => $rhsTo))

          let vPat := mkIdent `pv
          let mut ofFields : Array Term := #[]
          for (vf, j) in vd.fields.zipIdx do
            let proj ← liftMacroM (mkRightProdProjTerm vPat vd.fields.length j)
            let (_, ofT) ← liftMacroM (llbcTyCarrierIsoTerms krate adtTbl vf.ty proj)
            ofFields := ofFields.push ofT
          let rhsOf := mkAppTerm ctorId ofFields
          let ofPat ← liftMacroM ``(⟨⟨$idxLit, _⟩, $vPat:ident⟩)
          ofAlts := ofAlts.push (← liftMacroM `(matchAltExpr| | $ofPat:term => $rhsOf))
        let nLit := Syntax.mkNumLit (toString variants.length)
        ofAlts := ofAlts.push (← liftMacroM `(matchAltExpr| | ⟨⟨n + $nLit, h⟩, _⟩ => Fin.elim0 ⟨n, by simp at h; omega⟩))
        cmds := cmds.push (← liftMacroM `(command|
          def $toName:ident $[$implTyBinders:bracketedBinder]* : $appliedTy → $enumCTerm
            $[$toAlts:matchAlt]*))
        cmds := cmds.push (← liftMacroM `(command|
          def $ofName:ident $[$implTyBinders:bracketedBinder]* : $enumCTerm → $appliedTy
            $[$ofAlts:matchAlt]*))
        cmds := cmds.push (← liftMacroM `(command|
          @[simp] theorem $otName:ident $[$implTyBinders:bracketedBinder]* ($xId:ident : $appliedTy) :
              $ofName ($toName $xId) = $xId := by
            cases $xId:ident <;> simp [$toName:ident, $ofName:ident]))
    | _ => pure ()

  for (trId, trName, trDecl) in traitTbl do
    let tyParams := mkTyParamNames trDecl.generics.numTypes
    let tyParamBinders ← tyParams.mapM fun tp =>
      let id := mkIdentSimple tp
      liftMacroM `(bracketedBinder| ($id:ident : Type))
    let trIdIdent := mkIdentSimple trName
    let effId := mkIdent `Eff
    let mut trFields : Array (TSyntax `Lean.Parser.Command.structSimpleBinder) := #[]
    trFields := trFields.push (← liftMacroM `(structSimpleBinder|
      assocTy : MiniRust.LLBC.AssocTypeId → Type := fun _ => Unit))
    let mut usedM : List String := ["assocTy"]
    for idx in [:trDecl.methods.length] do
      let mRaw := trDecl.methods[idx]!
      let base := "method_" ++ sanitizeIdentStr s!"m{idx}" mRaw
      let mName := if usedM.contains base then s!"{base}_{idx}" else base
      usedM := mName :: usedM
      let mId := mkIdentSimple mName
      let mTy ← match trDecl.methodSigs[idx]? with
        | some (some msig) =>
          let inTerms ← msig.inputs.mapM fun t => liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams t)
          let outTerm ← liftMacroM (llbcTyToLeanTerm krate adtTbl tyParams msig.output)
          let argProd ← liftMacroM (mkRightProdTypeTerm inTerms.toArray)
          liftMacroM ``($argProd → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ $effId) $outTerm)
        | _ => liftMacroM ``(Unit → _root_.ITree.ITree (_root_.MiniRust.Iris.termE ⊕ₑ $effId) Unit)
      trFields := trFields.push (← liftMacroM `(structSimpleBinder| $mId:ident : $mTy))
    cmds := cmds.push (← `(command|
      structure $trIdIdent:ident ($effId:ident : _root_.ITree.Effect.{0}) $[$tyParamBinders:bracketedBinder]* : Type 1 where
        $[$trFields:structSimpleBinder]*
    ))
    let appliedTr ← tyParams.foldlM (fun acc tp => do
      let tpId := mkIdentSimple tp
      liftMacroM ``($acc $tpId)) (← liftMacroM ``($trIdIdent $effId))
    let toDictName := mkIdent (Name.mkSimple trName ++ `toTraitClauseDict)
    let tidLit := Syntax.mkNumLit (toString trId)
    let implTyB ← tyParams.mapM fun tp =>
      let id := mkIdentSimple tp
      liftMacroM `(bracketedBinder| {$id:ident : Type})
    cmds := cmds.push (← liftMacroM `(command|
      def $toDictName:ident {$effId:ident : _root_.ITree.Effect.{0}} {krate : MiniRust.LLBC.Crate}
          {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
          {constVals : Fin numConsts → Int} {layouts : Fin numTypes → Aeneas.ITree.RustLayout}
          $[$implTyB:bracketedBinder]* (d : $appliedTr) :
          Aeneas.Sym.TraitClauseDict $effId krate tyCarriers constVals layouts :=
        Aeneas.Sym.TraitClauseDict.ofAssoc (some $tidLit) d.assocTy))

  match nsOpt with
  | some ns =>
    elabCommand (← `(command| namespace $ns:ident))
    for c in cmds do
      elabCommand c
    elabCommand (← `(command| end $ns:ident))
  | none =>
    for c in cmds do
      elabCommand c

/-- `#aeneas_gen_types <crateConst> [as <Ns>]`: safely decode an `import_llbc` `Crate` constant
    (compatible with `compile := false`) and emit Lean `structure`s/`inductive`s, carrier bridges,
    `AdtCodec`, and `TraitDecl` dictionary structures. -/
syntax (name := aeneasGenTypesIdentCmd)
  "#aeneas_gen_types " ident (" as " ident)? : command

/-- `#aeneas_gen_types "<path>.llbc" [as <Ns>]`: load a `.llbc` JSON file directly and emit Lean
    `structure`s/`inductive`s, carrier bridges, `AdtCodec`, and `TraitDecl` dictionary structures. -/
syntax (name := aeneasGenTypesPathCmd)
  "#aeneas_gen_types " str (" as " ident)? : command

@[command_elab aeneasGenTypesIdentCmd]
def elabAeneasGenTypesIdent : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_gen_types $id:ident $[as $ns?:ident]?) =>
    let constName ← liftTermElabM (Lean.resolveGlobalConstNoOverload id)
    let krate ← loadCrateFromJsonOrConst (.inl constName)
    emitCrateCommands krate (some id) ns?
  | _ => throwUnsupportedSyntax

@[command_elab aeneasGenTypesPathCmd]
def elabAeneasGenTypesPath : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_gen_types $pathStx:str $[as $ns?:ident]?) =>
    let krate ← loadCrateFromJsonOrConst (.inr pathStx.getString)
    emitCrateCommands krate none ns?
  | _ => throwUnsupportedSyntax

end GenTypesElab

/-! ## Section 4: Layer-2 `HiTyRel` & Typeclass (`HiCopy`, `HiSend`, `HiSync`, `HiPureDrop`) Synthesis -/

section Layer2HiTyRelSynthesis

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Synthesize a Layer-2 `HiTyRel` for any transparent `Struct` via `structHiTyRel`. -/
def genStructHiTyRel (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Tuple sizedFields head none) = true) :
    HiTyRel T GF Eff pc :=
  structHiTyRel fs sizedFields head hwf htys hnp

/-- Synthesize a Layer-2 `HiTyRel` transported via `toHi`/`ofHi` onto a generated `structure`. -/
def genStructHiTyRelIso {β : Type} (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Tuple sizedFields head none) = true)
    (toHi : fs.HiTy → β) (ofHi : β → fs.HiTy)
    (h1 : ∀ a, ofHi (toHi a) = a) (h2 : ∀ b, toHi (ofHi b) = b) :
    HiTyRel T GF Eff pc :=
  (structHiTyRel fs sizedFields head hwf htys hnp).iso toHi ofHi h1 h2

/-- Synthesize a Layer-2 `HiTyRel` for any transparent `Enum` via `enumHiTyRel`. -/
def genEnumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (_root_.MiniRust.Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Enum vmap dt disc size align) = true) :
    HiTyRel T GF Eff pc :=
  enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp

/-- Synthesize a Layer-2 `HiTyRel` transported via `toHi`/`ofHi` onto a generated `inductive`. -/
def genEnumHiTyRelIso {β : Type} (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (_root_.MiniRust.Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (_root_.MiniRust.Ty.Enum vmap dt disc size align) = true)
    (toHi : EnumHiCarrier vars → β) (ofHi : β → EnumHiCarrier vars)
    (h1 : ∀ a, ofHi (toHi a) = a) (h2 : ∀ b, toHi (ofHi b) = b) :
    HiTyRel T GF Eff pc :=
  (enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp).iso toHi ofHi h1 h2

/-- Synthesize `HiTyRel` for stdlib `Box<T>`. -/
def genBoxHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) : HiTyRel T GF Eff pc :=
  boxHiTyRel H_T hsized

/-- Synthesize `HiTyRel` for stdlib `[T]` slice. -/
noncomputable def genSliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) : HiTyRel T GF Eff pc :=
  sliceHiTyRel H_T hsized

/-- Synthesize `HiTyRel` for `alloc::vec::Vec<T>` on `X86_64`. -/
def genVecHiTyRel [BasicMemGS X86_64 GF] {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    HiTyRel X86_64 GF Eff pc :=
  vecHiTyRel H_T elemSz elemAl hZst

/-- Synthesize `HiTyRel` for `core::cell::Cell<T>`. -/
def genCellHiTyRel [_root_.LLBC.Lib.CellLibGS GF] (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (sz : Size) (al : Align) (hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al) :
    HiTyRel T GF Eff pc :=
  cellHiTyRel H_T sz al hpl

/-- Synthesize `HiTyRel` for `alloc::sync::Arc<T>`. -/
noncomputable def genArcHiTyRel [_root_.LLBC.Lib.ArcLibGS GF] (H_T : HiTyRel T GF Eff pc)
    (L : _root_.LLBC.Lib.ArcInnerLayout T) : HiTyRel T GF Eff pc :=
  arcHiTyRel H_T L

/-- Synthesize `HiTyRel` for `SpinMutex<T>`. -/
def genSpinMutexHiTyRel {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) : HiTyRel T GF Eff pc :=
  spinMutexHiTyRel cfg Inv γt_canon

end Layer2HiTyRelSynthesis

/-! ## Section 5: Silent Kernel Sanity Tests (`0` `#check`/`#eval`) -/

section SanityTests

private def testGenU64 : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
private def testGenTV (i : Nat) : MiniRust.LLBC.Ty := .TypeVar { depth := 0, id := i, isFree := false }

private def testGenAdtTy (id : TypeDeclId) (ts : List MiniRust.LLBC.Ty)
    (bi : Option BuiltinTy := none) : MiniRust.LLBC.Ty :=
  .Adt { id, generics := { types := ts, constGenerics := [], traitRefs := [], regions := [] }, builtin := bi }

private def testGenCrate : MiniRust.LLBC.Crate :=
  let pairDecl : TypeDecl :=
    { id := 0
      itemMeta := { name := "test::Pair", shortName := "Pair", isLocal := true }
      generics := { numTypes := 2 }
      kind := .Struct [{ name := "fst", ty := testGenTV 0 }, { name := "snd", ty := testGenTV 1 }]
      layouts := [], monoLayouts := [] }
  let optDecl : TypeDecl :=
    { id := 1
      itemMeta := { name := "test::MyOption", shortName := "MyOption", isLocal := true }
      generics := { numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Unsigned .U8, value := 0 } },
          { name := "Some", fields := [{ name := "val", ty := testGenTV 0 }], discriminant := { ty := .Unsigned .U8, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  let vecDecl : TypeDecl :=
    { id := 2
      itemMeta := { name := "alloc::vec::Vec", shortName := "Vec", diagnosticItem? := some "Vec", isLocal := false }
      generics := { numTypes := 1 }
      kind := .Opaque
      layouts := [], monoLayouts := [] }
  let nodeDecl : TypeDecl :=
    { id := 3
      itemMeta := { name := "test::Node", shortName := "Node", isLocal := true }
      generics := {}
      kind := .Struct
        [ { name := "val", ty := testGenU64 },
          { name := "children", ty := testGenAdtTy 2 [testGenAdtTy 3 []] } ]
      layouts := [], monoLayouts := [] }
  let boxDecl : TypeDecl :=
    { id := 4
      itemMeta := { name := "alloc::boxed::Box", shortName := "Box", langItem := some "owned_box", isLocal := false }
      generics := { numTypes := 1 }
      kind := .Opaque
      layouts := [], monoLayouts := [] }
  let listDecl : TypeDecl :=
    { id := 5
      itemMeta := { name := "test::MyList", shortName := "MyList", isLocal := true }
      generics := { numTypes := 1 }
      kind := .Enum
        [ { name := "Nil", fields := [], discriminant := { ty := .Unsigned .U8, value := 0 } },
          { name := "Cons",
            fields := [{ name := "head", ty := testGenTV 0 },
                       { name := "tail", ty := testGenAdtTy 4 [testGenAdtTy 5 [testGenTV 0]] (.some .Box) }],
            discriminant := { ty := .Unsigned .U8, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  let listNodeDecl : TypeDecl :=
    { id := 6
      itemMeta := { name := "test::ListNode", shortName := "ListNode", isLocal := true }
      generics := { numTypes := 1 }
      kind := .Struct
        [ { name := "val", ty := testGenTV 0 },
          { name := "next", ty := testGenAdtTy 1 [testGenAdtTy 4 [testGenAdtTy 6 [testGenTV 0]] (.some .Box)] } ]
      layouts := [], monoLayouts := [] }
  let myTrait : TraitDecl :=
    { id := 0
      itemMeta := { name := "test::MyTrait", shortName := "MyTrait", isLocal := true }
      methods := ["foo"]
      methodSigs := [some { inputs := [testGenTV 0], output := testGenU64 }]
      generics := { numTypes := 1 } }
  { crateName := "test_gen"
    targets := []
    typeDecls := #[some pairDecl, some optDecl, some vecDecl, some nodeDecl, some boxDecl, some listDecl, some listNodeDecl]
    funDecls := #[]
    globalDecls := #[]
    traitDecls := #[some myTrait]
    traitImpls := #[] }

#aeneas_gen_types testGenCrate as TestGen

private example : isAdtRecursive testGenCrate 0 = false := by decide
private example : isAdtRecursive testGenCrate 1 = false := by decide
private example : isAdtRecursive testGenCrate 3 = true := by decide
private example : isAdtRecursive testGenCrate 5 = true := by decide
private example : isAdtRecursive testGenCrate 6 = true := by decide

private example (p : TestGen.Pair U64 Bool) :
    TestGen.Pair.ofCarrier (TestGen.Pair.toCarrier p) = p :=
  TestGen.Pair.ofCarrier_toCarrier p

private example (o : TestGen.MyOption U64) :
    TestGen.MyOption.ofCarrier (TestGen.MyOption.toCarrier o) = o :=
  TestGen.MyOption.ofCarrier_toCarrier o

private example (n : TestGen.Node) : TestGen.Node :=
  TestGen.Node.mk (TestGen.Node.val n) (TestGen.Node.children n)

private example (xs : TestGen.MyList U64) : TestGen.MyList U64 :=
  match xs with
  | .Nil => .Nil
  | .Cons h t => .Cons h t

private example (ln : TestGen.ListNode U64) : TestGen.ListNode U64 :=
  match TestGen.ListNode.next ln with
  | .None => TestGen.ListNode.mk (TestGen.ListNode.val ln) .None
  | .Some next => TestGen.ListNode.mk (TestGen.ListNode.val ln) (.Some next)

private example {Eff : _root_.ITree.Effect.{0}}
    (d : TestGen.MyTraitDict Eff U64) :
    TraitClauseDict Eff testGenCrate (fun _ : Fin 1 => U64) (fun _ : Fin 0 => 0) (fun _ : Fin 1 => ⟨0, 1⟩) :=
  TestGen.MyTraitDict.toTraitClauseDict d

private example {Eff : _root_.ITree.Effect.{0}} (fd : FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff testGenCrate fd tyCarriers constVals layouts)
    (a : evalHiCarrier testGenCrate fd tyCarriers constVals dicts
      (.adt 0 [] [.scalar (.Integer (.Unsigned .U64)), .scalar .Bool] [] [])
      TestGen.crateAdtMap 64)
    (tup : rightProdType ([.scalar (.Integer (.Unsigned .U64)), .scalar .Bool].map
      (evalHiCarrier testGenCrate fd tyCarriers constVals dicts · TestGen.crateAdtMap 64))) :
    (TestGen.crateAdtCodec fd tyCarriers constVals dicts).packStruct?
      0 [] [.scalar (.Integer (.Unsigned .U64)), .scalar .Bool] [] []
      [.scalar (.Integer (.Unsigned .U64)), .scalar .Bool] tup = some a →
    (TestGen.crateAdtCodec fd tyCarriers constVals dicts).unpackStruct?
      0 [] [.scalar (.Integer (.Unsigned .U64)), .scalar .Bool] [] []
      [.scalar (.Integer (.Unsigned .U64)), .scalar .Bool] a = some tup :=
  (TestGen.crateAdtCodec fd tyCarriers constVals dicts).struct_roundtrip
    0 [] [.scalar (.Integer (.Unsigned .U64)), .scalar .Bool] [] []
    [.scalar (.Integer (.Unsigned .U64)), .scalar .Bool] tup a

private example {Eff : _root_.ITree.Effect.{0}} (fd : FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff testGenCrate fd tyCarriers constVals layouts)
    (a : evalHiCarrier testGenCrate fd tyCarriers constVals dicts
      (.adt 6 [] [.scalar (.Integer (.Unsigned .U64))] [] [])
      TestGen.crateAdtMap 64)
    (tup : rightProdType ([.scalar (.Integer (.Unsigned .U64)),
        .adt 1 [] [.box (.adt 6 [] [.scalar (.Integer (.Unsigned .U64))] [] [])] [] []].map
      (evalHiCarrier testGenCrate fd tyCarriers constVals dicts · TestGen.crateAdtMap 64))) :
    (TestGen.crateAdtCodec fd tyCarriers constVals dicts).packStruct?
      6 [] [.scalar (.Integer (.Unsigned .U64))] [] []
      [.scalar (.Integer (.Unsigned .U64)),
       .adt 1 [] [.box (.adt 6 [] [.scalar (.Integer (.Unsigned .U64))] [] [])] [] []] tup = some a →
    (TestGen.crateAdtCodec fd tyCarriers constVals dicts).unpackStruct?
      6 [] [.scalar (.Integer (.Unsigned .U64))] [] []
      [.scalar (.Integer (.Unsigned .U64)),
       .adt 1 [] [.box (.adt 6 [] [.scalar (.Integer (.Unsigned .U64))] [] [])] [] []] a = some tup :=
  (TestGen.crateAdtCodec fd tyCarriers constVals dicts).struct_roundtrip
    6 [] [.scalar (.Integer (.Unsigned .U64))] [] []
    [.scalar (.Integer (.Unsigned .U64)),
     .adt 1 [] [.box (.adt 6 [] [.scalar (.Integer (.Unsigned .U64))] [] [])] [] []] tup a

end SanityTests

end Aeneas.Elab
