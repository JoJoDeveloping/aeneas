/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import LLBC.Import.Meta
import Proofs.LLBC.AstTactics
import Proofs.LLBC.Showcases.StdBoxWP
import Proofs.LLBC.Showcases.StdCoreAtomicWP
import Proofs.LLBC.ImportedAdequacy

/-!
# Showcase #3: Generics, Arrays, Slices, `Box<u64>`, `NonZeroU64`, & `dyn Eval` — Definitions & Oracle/Shim Specs

Companion definitions, computable `ProgCtx` / `OracleDeclExactNonLegacy` checkers, reflection-based
AST lowering/instantiation helpers, `MainLocals` frame tracker, and foreign/intrinsic shim specs for
`Proofs/LLBC/Showcases/GenericsAndContainers.lean`, importing Charon `0.1.341`
`Proofs/LLBC/Showcases/rust_containers/containers.llbc` via `import_llbc`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.GenericsAndContainers

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Showcases

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true)
  "Proofs/LLBC/Showcases/rust_containers/containers.llbc" as containers

/-! ## Section 1: Concrete Types, `MonoTables`, & Computable `ProgCtx` Soundness Checkers -/

section ConcreteTypesAndOracle

def gcU64Int : IntType := { signed := .Unsigned, size := { raw := 8 } }
def gcU64Ty : MiniRust.Ty := .Int gcU64Int
def gcI64Int : IntType := { signed := .Signed, size := { raw := 8 } }
def gcI64Ty : MiniRust.Ty := .Int gcI64Int
def gcU8Int : IntType := { signed := .Unsigned, size := { raw := 1 } }
def gcU8Ty : MiniRust.Ty := .Int gcU8Int
def gcUnitTy : MiniRust.Ty := MiniRust.unitTy

def gcSz0 : Specr.Size := { raw := 0 }
def gcAl1 : Specr.Align := { log2 := 0 }
def gcSz1 : Specr.Size := { raw := 1 }
def gcSz8 : Specr.Size := { raw := 8 }
def gcAl8 : Specr.Align := { log2 := 3 }
def gcSz16 : Specr.Size := { raw := 16 }
def gcSz24 : Specr.Size := { raw := 24 }

def gcU64Pointee : PointeeInfo :=
  { layout := .Sized gcSz8 gcAl8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def gcRefShrU64Ty : MiniRust.Ty := .Ptr (.Ref .Immutable gcU64Pointee)
def gcBoxU64Ty : MiniRust.Ty := .Ptr (.Box gcU64Pointee)

def gcBoxU64Pointee : PointeeInfo :=
  { layout := .Sized gcSz8 gcAl8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def gcTupleU64BoolTy : MiniRust.Ty :=
  .Tuple [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)]
    { «end» := gcSz16, align := gcAl8, packed_align := none } none

def gcArr3U64Ty : MiniRust.Ty := .Array gcU64Ty 3

def gcArr3U64Pointee : PointeeInfo :=
  { layout := .Sized gcSz24 gcAl8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def gcRefShrArr3U64Ty : MiniRust.Ty := .Ptr (.Ref .Immutable gcArr3U64Pointee)

def gcSliceU64Pointee : PointeeInfo :=
  { layout := .Slice gcSz8 gcAl8, inhabited := true, unsafe_cells := .Slice [], freeze := true, unpin := true }

def gcRefShrSliceU64Ty : MiniRust.Ty := .Ptr (.Ref .Immutable gcSliceU64Pointee)

def gcStructU64Ty : MiniRust.Ty :=
  .Tuple [({ raw := 0 }, gcU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none

def gcStructU64Pointee : PointeeInfo :=
  { layout := .Sized gcSz8 gcAl8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def gcRefShrStructU64Ty : MiniRust.Ty := .Ptr (.Ref .Immutable gcStructU64Pointee)

/-- Focused `LayoutOracle` retaining the exact ADTs used across all user Rust functions and shims in
    `containers.rs` (`()`, `ConstVal`, `DoubleVal`, `(u64, bool)`, `Global`, `NonZero<u64>`,
    `Option<NonZero<u64>>`, `NonZeroU64Inner`, `NonZeroUsizeInner`), avoiding unused `core::fmt` entries. -/
def isGcProgOracleEntry (e : OracleEntry) : Bool :=
  !e.pointeeOnly &&
  match e.declId with
  | 0 | 1 | 2 | 5 | 20 | 47 => e.typeArgs.isEmpty
  | 3 =>
    match e.typeArgNominalKeys with
    | [.int { signed := .Unsigned, size := { raw := 8 } }, .bool] => true
    | _ => false
  | 8 =>
    match e.typeArgNominalKeys with
    | [.int { signed := .Unsigned, size := { raw := 8 } }] => true
    | _ => false
  | 9 =>
    match e.typeArgNominalKeys with
    | [.adt 8 [.int { signed := .Unsigned, size := { raw := 8 } }] []] => true
    | _ => false
  | _ => false

noncomputable def containersProgOracle : LayoutOracle :=
  { entries := containersBundle.oracle.entries.filter isGcProgOracleEntry }

noncomputable def containersProgBundle : PolyBundle :=
  { containersBundle with
    oracle := containersProgOracle
    pointeeOnlyClosure := #[]
    hasPointeeOnly := false }

/-- Prefix-trimmed function view of `bundle` for fast `MonoTables` & `MonoKey` lookup on the crate's
    user and direct-callee functions (lowered in the first 64 bundle functions), keeping full
    `polyTypes`/`traitRefs`/`adts`/`traits`/`traitImpls` via `Array.mk (·.toList.take 64)` without
    scanning `bundle.functions.size`. -/
def containersSmallLookupBundle (bundle : PolyBundle) : PolyBundle :=
  { bundle with
    functions := Array.mk (bundle.functions.toList.take 64) }

noncomputable def containersTbl : MonoTables :=
  buildMonoTablesForBundleProg X86_64 (containersSmallLookupBundle containersProgBundle) containersMonoProg

private theorem if_throw_eq_ok {c : Bool} {ε α : Type} {e : ε} {rest : Except ε α} {r : α}
    (h : (if c then Except.error e else rest) = .ok r) : rest = .ok r := by
  cases c with
  | true => cases h
  | false => exact h

private theorem ite_eq_ok {P : Prop} [Decidable P] {ε α : Type} {a b : Except ε α} {r : α}
    (h : (if P then a else b) = .ok r) : a = .ok r ∨ b = .ok r := by
  cases ‹Decidable P› with
  | isFalse hp =>
    simp only [hp, ite_false] at h
    exact Or.inr h
  | isTrue hp =>
    simp only [hp, ite_true] at h
    exact Or.inl h

private theorem except_isOk_eq_ok_unit {x : Except String Unit} (h : x.isOk = true) : x = .ok () := by
  cases x with
  | error _ => cases h
  | ok u => cases u; rfl

theorem containersMonoProg_initOk : containersMonoProg.InitOk X86_64 = true := by
  unfold MiniRust.Program.InitOk
  rw [show (containersMonoProg.checkWf X86_64).isOk = true from
    MiniRust.Poly.checkProgramWfFuel_sound X86_64 containersMonoProg 128 (by decide +kernel)]
  decide +kernel

theorem containers_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf
  rfl

private theorem containersProgBundle_poClosure_eq :
    computePointeeOnlyClosure containersProgBundle.polyTypes containersProgBundle.adts
      containersProgBundle.oracle = containersProgBundle.pointeeOnlyClosure := by
  decide +kernel

private theorem containersProgBundle_rcClosure_eq :
    computeReprCEnumClosure containersProgBundle.polyTypes containersProgBundle.adts =
      containersProgBundle.reprCEnumClosure := by
  decide +kernel

theorem containersProgBundle_withFreshClosures_eq :
    containersProgBundle.withFreshClosures = containersProgBundle := by
  have hpo := containersProgBundle_poClosure_eq
  have hrc := containersProgBundle_rcClosure_eq
  have hpoB : (!containersProgBundle.pointeeOnlyClosure.isEmpty) = containersProgBundle.hasPointeeOnly := by
    decide +kernel
  have hrcB : (!containersProgBundle.reprCEnumClosure.isEmpty) = containersProgBundle.hasReprCEnum := by
    decide +kernel
  unfold PolyBundle.withFreshClosures
  dsimp only
  rw [hpo, hrc, hpoB, hrcB]

private theorem gc_boolRec_eq_true.{u} {R : Sort u} {c : Bool} (hc : c = true) (fB tB : R) :
    @Bool.rec (fun _ => R) fB tB c = tB := by
  rw [hc]

private theorem gc_boolRec_eq_false.{u} {R : Sort u} {c : Bool} (hc : c = false) (fB tB : R) :
    @Bool.rec (fun _ => R) fB tB c = fB := by
  rw [hc]

private theorem gc_decRec4_pos.{u} {R : Sort u} {p : Prop} (hp : p)
    (mkB : (b : Bool) → b.Reflects p → R) (d : Decidable p) :
    @Decidable.rec p (fun _ => R) mkB d = mkB true hp := by
  cases d with
  | isFalse h => exact False.elim (h hp)
  | isTrue _ => rfl

private theorem gc_decRec4_neg.{u} {R : Sort u} {p : Prop} (hnp : ¬p)
    (mkB : (b : Bool) → b.Reflects p → R) (d : Decidable p) :
    @Decidable.rec p (fun _ => R) mkB d = mkB false hnp := by
  cases d with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnp h)

private theorem gc_decDecide_pos {p : Prop} (hp : p) (d : Decidable p) :
    @Decidable.decide p d = true := by
  cases d with
  | isFalse h => exact False.elim (h hp)
  | isTrue _ => rfl

private theorem gc_decDecide_neg {p : Prop} (hnp : ¬p) (d : Decidable p) :
    @Decidable.decide p d = false := by
  cases d with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnp h)

private theorem gc_not_eq_true_of_eq_false {c : Bool} (hc : c = false) : ¬(c = true) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem gc_not_eq_false_of_eq_true {c : Bool} (hc : c = true) : ¬(c = false) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem gc_congrFunDep.{u, v} {α : Sort u} {β : α → Sort v}
    {f g : (x : α) → β x} (h : f = g) (a : α) : f a = g a :=
  h ▸ rfl

section KernelCbvTactic

open Lean Meta Elab Tactic

private structure GcWfBoolTmpl where
  fnName : Lean.Name
  fixFn : Expr
  arity : Nat
  arg5Pat : Expr
  arg6Pat? : Option Expr
  xId : FVarId
  yId : FVarId

private def gcBuildWfBoolTmpls : MetaM (Array GcWfBoolTmpl) := do
  let env ← getEnv
  let cands : Array Lean.Name := #[
    ``MiniRust.Ty.beq, ``MiniRust.Variant.beq, ``MiniRust.Ty.beqFields,
    ``MiniRust.Ty.beqOpt, ``MiniRust.Ty.beqVariantEntries,
    ``MiniRust.Discriminator.beq, ``MiniRust.Discriminator.beqChildren,
    ``MiniRust.Poly.PointeeOnlyTree.beq, ``MiniRust.Poly.PointeeOnlyTree.beqList,
    ``MiniRust.Poly.PointeeOnlyTree.beqVarList,
    ``MiniRust.Poly.ReprCNicheTree.beq,
    ``MiniRust.Poly.NominalTyKey.beq, ``MiniRust.Poly.NominalTyKey.beqOpt,
    ``MiniRust.Poly.NominalTyKey.beqList,
    ``MiniRust.Poly.DynAssocVal.beq, ``MiniRust.Poly.DynAssocVal.beqList,
    ``MiniRust.Poly.DynAssocVal.beqExact, ``MiniRust.Poly.DynAssocVal.beqListExact,
    ``MiniRust.Poly.ResolvedTraitRef.beq, ``MiniRust.Poly.ResolvedTraitRef.beqList,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompat,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompatList,
    ``MiniRust.ValueExpr.beq, ``MiniRust.PlaceExpr.beq, ``MiniRust.ValueExpr.beqList
  ]
  let mut out : Array GcWfBoolTmpl := #[]
  for fnName in cands do
    if let some ci := env.find? fnName then
      if ci.levelParams.isEmpty then
        let tmpl? ← forallBoundedTelescope ci.type (some 2) fun xs retTy => do
          if xs.size == 2 && retTy.isConstOf ``Bool then
            let lctx ← getLCtx
            match Lean.Kernel.whnf env lctx (mkAppN (mkConst fnName) xs) with
            | .ok w =>
              if w.getAppFn.isConstOf ``WellFounded.fix && w.getAppArgs.size ≥ 6 then
                let args := w.getAppArgs
                return some {
                  fnName
                  fixFn := args[4]!
                  arity := args.size
                  arg5Pat := args[5]!
                  arg6Pat? := if args.size > 6 then some args[6]! else none
                  xId := xs[0]!.fvarId!
                  yId := xs[1]!.fvarId!
                }
              else return none
            | .error _ => return none
          else return none
        if let some t := tmpl? then
          out := out.push t
  return out

private partial def gcMatchWfPat (env : Environment) (pat actual : Expr)
    (xId yId : FVarId) (acc : Option Expr × Option Expr) :
    Option (Option Expr × Option Expr) := do
  if pat.isFVar then
    if pat.fvarId! == xId then return (some actual, acc.2)
    else if pat.fvarId! == yId then return (acc.1, some actual)
    else return acc
  if !pat.hasFVar then
    return acc
  let pFn := pat.getAppFn
  if pFn.isConst && (env.find? pFn.constName!).any (·.isCtor) then
    let actW ← match Lean.Kernel.whnf env {} actual with
      | .ok w => some w
      | .error _ => none
    if !actW.getAppFn.isConstOf pFn.constName! then failure
    let pArgs := pat.getAppArgs
    let aArgs := actW.getAppArgs
    if pArgs.size != aArgs.size then failure
    let mut cur := acc
    for i in [0 : pArgs.size] do
      if pArgs[i]!.hasFVar then
        cur ← gcMatchWfPat env pArgs[i]! aArgs[i]! xId yId cur
    return cur
  else
    failure

private def gcKernelNormCtorTree (env : Environment) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "gc_kernel_cbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← gcKernelNormCtorTree env fuel args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def gcApplyExtraArgs (env : Environment) (retTy lhs0 rhs0 h0 : Expr)
    (extraArgs : Array Expr) : MetaM (Expr × Expr) := do
  let mut curTy := retTy
  let mut curL := lhs0
  let mut curR := rhs0
  let mut curH := h0
  for a in extraArgs do
    let tyW ← match Lean.Kernel.whnf env {} curTy with
      | .ok w => pure w
      | .error err => throwError "gc_kernel_cbv: Kernel.whnf on type failed: {err.toMessageData (← getOptions)}"
    let .forallE nm dom body bi := tyW
      | throwError "gc_kernel_cbv: expected forall type for extra arg, got {tyW}"
    let u ← getLevel dom
    let v ← withLocalDecl nm bi dom fun x => getLevel (body.instantiate1 x)
    let β := Lean.mkLambda nm bi dom body
    curH := mkApp6 (mkConst ``gc_congrFunDep [u, v]) dom β curL curR curH a
    curL := mkApp curL a
    curR := mkApp curR a
    curTy := body.instantiate1 a
  return (curR, curH)

private def gcTryProveEqByCbv (eqTy : Expr) : TacticM (Option Expr) :=
  observing? do
    let m ← mkFreshExprMVar (some eqTy)
    let rem ← Elab.Tactic.run m.mvarId! (Elab.Tactic.evalTactic (← `(tactic| (cbv; try rfl))))
    if !rem.isEmpty then
      throwError "cbv left open goals"
    instantiateMVars m

private partial def gcEvalClosedBool (tmpls : Array GcWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (e : Expr) : TacticM (Bool × Expr) := do
  let env ← getEnv
  let w ← match Lean.Kernel.whnf env {} e with
    | .ok w => pure w
    | .error err => throwError "gc_kernel_cbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
  if w.isConstOf ``Bool.true then
    return (true, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  if w.isConstOf ``Bool.false then
    return (false, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
  let evalDecProp (p : Expr) : TacticM (Bool × Expr) := do
    let pW ← match Lean.Kernel.whnf env {} p with
      | .ok pw => pure pw
      | .error err => throwError "gc_kernel_cbv: Kernel.whnf on prop failed: {err.toMessageData (← getOptions)}"
    if pW.isAppOfArity ``Eq 3 && pW.getAppArgs[0]!.isConstOf ``Bool then
      let eqArgs := pW.getAppArgs
      let lhsC := eqArgs[1]!
      let rhsC := eqArgs[2]!
      let rhsW ← match Lean.Kernel.whnf env {} rhsC with | .ok rw => pure rw | .error _ => pure rhsC
      if rhsW.isConstOf ``Bool.true then
        let (bC, pfC) ← gcEvalClosedBool tmpls cache lhsC
        if bC then return (true, pfC)
        else return (false, mkApp2 (mkConst ``gc_not_eq_true_of_eq_false) lhsC pfC)
      else if rhsW.isConstOf ``Bool.false then
        let (bC, pfC) ← gcEvalClosedBool tmpls cache lhsC
        if !bC then return (true, pfC)
        else return (false, mkApp2 (mkConst ``gc_not_eq_false_of_eq_true) lhsC pfC)
      else
        throwError "gc_kernel_cbv: unsupported Bool equality prop: {pW}"
    else
      throwError "gc_kernel_cbv: unsupported Decidable prop: {pW}"
  if let .proj ``Decidable 0 d := w then
    let dTy ← inferType d
    let dTyW ← match Lean.Kernel.whnf env {} dTy with | .ok tw => pure tw | .error _ => pure dTy
    if !dTyW.isAppOfArity ``Decidable 1 then
      throwError "gc_kernel_cbv: expected Decidable type on proj, got {dTyW}"
    let p := dTyW.appArg!
    let (isPos, pfProp) ← evalDecProp p
    let pf := mkApp3 (mkConst (if isPos then ``gc_decDecide_pos else ``gc_decDecide_neg)) p pfProp d
    return (isPos, pf)
  let fn := w.getAppFn
  let args := w.getAppArgs
  if fn.isConstOf ``Decidable.decide && args.size == 2 then
    let p := args[0]!
    let d := args[1]!
    let (isPos, pfProp) ← evalDecProp p
    let pf := mkApp3 (mkConst (if isPos then ``gc_decDecide_pos else ``gc_decDecide_neg)) p pfProp d
    return (isPos, pf)
  if fn.isConstOf ``Bool.rec && args.size ≥ 4 then
    let u := fn.constLevels![0]!
    let motive := args[0]!
    let fB := args[1]!
    let tB := args[2]!
    let scrut := args[3]!
    let extra := args.extract 4 args.size
    if Bool.or (!motive.isLambda) (motive.bindingBody!.hasLooseBVar 0) then
      throwError "gc_kernel_cbv: dependent Bool.rec motive unsupported: {motive}"
    let R := motive.bindingBody!
    let (bScrut, pfScrut) ← gcEvalClosedBool tmpls cache scrut
    let headL := mkApp4 fn motive fB tB scrut
    let headR := if bScrut then tB else fB
    let headH :=
      if bScrut then mkApp5 (mkConst ``gc_boolRec_eq_true [u]) R scrut pfScrut fB tB
      else mkApp5 (mkConst ``gc_boolRec_eq_false [u]) R scrut pfScrut fB tB
    let (nextExpr, pfStep) ← gcApplyExtraArgs env R headL headR headH extra
    let (bRest, pfRest) ← gcEvalClosedBool tmpls cache nextExpr
    let pfTotal := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Bool)
      e nextExpr (toExpr bRest) pfStep pfRest
    return (bRest, pfTotal)
  if fn.isConstOf ``Decidable.rec && args.size ≥ 4 then
    let u := fn.constLevels![0]!
    let p := args[0]!
    let motive := args[1]!
    let mkB := args[2]!
    let decInst := args[3]!
    let extra := args.extract 4 args.size
    if Bool.or (!motive.isLambda) (motive.bindingBody!.hasLooseBVar 0) then
      throwError "gc_kernel_cbv: dependent Decidable.rec motive unsupported: {motive}"
    let R := motive.bindingBody!
    let (isPos, pfProp) ← evalDecProp p
    let headL := mkApp4 fn p motive mkB decInst
    let headR := mkApp2 mkB (toExpr isPos) pfProp
    let headH :=
      if isPos then mkApp5 (mkConst ``gc_decRec4_pos [u]) R p pfProp mkB decInst
      else mkApp5 (mkConst ``gc_decRec4_neg [u]) R p pfProp mkB decInst
    let (nextExpr, pfStep) ← gcApplyExtraArgs env R headL headR headH extra
    let (bRest, pfRest) ← gcEvalClosedBool tmpls cache nextExpr
    let pfTotal := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Bool)
      e nextExpr (toExpr bRest) pfStep pfRest
    return (bRest, pfTotal)
  if fn.isConstOf ``WellFounded.fix && args.size ≥ 6 then
    for t in tmpls do
      if args.size == t.arity && args[4]! == t.fixFn then
        let m1 := gcMatchWfPat env t.arg5Pat args[5]! t.xId t.yId (none, none)
        let m2 := match m1, t.arg6Pat? with
          | some cur, some p6 => gcMatchWfPat env p6 args[6]! t.xId t.yId cur
          | cur, none => cur
          | none, _ => none
        if let some (some rawX, some rawY) := m2 then
          let xNorm ← gcKernelNormCtorTree env 64 rawX
          let yNorm ← gcKernelNormCtorTree env 64 rawY
          let origCall := mkApp2 (mkConst t.fnName) xNorm yNorm
          if let some res := (← cache.get)[origCall]? then
            return res
          let eqTrue := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) origCall (mkConst ``Bool.true)
          if let some pfT ← gcTryProveEqByCbv eqTrue then
            cache.modify (·.insert origCall (true, pfT))
            return (true, pfT)
          let eqFalse := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) origCall (mkConst ``Bool.false)
          if let some pfF ← gcTryProveEqByCbv eqFalse then
            cache.modify (·.insert origCall (false, pfF))
            return (false, pfF)
          throwError "gc_kernel_cbv: cbv could not decide {origCall}"
  throwError "gc_kernel_cbv: stuck on unrecognized Bool WHNF head `{fn}` (arity {args.size}):\n{w}"

/-- Hybrid C++ `Kernel.whnf` + localized `cbv` Bool equality solver: reduces large `containersBundle`
    computations in the C++ kernel (zero `MetaM` `maxRecDepth`) and discharges residual
    `WellFounded.fix` equality comparisons (`Ty.beq`, `NominalTyKey.beq`, `ResolvedTraitRef.beq`, ...)
    via `cbv` on normalized `< 100`-node value trees, validating the assembled proof in `Kernel.check`. -/
elab "gc_kernel_cbv" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if !(goal.isAppOfArity ``Eq 3 && goal.getAppArgs[0]!.isConstOf ``Bool) then
    throwError "gc_kernel_cbv: expected goal `lhs = true` or `lhs = false` on Bool, got:\n{goal}"
  let gArgs := goal.getAppArgs
  let lhs ← Meta.zetaReduce gArgs[1]!
  let rhs ← Meta.zetaReduce gArgs[2]!
  let expBool ←
    if rhs.isConstOf ``Bool.true then pure true
    else if rhs.isConstOf ``Bool.false then pure false
    else throwError "gc_kernel_cbv: RHS must be `true` or `false`, got {rhs}"
  let tmpls ← gcBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  let (actualBool, pf) ← gcEvalClosedBool tmpls cache lhs
  if actualBool != expBool then
    throwError "gc_kernel_cbv: expression evaluated to `{actualBool}`, expected `{expBool}`"
  let auxName ← mkAuxDeclName `_gc_kcbv
  let closedGoal := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs rhs
  addDecl (.thmDecl {
    name := auxName
    levelParams := []
    type := closedGoal
    value := pf
  })
  closeMainGoal `gc_kernel_cbv (mkConst auxName)

end KernelCbvTactic

theorem containersProgBundle_oracleValid :
    OracleValid X86_64 containersMonoProg containersProgBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 containersMonoProg containersProgBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    dsimp only
    rw [containersProgBundle_withFreshClosures_eq, Bool.and_eq_true]
    exact ⟨by gc_kernel_cbv, by gc_kernel_cbv⟩)

theorem containersBundle_noCycleStubs : OracleNoCycleStubs containersBundle := by
  intro e he
  have hall : containersBundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

theorem containersProgBundle_noCycleStubs : OracleNoCycleStubs containersProgBundle := by
  intro e he
  exact containersBundle_noCycleStubs e (List.mem_filter.mp he).1

/-- Computable checker for `BundlePolyTysWf` (independent of `bundle.oracle`, using `.toList`
    for `O(N)` kernel checking instead of `Array.all`'s `O(N²)` `.size` checks). -/
def checkBundlePolyTysWfBool (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Bool :=
  let tys := bundle.polyTypes.toList
  TargetBasicWf T &&
  tys.all (fun p =>
    match p with
    | .Int i => Target.validSize T i.size
    | .DynTrait tid .. => prog.traits.containsKey ⟨mkName tid⟩
    | .VTablePtr tid => prog.traits.containsKey ⟨mkName tid⟩
    | .Pattern base patOpt =>
      match patOpt with
      | none => true
      | some pat =>
        match tys[base]? with
        | none => false
        | some bdef =>
          match bdef with
          | .Int it => (checkPatternCompat (.Int it) pat).isOk
          | .RawPtr _ => pat == .PatternedPtrNonNull
          | _ => false
    | _ => true) &&
  bundle.adts.toList.all (fun a =>
    match a.ptrMetadata with
    | some pm =>
      match pm with
      | .VTable tid => prog.traits.containsKey ⟨mkName tid⟩
      | _ => true
    | none => true)

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (match x with | Except.error e => Except.error e | Except.ok a => f a) = Except.ok b) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem scalarResolved_eq_ok (T : Type) [Target T] (ty : MiniRust.Ty) (inh : Bool) {r : ResolvedTy}
    (hr : ((do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return ({ ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy) = .ok r) :
    ∃ layout, ty.layout? T = some layout ∧
      r = { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay => simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr; exact ⟨lay, rfl, hr.symm⟩

private theorem resolvePoly?_int_ty_eq {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {base : PolyTyId} {it : IntType} {allowPo : Bool} {fuel : Nat}
    {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.Int it))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.ty = .Int it := by
  cases fuel with
  | zero =>
    unfold MiniRust.Poly.resolvePoly? at hr
    cases hr
  | succ f' =>
    unfold MiniRust.Poly.resolvePoly? at hr
    rw [hget] at hr
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
    obtain ⟨v, hsr, hv⟩ := except_bind_ok hr
    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Int it) true hsr
    injection hv with hv'
    rw [← hv']

private theorem resolvePoly?_rawPtr_ty_exists {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {base inner : PolyTyId} {allowPo : Bool} {fuel : Nat}
    {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.RawPtr inner))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel needSelfTrees needNicheTree = .ok r) :
    ∃ mk, r.ty = .Ptr (.Raw mk) := by
  cases fuel with
  | zero =>
    unfold MiniRust.Poly.resolvePoly? at hr
    cases hr
  | succ f' =>
    unfold MiniRust.Poly.resolvePoly? at hr
    rw [hget] at hr
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
    obtain ⟨mk, _, hr'⟩ := except_bind_ok hr
    obtain ⟨v, hsr, hv⟩ := except_bind_ok hr'
    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Raw mk)) true hsr
    injection hv with hv'
    rw [← hv']
    exact ⟨mk, rfl⟩

private theorem getPolyTy?_of_toList_some {b : PolyBundle} {id : PolyTyId} {d : PolyTyDef}
    (h : b.polyTypes.toList[id]? = some d) : getPolyTy? b id = .ok d := by
  have ha : b.polyTypes[id]? = some d := Array.getElem?_toList.symm.trans h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp ha
  simp [getPolyTy?, hlt, hget, Pure.pure, Except.pure]

theorem checkBundlePolyTysWfBool_sound {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (h : checkBundlePolyTysWfBool T prog bundle = true) :
    BundlePolyTysWf T prog bundle := by
  unfold checkBundlePolyTysWfBool at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨htgt, hpoly⟩, hadts⟩
  refine ⟨htgt, ?_, ?_, ?_, ?_, ?_⟩
  · intro it hit
    exact hpoly (.Int it) hit
  · intro tid assocs isF isU assocT hmem
    exact hpoly (.DynTrait tid assocs isF isU assocT) hmem
  · intro tid hmem
    exact hpoly (.VTablePtr tid) hmem
  · intro adt tid hmem hpm
    have ha := hadts adt hmem
    rw [hpm] at ha
    exact ha
  · intro base pat hmem env allowPo fuel needSelfTrees r _ hr _
    have hp := hpoly (.Pattern base (some pat)) hmem
    simp only at hp
    cases hgb : bundle.polyTypes.toList[base]? with
    | none => rw [hgb] at hp; cases hp
    | some bdef =>
      have hgb' := getPolyTy?_of_toList_some hgb
      rw [hgb] at hp
      cases bdef with
      | Int it =>
        rw [resolvePoly?_int_ty_eq hgb' hr]
        exact except_isOk_eq_ok_unit hp
      | RawPtr inner =>
        simp only [beq_iff_eq] at hp
        subst hp
        obtain ⟨mk, hmk⟩ := resolvePoly?_rawPtr_ty_exists hgb' hr
        rw [hmk]; rfl
      | _ => cases hp

private theorem checkBundlePolyTysWfBool_congr {T : Type} [Target T]
    (prog : Program) (b1 b2 : PolyBundle)
    (hp : b1.polyTypes = b2.polyTypes) (ha : b1.adts = b2.adts) :
    checkBundlePolyTysWfBool T prog b1 = checkBundlePolyTysWfBool T prog b2 := by
  unfold checkBundlePolyTysWfBool
  simp only [hp, ha]

private theorem containersBundle_polyTysWfBool_ok :
    checkBundlePolyTysWfBool X86_64 containersMonoProg containersBundle = true := by
  decide +kernel

theorem containersBundle_polyTysWf_withOracle (o : LayoutOracle) :
    BundlePolyTysWf X86_64 containersMonoProg { containersBundle with oracle := o } :=
  checkBundlePolyTysWfBool_sound (bundle := { containersBundle with oracle := o })
    ((checkBundlePolyTysWfBool_congr containersMonoProg
        { containersBundle with oracle := o } containersBundle rfl rfl).trans
      containersBundle_polyTysWfBool_ok)

theorem containersProgBundle_polyTysWf_withOracle (o : LayoutOracle) :
    BundlePolyTysWf X86_64 containersMonoProg { containersProgBundle with oracle := o } :=
  checkBundlePolyTysWfBool_sound (bundle := { containersProgBundle with oracle := o })
    ((checkBundlePolyTysWfBool_congr containersMonoProg
        { containersProgBundle with oracle := o } containersBundle rfl rfl).trans
      containersBundle_polyTysWfBool_ok)

theorem containersBundle_polyTysWf :
    BundlePolyTysWf X86_64 containersMonoProg containersBundle :=
  containersBundle_polyTysWf_withOracle containersBundle.oracle

theorem containersProgBundle_polyTysWf :
    BundlePolyTysWf X86_64 containersMonoProg containersProgBundle :=
  containersProgBundle_polyTysWf_withOracle containersProgOracle

/-- Fuel-bounded computable checker for `ResolvedTyWf` when `r.dynAssocs = []`. -/
def checkResolvedTyWfSimple (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Bool :=
  MiniRust.Poly.checkTyWfFuel T prog r.ty 128 &&
  (r.ty.layout? T == some r.pointee.layout) &&
  MiniRust.Poly.checkPointeeInfoWfFuel T prog r.pointee 128 &&
  r.dynAssocs.isEmpty

theorem checkResolvedTyWfSimple_sound {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : checkResolvedTyWfSimple T prog r = true) :
    ResolvedTyWf T prog r := by
  unfold checkResolvedTyWfSimple at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨MiniRust.Poly.checkTyWfFuel_sound T prog r.ty 128 h1, h2,
    MiniRust.Poly.checkPointeeInfoWfFuel_sound T prog r.pointee 128 h3, ?_⟩
  rw [h4]; trivial

/-- Fuel-bounded computable checker for `ResolvedTraitRefWf`. -/
def checkResolvedTraitRefWfFuel (T : Type) [Target T] (prog : Program) :
    Nat → ResolvedTraitRef → Bool
  | 0 => fun _ => false
  | fuel + 1 => fun tr =>
    match tr with
    | .NoopDestruct => true
    | .UnknownDestruct => true
    | .UnsupportedDynAssocBound _ => true
    | .Builtin _ assocs _ =>
      assocs.all fun p => checkResolvedTyWfSimple T prog p.2
    | .Impl _ tys _ trs =>
      tys.all (checkResolvedTyWfSimple T prog) &&
      trs.all (checkResolvedTraitRefWfFuel T prog fuel)
    | .Dyn _ tys _ dynAssocs _ _ _ _ _ =>
      tys.all (checkResolvedTyWfSimple T prog) &&
      dynAssocs.all fun p =>
        match p.2.2.2 with
        | none => true
        | some r => checkResolvedTyWfSimple T prog r

private theorem checkResolvedTraitRefWfFuel_sound {T : Type} [Target T] {prog : Program} :
    ∀ (fuel : Nat) (tr : ResolvedTraitRef),
      checkResolvedTraitRefWfFuel T prog fuel tr = true →
      ResolvedTraitRefWf T prog tr := by
  intro fuel
  induction fuel with
  | zero => intro _ h; cases h
  | succ fuel ih =>
    intro tr h
    cases tr with
    | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
      unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
    | Builtin _ assocs _ =>
      simp only [checkResolvedTraitRefWfFuel, List.all_eq_true] at h
      unfold ResolvedTraitRefWf ResolvedTraitRefAll
      intro p hp; exact checkResolvedTyWfSimple_sound (h p hp)
    | Impl _ tys _ trs =>
      simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
      unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
      exact ⟨fun r hr => checkResolvedTyWfSimple_sound (h.1 r hr),
        fun sub hsub => ih sub (h.2 sub hsub)⟩
    | Dyn _ tys _ dynAssocs _ _ _ _ _ =>
      simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
      unfold ResolvedTraitRefWf ResolvedTraitRefAll
      refine ⟨fun r hr => checkResolvedTyWfSimple_sound (h.1 r hr), fun p hp r hr => ?_⟩
      have hd := h.2 p hp
      rw [hr] at hd
      exact checkResolvedTyWfSimple_sound hd

def isScalarPolyTyDef : PolyTyDef → Bool
  | .Bool | .Char | .Int _ | .RawByte | .Never | .FnDef | .FnPtr => true
  | _ => false

def isAliasAdtKind : PolyAdtKind → Bool
  | .Alias _ => true
  | _ => false

def isRawScalarPolyTy (bundle : PolyBundle) (q : PolyTyId) : Bool :=
  match getPolyTy? bundle q with
  | .error _ => false
  | .ok qdef => isScalarPolyTyDef qdef

def isPatternBaseClosed (bundle : PolyBundle) (p : PolyTyId) : Bool :=
  match getPolyTy? bundle p with
  | .error _ => false
  | .ok pb =>
    if isScalarPolyTyDef pb then true
    else match pb with
      | .RawPtr q => isRawScalarPolyTy bundle q
      | _ => false

/-- Syntactic closedness check for simple 0-arg scalar/ADT types in `OracleDeclExactNonLegacy`:
    `id` is a primitive scalar, thin raw pointer to a scalar, pattern over one, or 0-arg `.Adt d [] [] []`,
    whose `resolvePoly? ... = .ok r` result is completely independent of `env`! -/
def polyTySimpleClosed (bundle : PolyBundle) (_fuel : Nat) (id : PolyTyId) : Bool :=
  match getPolyTy? bundle id with
  | .error _ => false
  | .ok pdef =>
    if isScalarPolyTyDef pdef then true
    else match pdef with
      | .VTablePtr _ => true
      | .RawPtr q => isRawScalarPolyTy bundle q
      | .Pattern p _ => isPatternBaseClosed bundle p
      | .Adt declId ts cs trs =>
        ts.isEmpty && cs.isEmpty && trs.isEmpty &&
        match findAdt? bundle declId with
        | .ok adt => !isAliasAdtKind adt.kind
        | .error _ => false
      | _ => false

private theorem lookup?_mem_decl_typeArgs {oracle : LayoutOracle} {declId : Nat}
    {mTys : List MiniRust.Ty} {mConsts : List Int} {mPts : List PointeeInfo}
    {rTraits : List ResolvedTraitRef} {mPo : List Bool} {mNt : List ReprCNicheTree}
    {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDak : List (List (Option DynTraitArgKey))} {mDav : List (List NominalTyKey)}
    {mNom : List NominalTyKey} {mRaw : List (Option (Bool × Bool))} {e : OracleEntry}
    (hl : oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw = some e) :
    e ∈ oracle.entries ∧ e.declId = declId ∧ e.typeArgs = mTys := by
  unfold LayoutOracle.lookup? at hl
  cases hf : oracle.entries.find? (fun x => x.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw) with
  | some x =>
    rw [hf] at hl; injection hl with hx; subst hx
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    unfold OracleEntry.matchesKey at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hmem, hp.1.1.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.1.1.2⟩
  | none =>
    rw [hf] at hl; dsimp only at hl
    cases hflt : oracle.entries.filter (fun x => x.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw) with
    | nil => rw [hflt] at hl; cases hl
    | cons x xs =>
      rw [hflt] at hl; dsimp only at hl
      have hxe : x = e := by
        cases hxp : x.pointeeInfo <;> rw [hxp] at hl <;> dsimp only at hl <;>
          (split at hl; { injection hl }; { cases hl })
      subst hxe
      have hx : x ∈ oracle.entries.filter (fun y => y.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw) := by
        rw [hflt]; exact List.mem_cons_self ..
      rw [List.mem_filter] at hx
      have hpair : x.declId = declId ∧ x.typeArgs = mTys := by
        unfold OracleEntry.matchesKeyDestructCompat at hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        exact hx.2.1.1.1.1.1.1.1.1.1.1
      exact ⟨hx.1, hpair.1, hpair.2⟩

/-- Check whether every oracle entry for `(subDecl, subMonoTys)` agrees on `(monoTy, pointeeInfo)`. -/
def checkSubAdtEntriesUnique (bundle : PolyBundle) (subDecl : Nat) (subMonoTys : List MiniRust.Ty) : Bool :=
  match bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) with
  | [] => true
  | e0 :: rest => rest.all fun e => e.monoTy == e0.monoTy && e.pointeeInfo == e0.pointeeInfo

def resolveSubAdtArgMonoTy? (bundle : PolyBundle) (entry : OracleEntry) (t : PolyTyId) :
    Option MiniRust.Ty :=
  match getPolyTy? bundle t with
  | .ok pdef =>
    match pdef with
    | .TypeVar d idx =>
      if d == 0 then entry.typeArgs[idx]?
      else if polyTySimpleClosed bundle 4 t then
        (MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := [], constArgs := [], traitArgs := [] } t true 8 false false).toOption.map (·.ty)
      else none
    | _ =>
      if polyTySimpleClosed bundle 4 t then
        (MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := [], constArgs := [], traitArgs := [] } t true 8 false false).toOption.map (·.ty)
      else none
  | .error _ => none

/-- Computable field-coherence check for `OracleDeclExactNonLegacy` on a given `(bundle, entry, fid)`. -/
def checkOracleFieldCoherent (bundle : PolyBundle) (entry : OracleEntry) : Nat → PolyTyId → Bool
  | 0 => fun _ => false
  | fuel + 1 => fun fid =>
    if polyTySimpleClosed bundle 4 fid then true
    else match getPolyTy? bundle fid with
      | .error _ => false
      | .ok pdef =>
        match pdef with
        | .TypeVar d idx => d == 0 && decide (idx < entry.typeArgs.length)
        | .RawPtr inner =>
          match getPolyTy? bundle inner with
          | .error _ => false
          | .ok idef =>
            match idef with
            | .TypeVar d idx => d == 0 && decide (idx < entry.typeArgs.length)
            | _ => false
        | .Pattern base _ => checkOracleFieldCoherent bundle entry fuel base
        | .TraitType trId assocId ts cs trs =>
          ts.isEmpty && cs.isEmpty && trs.isEmpty &&
          match getTraitRefDef? bundle trId with
          | .error _ => false
          | .ok trDef =>
            match trDef with
            | .Clause d cid _ =>
              d == 0 &&
              match entry.resolvedTraitArgs[cid]? with
              | none => false
              | some rtr =>
                match rtr with
                | .Impl implId itys iconsts itrs =>
                  itys.isEmpty && iconsts.isEmpty && itrs.isEmpty &&
                  match findTraitImpl? bundle implId with
                  | .error _ => false
                  | .ok timpl =>
                    match timpl.types.find? (·.1 == assocId) with
                    | some (_, assocPty) => polyTySimpleClosed bundle 4 assocPty
                    | none => false
                | _ => false
            | _ => false
        | .Adt subDecl subTys cs _ =>
          cs.isEmpty &&
          match findAdt? bundle subDecl with
          | .ok subAdt =>
            !isAliasAdtKind subAdt.kind &&
            match subTys.mapM (resolveSubAdtArgMonoTy? bundle entry) with
            | some subMonoTys => checkSubAdtEntriesUnique bundle subDecl subMonoTys
            | none => false
          | .error _ => false
        | _ => false

def checkAllPolyAdtClausesBool (bundle : PolyBundle) : Bool :=
  bundle.polyTypes.toList.all fun p =>
    match p with
    | .Adt d _ _ trs =>
      match findAdt? bundle d with
      | .ok adt => trs.length == adt.numTraitClauses
      | .error _ => true
    | _ => true

/-- Computable oracle-entries checker for `∀ declId, OracleDeclExactNonLegacy X86_64 prog bundle declId`. -/
def checkOracleEntriesExactBool (prog : Program) (bundle : PolyBundle) : Bool :=
  bundle.oracle.entries.all fun entry =>
    match findAdt? bundle entry.declId with
    | .error _ => false
    | .ok adt =>
      entry.typeArgPointees.length == entry.typeArgs.length &&
      entry.typeArgPointeeOnly.length == entry.typeArgs.length &&
      entry.resolvedTraitArgs.length == adt.numTraitClauses &&
      checkOracleEntryParentsCoherent X86_64 bundle adt entry &&
      entry.resolvedTraitArgs.all (checkResolvedTraitRefWfFuel X86_64 prog 16) &&
      entry.typeArgDynAssocs.all List.isEmpty &&
      (match adt.kind with
       | .Struct fs | .Union fs => fs.all (checkOracleFieldCoherent bundle entry 8)
       | .Enum vs => vs.all fun (_, _, fs) => fs.all (checkOracleFieldCoherent bundle entry 8)
       | .Opaque | .Alias _ => true)

private theorem resolvePoly?_scalar_ty_pointee_eq {bundle : PolyBundle}
    {env₁ env₂ : MonoEnv} {id : PolyTyId} {pdef : PolyTyDef} {allowPo₁ allowPo₂ : Bool}
    {f₁ f₂ : Nat} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok pdef)
    (hp : pdef = .Bool ∨ pdef = .Char ∨ (∃ it, pdef = .Int it) ∨ pdef = .RawByte ∨
      pdef = .Never ∨ pdef = .FnDef ∨ pdef = .FnPtr ∨ (∃ tid, pdef = .VTablePtr tid))
    (hr₁ : MiniRust.Poly.resolvePoly? X86_64 bundle env₁ id allowPo₁ (f₁ + 1) nst₁ nnt₁ = .ok r₁)
    (hr₂ : MiniRust.Poly.resolvePoly? X86_64 bundle env₂ id allowPo₂ (f₂ + 1) nst₂ nnt₂ = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
  rw [hget] at hr₁ hr₂
  rcases hp with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl | ⟨tid, rfl⟩
  all_goals
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
    have heq := hr₁.symm.trans hr₂
    injection heq with h; rw [h]; exact ⟨rfl, rfl⟩

private theorem resolvePoly?_rawPtr_scalar_ty_pointee_eq {bundle : PolyBundle}
    {env₁ env₂ : MonoEnv} {id q : PolyTyId} {qdef : PolyTyDef} {allowPo₁ allowPo₂ : Bool}
    {f₁ f₂ : Nat} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.RawPtr q))
    (hq : getPolyTy? bundle q = .ok qdef)
    (hp : qdef = .Bool ∨ qdef = .Char ∨ (∃ it, qdef = .Int it) ∨ qdef = .RawByte ∨
      qdef = .Never ∨ qdef = .FnDef ∨ qdef = .FnPtr)
    (hr₁ : MiniRust.Poly.resolvePoly? X86_64 bundle env₁ id allowPo₁ (f₁ + 2) nst₁ nnt₁ = .ok r₁)
    (hr₂ : MiniRust.Poly.resolvePoly? X86_64 bundle env₂ id allowPo₂ (f₂ + 2) nst₂ nnt₂ = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
  rw [hget] at hr₁ hr₂
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
  have hmk_eq : MiniRust.Poly.resolveMetaKind? X86_64 bundle env₁ q (f₁ + 1) =
      MiniRust.Poly.resolveMetaKind? X86_64 bundle env₂ q (f₂ + 1) := by
    unfold MiniRust.Poly.resolveMetaKind?
    rw [hq]
    rcases hp with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl
  rw [← hmk_eq] at hr₂
  cases hm : MiniRust.Poly.resolveMetaKind? X86_64 bundle env₁ q (f₁ + 1) with
  | error _ => rw [hm] at hr₁; cases hr₁
  | ok mk =>
    rw [hm] at hr₁ hr₂; dsimp only at hr₁ hr₂
    obtain ⟨sr₁, hsr₁, hv₁⟩ := except_bind_ok hr₁
    obtain ⟨sr₂, hsr₂, hv₂⟩ := except_bind_ok hr₂
    obtain ⟨lay₁, hlay₁, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw mk)) true hsr₁
    obtain ⟨lay₂, hlay₂, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw mk)) true hsr₂
    have hlay_eq : lay₁ = lay₂ := Option.some.inj (hlay₁.symm.trans hlay₂)
    subst hlay_eq
    injection hv₁ with hv₁'; injection hv₂ with hv₂'
    rw [← hv₁', ← hv₂']; exact ⟨rfl, rfl⟩

private theorem isScalarPolyTyDef_cases {pdef : PolyTyDef} (h : isScalarPolyTyDef pdef = true) :
    pdef = .Bool ∨ pdef = .Char ∨ (∃ it, pdef = .Int it) ∨ pdef = .RawByte ∨
      pdef = .Never ∨ pdef = .FnDef ∨ pdef = .FnPtr := by
  cases pdef <;> simp [isScalarPolyTyDef] at h ⊢

private theorem resolvePoly?_simpleClosed_ty_pointee_eq {bundle : PolyBundle}
    {env₁ env₂ : MonoEnv} {id : PolyTyId} {allowPo₁ allowPo₂ : Bool}
    {f₁ f₂ : Nat} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy}
    (hcl : polyTySimpleClosed bundle 4 id = true)
    (hr₁ : MiniRust.Poly.resolvePoly? X86_64 bundle env₁ id allowPo₁ (f₁ + 3) nst₁ nnt₁ = .ok r₁)
    (hr₂ : MiniRust.Poly.resolvePoly? X86_64 bundle env₂ id allowPo₂ (f₂ + 3) nst₂ nnt₂ = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  unfold polyTySimpleClosed at hcl
  cases hg : getPolyTy? bundle id with
  | error _ => rw [hg] at hcl; cases hcl
  | ok pdef =>
    rw [hg] at hcl; dsimp only at hcl
    by_cases hsc : isScalarPolyTyDef pdef = true
    · rcases isScalarPolyTyDef_cases hsc with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inl rfl) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inl rfl)) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inl ⟨it, rfl⟩))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hr₁ hr₂
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hcl
      cases pdef with
      | VTablePtr tid =>
        exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨tid, rfl⟩))))))) hr₁ hr₂
      | RawPtr q =>
        dsimp only at hcl
        unfold isRawScalarPolyTy at hcl
        cases hq : getPolyTy? bundle q with
        | error _ => rw [hq] at hcl; cases hcl
        | ok qdef =>
          rw [hq] at hcl
          exact resolvePoly?_rawPtr_scalar_ty_pointee_eq hg hq (isScalarPolyTyDef_cases hcl) hr₁ hr₂
      | Pattern p patOpt =>
        dsimp only at hcl
        unfold isPatternBaseClosed at hcl
        have hp_eq : ∀ {rb₁ rb₂ : ResolvedTy},
            MiniRust.Poly.resolvePoly? X86_64 bundle env₁ p allowPo₁ (f₁ + 2) nst₁ nnt₁ = .ok rb₁ →
            MiniRust.Poly.resolvePoly? X86_64 bundle env₂ p allowPo₂ (f₂ + 2) nst₂ nnt₂ = .ok rb₂ →
            rb₁.ty = rb₂.ty ∧ rb₁.pointee = rb₂.pointee := by
          intro rb₁ rb₂ h1 h2
          cases hp : getPolyTy? bundle p with
          | error _ => rw [hp] at hcl; cases hcl
          | ok pb =>
            rw [hp] at hcl; dsimp only at hcl
            by_cases hpb : isScalarPolyTyDef pb = true
            · rcases isScalarPolyTyDef_cases hpb with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inl rfl) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inl rfl)) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inl ⟨it, rfl⟩))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h1 h2
            · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hcl
              cases pb with
              | RawPtr q =>
                dsimp only at hcl
                unfold isRawScalarPolyTy at hcl
                cases hq : getPolyTy? bundle q with
                | error _ => rw [hq] at hcl; cases hcl
                | ok qdef =>
                  rw [hq] at hcl
                  exact resolvePoly?_rawPtr_scalar_ty_pointee_eq hp hq (isScalarPolyTyDef_cases hcl) h1 h2
              | _ => cases hcl
        unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
        rw [hg] at hr₁ hr₂
        dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
        cases hb₁ : MiniRust.Poly.resolvePoly? X86_64 bundle env₁ p allowPo₁ (f₁ + 2) nst₁ nnt₁ with
        | error _ => rw [hb₁] at hr₁; cases hr₁
        | ok rb₁ =>
          cases hb₂ : MiniRust.Poly.resolvePoly? X86_64 bundle env₂ p allowPo₂ (f₂ + 2) nst₂ nnt₂ with
          | error _ => rw [hb₂] at hr₂; cases hr₂
          | ok rb₂ =>
            rw [hb₁] at hr₁; rw [hb₂] at hr₂
            obtain ⟨hty, hpt⟩ := hp_eq hb₁ hb₂
            cases patOpt <;> (
              dsimp only at hr₁ hr₂
              injection hr₁ with h1; injection hr₂ with h2
              rw [← h1, ← h2]; simp [hty, hpt])
      | Adt declId tArgs cArgs trArgs =>
        cases tArgs with
        | cons _ _ => cases hcl
        | nil =>
          cases cArgs with
          | cons _ _ => cases hcl
          | nil =>
            cases trArgs with
            | cons _ _ => cases hcl
            | nil =>
              simp only [List.isEmpty_nil, Bool.true_and] at hcl
              cases ha : findAdt? bundle declId with
              | error _ => rw [ha] at hcl; cases hcl
              | ok adt =>
                rw [ha] at hcl
                simp only [Bool.not_eq_true'] at hcl
                have hnotAlias := hcl
                unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
                rw [hg] at hr₁ hr₂
                dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                rw [ha] at hr₁ hr₂
                have hzip_nil : ([] : List PolyTyId).zipIdx = [] := rfl
                rw [hzip_nil] at hr₁ hr₂
                dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                cases hk : adt.kind with
                | Alias _ => rw [hk] at hnotAlias; cases hnotAlias
                | Struct _ | Union _ | Enum _ | Opaque =>
                  rw [hk] at hr₁ hr₂; dsimp only [List.map] at hr₁ hr₂
                  have hr₁ := if_throw_eq_ok hr₁
                  have hr₂ := if_throw_eq_ok hr₂
                  cases hlk : bundle.oracle.lookup? declId [] [] [] [] [] (normNicheTrees [])
                      (normDynAssocs []) (normDynAssocArgKeysList []) [] [] (normRawMarkers []) with
                  | none =>
                    rw [hlk] at hr₁; dsimp only at hr₁
                    have hr₁ := if_throw_eq_ok hr₁
                    rcases ite_eq_ok hr₁ with hr₁ | hr₁
                    · first
                      | (obtain ⟨_, _, hr₁⟩ := except_bind_ok hr₁; split at hr₁ <;> cases hr₁)
                      | (dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure] at hr₁; split at hr₁ <;> cases hr₁)
                    · split at hr₁ <;> cases hr₁
                  | some subE =>
                    rw [hlk] at hr₁ hr₂; dsimp only at hr₁ hr₂
                    have hr₁ := if_throw_eq_ok hr₁
                    have hr₂ := if_throw_eq_ok hr₂
                    cases hpi : subE.pointeeInfo with
                    | none => rw [hpi] at hr₁; cases hr₁
                    | some pi =>
                      rw [hpi] at hr₁ hr₂; dsimp only [List.head?] at hr₁ hr₂
                      have h1 : r₁.ty = subE.monoTy ∧ r₁.pointee = pi := by
                        rcases ite_eq_ok hr₁ with hr₁ | hr₁
                        · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                        · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                          · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                          · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                            · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                              · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                              · first
                                | (obtain ⟨_, _, hr₁⟩ := except_bind_ok hr₁; injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                                | (injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                            · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                      have h2 : r₂.ty = subE.monoTy ∧ r₂.pointee = pi := by
                        rcases ite_eq_ok hr₂ with hr₂ | hr₂
                        · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                        · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                          · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                          · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                            · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                              · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                              · first
                                | (obtain ⟨_, _, hr₂⟩ := except_bind_ok hr₂; injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                                | (injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                            · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      | _ => cases hcl

private theorem gc_forIn_yield_append_ok {α β : Type}
    (g : α → Except String β)
    (step : α → List β → Except String (ForInStep (List β)))
    (h_ok : ∀ x s b, g x = .ok b → step x s = .ok (.yield (s ++ [b])))
    (h_err : ∀ x s e v, g x = .error e → step x s ≠ .ok v) :
    ∀ (xs : List α) (acc rs : List β),
      forIn xs acc step = .ok rs →
      ∃ ys, xs.mapM g = .ok ys ∧ rs = acc ++ ys := by
  intro xs
  induction xs with
  | nil =>
    intro acc rs h
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], rfl, by rw [← h, List.append_nil]⟩
  | cons x xs ih =>
    intro acc rs h
    simp only [List.forIn_cons] at h
    cases hgx : g x with
    | error e =>
      cases hst : step x acc with
      | error _ => rw [hst] at h; cases h
      | ok v => exact False.elim (h_err x acc e v hgx hst)
    | ok b =>
      rw [h_ok x acc b hgx] at h
      dsimp only [bind, Except.bind] at h
      obtain ⟨ys, hmap, hrs⟩ := ih (acc ++ [b]) rs h
      refine ⟨b :: ys, ?_, by rw [hrs, List.append_assoc]; rfl⟩
      simp only [List.mapM_cons, hgx, hmap, bind, Except.bind, Pure.pure, Except.pure]

private theorem checkSubAdtEntriesUnique_agree {bundle : PolyBundle} {subDecl : Nat}
    {subMonoTys : List MiniRust.Ty} {e₁ e₂ : OracleEntry}
    (hu : checkSubAdtEntriesUnique bundle subDecl subMonoTys = true)
    (hm₁ : e₁ ∈ bundle.oracle.entries ∧ e₁.declId = subDecl ∧ e₁.typeArgs = subMonoTys)
    (hm₂ : e₂ ∈ bundle.oracle.entries ∧ e₂.declId = subDecl ∧ e₂.typeArgs = subMonoTys) :
    e₁.monoTy = e₂.monoTy ∧ e₁.pointeeInfo = e₂.pointeeInfo := by
  unfold checkSubAdtEntriesUnique at hu
  have hf₁ : e₁ ∈ bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) := by
    rw [List.mem_filter]; exact ⟨hm₁.1, by simp [hm₁.2.1, hm₁.2.2]⟩
  have hf₂ : e₂ ∈ bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) := by
    rw [List.mem_filter]; exact ⟨hm₂.1, by simp [hm₂.2.1, hm₂.2.2]⟩
  cases hflt : bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) with
  | nil => rw [hflt] at hf₁; cases hf₁
  | cons e0 rest =>
    rw [hflt] at hu hf₁ hf₂; dsimp only at hu
    rw [List.all_eq_true] at hu
    have h1 : e₁.monoTy = e0.monoTy ∧ e₁.pointeeInfo = e0.pointeeInfo := by
      rcases List.mem_cons.mp hf₁ with rfl | hmem
      · exact ⟨rfl, rfl⟩
      · have h := hu e₁ hmem; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
    have h2 : e₂.monoTy = e0.monoTy ∧ e₂.pointeeInfo = e0.pointeeInfo := by
      rcases List.mem_cons.mp hf₂ with rfl | hmem
      · exact ⟨rfl, rfl⟩
      · have h := hu e₂ hmem; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

private theorem resolvePoly?_typeVar0_ty_pt {bundle : PolyBundle} {env : MonoEnv}
    {id idx : Nat} {allowPo : Bool} {f : Nat} {nst nnt : Bool} {r arg : ResolvedTy}
    (hg : getPolyTy? bundle id = .ok (.TypeVar 0 idx))
    (harg : env.tyArgs[idx]? = some arg)
    (hr : MiniRust.Poly.resolvePoly? X86_64 bundle env id allowPo (f + 1) nst nnt = .ok r) :
    r.ty = arg.ty ∧ r.pointee = arg.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr
  rw [hg] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  have hd0 : ((0 : Nat) != 0) = false := rfl
  rw [hd0] at hr; simp only [Bool.false_eq_true, ↓reduceIte, harg] at hr
  cases hpo : arg.isPointeeOnly <;> cases hap : allowPo <;>
    simp [hpo, hap, Bool.false_eq_true, throw, throwThe, MonadExceptOf.throw] at hr
  all_goals (rw [← hr]; exact ⟨rfl, rfl⟩)

private theorem destructCompatList_getElem? {xs bs : List ResolvedTraitRef} {i : Nat} {a : ResolvedTraitRef}
    (h : ResolvedTraitRef.destructCompatList xs bs = true)
    (ha : xs[i]? = some a) :
    ∃ b, bs[i]? = some b ∧ a.destructCompat b = true := by
  induction xs generalizing bs i with
  | nil => simp at ha
  | cons a0 xs' ih =>
    cases bs with
    | nil => cases h
    | cons b0 bs' =>
      unfold ResolvedTraitRef.destructCompatList at h
      simp only [Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
        exact ⟨b0, rfl, h.1⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at ha ⊢
        exact ih h.2 ha

private theorem checkOracleFieldCoherent_sound {bundle : PolyBundle} {entry : OracleEntry}
    {rTys rTys' : List ResolvedTy} {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (htys_eq : entry.typeArgs = rTys.map (·.ty))
    (_hpts_eq : entry.typeArgPointees = rTys.map (·.pointee))
    (hprime_len : rTys'.length = rTys.length)
    (hprime_ty : ∀ i (hi : i < rTys.length), (rTys'[i]'(hprime_len ▸ hi)).ty = (rTys[i]'hi).ty ∧
      (rTys'[i]'(hprime_len ▸ hi)).pointee = (rTys[i]'hi).pointee)
    (htrs_compat : ResolvedTraitRef.destructCompatList entry.resolvedTraitArgs rTraits = true) :
    ∀ (cfuel : Nat) (k : Nat) (fid : PolyTyId) {allowPo : Bool} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy},
      checkOracleFieldCoherent bundle entry cfuel fid = true →
      MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }
        fid allowPo (k + cfuel + 6) nst₁ nnt₁ = .ok r₁ →
      MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
        fid allowPo (k + cfuel + 6) nst₂ nnt₂ = .ok r₂ →
      r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  intro cfuel
  induction cfuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hchk _ _; cases hchk
  | succ cfuel ih =>
    intro k fid allowPo nst₁ nnt₁ nst₂ nnt₂ r₁ r₂ hchk hr₁ hr₂
    have hfuel_eq : k + (cfuel + 1) + 6 = (k + cfuel + 6) + 1 := by omega
    rw [hfuel_eq] at hr₁ hr₂
    unfold checkOracleFieldCoherent at hchk
    by_cases hsc : polyTySimpleClosed bundle 4 fid = true
    · have hf3 : (k + cfuel + 6) + 1 = (k + cfuel + 4) + 3 := by omega
      rw [hf3] at hr₁ hr₂
      exact resolvePoly?_simpleClosed_ty_pointee_eq hsc hr₁ hr₂
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hg : getPolyTy? bundle fid with
      | error _ => rw [hg] at hchk; cases hchk
      | ok pdef =>
        rw [hg] at hchk; dsimp only at hchk
        cases pdef with
        | TypeVar d idx =>
          cases d with
          | succ _ => cases hchk
          | zero =>
            simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hchk
            have hlt : idx < rTys.length := by rw [htys_eq, List.length_map] at hchk; exact hchk
            have hlt' : idx < rTys'.length := hprime_len ▸ hlt
            obtain ⟨ht1, hp1⟩ := resolvePoly?_typeVar0_ty_pt hg (List.getElem?_eq_getElem hlt') hr₁
            obtain ⟨ht2, hp2⟩ := resolvePoly?_typeVar0_ty_pt hg (List.getElem?_eq_getElem hlt) hr₂
            obtain ⟨hte, hpe⟩ := hprime_ty idx hlt
            exact ⟨ht1.trans (hte.trans ht2.symm), hp1.trans (hpe.trans hp2.symm)⟩
        | RawPtr inner =>
          dsimp only at hchk
          cases hgi : getPolyTy? bundle inner with
          | error _ => rw [hgi] at hchk; cases hchk
          | ok idef =>
            rw [hgi] at hchk; dsimp only at hchk
            cases idef with
            | TypeVar d idx =>
              cases d with
              | succ _ => cases hchk
              | zero =>
                simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hchk
                have hlt : idx < rTys.length := by rw [htys_eq, List.length_map] at hchk; exact hchk
                have hlt' : idx < rTys'.length := hprime_len ▸ hlt
                unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
                rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                unfold MiniRust.Poly.resolveMetaKind? at hr₁ hr₂
                rw [hgi] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                simp only [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt,
                  (hprime_ty idx hlt).2] at hr₁ hr₂
                obtain ⟨sr₁, hsr₁, hv₁⟩ := except_bind_ok hr₁
                obtain ⟨sr₂, hsr₂, hv₂⟩ := except_bind_ok hr₂
                obtain ⟨lay₁, hlay₁, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw (rTys[idx]'hlt).pointee.layout.metaKind)) true hsr₁
                obtain ⟨lay₂, hlay₂, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw (rTys[idx]'hlt).pointee.layout.metaKind)) true hsr₂
                have hlay_eq : lay₁ = lay₂ := Option.some.inj (hlay₁.symm.trans hlay₂)
                subst hlay_eq
                simp only [Except.ok.injEq] at hv₁ hv₂
                rw [← hv₁, ← hv₂]; exact ⟨rfl, rfl⟩
            | _ => dsimp only at hchk; cases hchk
        | Pattern base patOpt =>
          dsimp only at hchk
          unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
          rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
          cases hb₁ : MiniRust.Poly.resolvePoly? X86_64 bundle _ base allowPo (k + cfuel + 6) nst₁ nnt₁ with
          | error _ => rw [hb₁] at hr₁; cases hr₁
          | ok rb₁ =>
            cases hb₂ : MiniRust.Poly.resolvePoly? X86_64 bundle _ base allowPo (k + cfuel + 6) nst₂ nnt₂ with
            | error _ => rw [hb₂] at hr₂; cases hr₂
            | ok rb₂ =>
              rw [hb₁] at hr₁; rw [hb₂] at hr₂
              have hrb := ih k base hchk hb₁ hb₂
              cases patOpt <;> (
                dsimp only at hr₁ hr₂
                injection hr₁ with h1; injection hr₂ with h2
                rw [← h1, ← h2]; simp [hrb.1, hrb.2])
        | TraitType trId assocId extraTys extraConsts extraTrs =>
          cases extraTys <;> try (cases hchk; done)
          cases extraConsts <;> try (cases hchk; done)
          cases extraTrs <;> try (cases hchk; done)
          simp only [List.isEmpty_nil, Bool.true_and] at hchk
          cases hgtr : getTraitRefDef? bundle trId with
          | error _ => rw [hgtr] at hchk; cases hchk
          | ok trDef =>
            rw [hgtr] at hchk; dsimp only at hchk
            cases trDef <;> try (cases hchk; done)
            next d cid _ =>
              cases d <;> try (cases hchk; done)
              simp only [beq_self_eq_true, Bool.true_and] at hchk
              cases hcid : entry.resolvedTraitArgs[cid]? with
              | none => rw [hcid] at hchk; cases hchk
              | some rtr =>
                rw [hcid] at hchk; dsimp only at hchk
                cases rtr <;> try (cases hchk; done)
                next implId itys iconsts itrs =>
                  cases itys <;> try (cases hchk; done)
                  cases iconsts <;> try (cases hchk; done)
                  cases itrs <;> try (cases hchk; done)
                  simp only [List.isEmpty_nil, Bool.true_and] at hchk
                  cases hti : findTraitImpl? bundle implId with
                  | error _ => rw [hti] at hchk; cases hchk
                  | ok timpl =>
                    rw [hti] at hchk; dsimp only at hchk
                    cases hfa : timpl.types.find? (·.1 == assocId) with
                    | none => rw [hfa] at hchk; cases hchk
                    | some ap =>
                      rw [hfa] at hchk
                      rcases ap with ⟨_, assocPty⟩; dsimp only at hchk
                      obtain ⟨btr, hbtr_get, hbtr_dc⟩ := destructCompatList_getElem? htrs_compat hcid
                      unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
                      rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                      have hf1 : k + cfuel + 6 = (k + cfuel + 5) + 1 := by omega
                      rw [hf1] at hr₁ hr₂
                      unfold MiniRust.Poly.resolveTraitRef? MiniRust.Poly.resolveTraitRefWithParents? at hr₁ hr₂
                      rw [hgtr] at hr₁ hr₂
                      dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                      have hd0 : ((0 : Nat) != 0) = false := rfl
                      rw [hd0] at hr₁ hr₂
                      simp only [Bool.false_eq_true, ↓reduceIte, hcid, hbtr_get] at hr₁ hr₂
                      cases btr with
                      | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
                        simp [throw, throwThe, MonadExceptOf.throw] at hr₂
                      | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ =>
                        unfold ResolvedTraitRef.destructCompat at hbtr_dc; simp [BEq.beq, ResolvedTraitRef.beq] at hbtr_dc
                      | Impl id2 ts2 cs2 trs2 =>
                        unfold ResolvedTraitRef.destructCompat at hbtr_dc
                        simp only [Bool.and_eq_true, beq_iff_eq] at hbtr_dc
                        rcases hbtr_dc with ⟨⟨⟨hid2, hts2⟩, hcs2⟩, _⟩
                        subst hid2
                        cases ts2 with
                        | cons _ _ => cases hts2
                        | nil =>
                          cases cs2 with
                          | cons _ _ => cases hcs2
                          | nil =>
                            dsimp only at hr₁ hr₂
                            rw [hti] at hr₁ hr₂
                            dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                            rw [hfa] at hr₁ hr₂
                            simp only [List.forIn_nil, Pure.pure, Except.pure] at hr₁ hr₂
                            have hf3 : (k + cfuel + 5) + 1 = (k + cfuel + 3) + 3 := by omega
                            rw [hf3] at hr₁ hr₂
                            exact resolvePoly?_simpleClosed_ty_pointee_eq hchk hr₁ hr₂
        | Adt subDecl subTys subConsts subTrs =>
          dsimp only at hchk
          cases subConsts <;> try (cases hchk; done)
          simp only [List.isEmpty_nil, Bool.true_and] at hchk
          cases hsa : findAdt? bundle subDecl with
          | error _ => rw [hsa] at hchk; cases hchk
          | ok subAdt =>
            rw [hsa] at hchk; dsimp only at hchk
            simp only [Bool.and_eq_true] at hchk
            rcases hchk with ⟨hnotAlias, hmap_ok⟩
            cases hsubM : subTys.mapM (resolveSubAdtArgMonoTy? bundle entry) with
            | none => rw [hsubM] at hmap_ok; cases hmap_ok
            | some subMonoTys =>
              rw [hsubM] at hmap_ok
              unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
              rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
              rw [hsa] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
              let rawResolve (env0 : MonoEnv) (nst0 : Bool) (p : PolyTyId × Nat) : Except String ResolvedTy :=
                MiniRust.Poly.resolvePoly? X86_64 bundle env0 p.1
                  (allowPo || !adtUsesTypeVarByValue bundle subAdt p.2) (k + cfuel + 6)
                  (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle subAdt p.2 (includeZeroArray := true)) true
              have hstep_ty : ∀ (env0 : MonoEnv) (nst0 : Bool),
                  (∀ idx (hi : idx < rTys.length), ∃ arg, env0.tyArgs[idx]? = some arg ∧ arg.ty = (rTys[idx]'hi).ty) →
                  ∀ (ts : List PolyTyId) (off : Nat) (mtys : List MiniRust.Ty) (rs : List ResolvedTy),
                    ts.mapM (resolveSubAdtArgMonoTy? bundle entry) = some mtys →
                    (ts.zipIdx off).mapM (rawResolve env0 nst0) = .ok rs →
                    rs.map (·.ty) = mtys := by
                intro env0 nst0 henv ts
                induction ts with
                | nil =>
                  intro off mtys rs hm hrs
                  simp only [List.mapM_nil, List.zipIdx_nil, Pure.pure, Except.pure,
                    Option.some.injEq, Except.ok.injEq] at hm hrs
                  rw [← hm, ← hrs]; rfl
                | cons t ts' ih_ts =>
                  intro off mtys rs hm hrs
                  cases hm0 : resolveSubAdtArgMonoTy? bundle entry t with
                  | none => simp [List.mapM_cons, hm0, bind, Option.bind] at hm
                  | some m0 =>
                    cases hms' : ts'.mapM (resolveSubAdtArgMonoTy? bundle entry) with
                    | none => simp [List.mapM_cons, hm0, hms', bind, Option.bind] at hm
                    | some ms' =>
                      simp only [List.mapM_cons, hm0, hms', bind, Option.bind, Pure.pure, Option.some.injEq] at hm
                      subst hm
                      simp only [List.zipIdx_cons, List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hrs
                      cases hrt : rawResolve env0 nst0 (t, off) with
                      | error _ => rw [hrt] at hrs; cases hrs
                      | ok rArg =>
                        rw [hrt] at hrs; dsimp only at hrs
                        cases hrs' : (ts'.zipIdx (off + 1)).mapM (rawResolve env0 nst0) with
                        | error _ => rw [hrs'] at hrs; cases hrs
                        | ok rs0 =>
                          rw [hrs'] at hrs; injection hrs with hrs_eq; subst hrs_eq
                          simp only [List.map_cons, ih_ts (off + 1) ms' rs0 hms' hrs', List.cons.injEq, _root_.and_true]
                          dsimp only [rawResolve] at hrt
                          have hf_t : k + cfuel + 6 = (k + cfuel + 3) + 3 := by omega
                          unfold resolveSubAdtArgMonoTy? at hm0
                          by_cases htv : ∃ idx, getPolyTy? bundle t = .ok (.TypeVar 0 idx)
                          · rcases htv with ⟨idx, hgt⟩
                            rw [hgt] at hm0; dsimp only [beq_self_eq_true, ↓reduceIte] at hm0
                            have hlt : idx < rTys.length := by
                              obtain ⟨hlt0, _⟩ := List.getElem?_eq_some_iff.mp hm0
                              rwa [htys_eq, List.length_map] at hlt0
                            obtain ⟨arg, harg, harg_ty⟩ := henv idx hlt
                            have hm0_eq : m0 = (rTys[idx]'hlt).ty := by
                              rw [htys_eq, List.getElem?_map, List.getElem?_eq_getElem hlt] at hm0
                              exact (Option.some.inj hm0).symm
                            have hf1 : k + cfuel + 6 = (k + cfuel + 5) + 1 := by omega
                            rw [hf1] at hrt
                            exact (resolvePoly?_typeVar0_ty_pt hgt harg hrt).1.trans (harg_ty.trans hm0_eq.symm)
                          · have hsc_branch : (if polyTySimpleClosed bundle 4 t then
                                (MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := [], constArgs := [], traitArgs := [] } t true 8 false false).toOption.map (·.ty)
                              else none) = some m0 := by
                              cases hgt' : getPolyTy? bundle t with
                              | error _ => rw [hgt'] at hm0; cases hm0
                              | ok td =>
                                rw [hgt'] at hm0
                                cases td with
                                | TypeVar d idx =>
                                  cases d with
                                  | zero => exact False.elim (htv ⟨idx, hgt'⟩)
                                  | succ _ => exact hm0
                                | _ => exact hm0
                            by_cases hsc_t : polyTySimpleClosed bundle 4 t = true
                            · simp only [hsc_t, ↓reduceIte] at hsc_branch
                              cases hr_emp : MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := [], constArgs := [], traitArgs := [] } t true 8 false false with
                              | error _ => rw [hr_emp] at hsc_branch; cases hsc_branch
                              | ok rEmp =>
                                rw [hr_emp] at hsc_branch; dsimp only [Except.toOption, Option.map] at hsc_branch
                                injection hsc_branch with hm0_eq; subst hm0_eq
                                rw [hf_t] at hrt
                                exact (resolvePoly?_simpleClosed_ty_pointee_eq (f₂ := 5) hsc_t hrt hr_emp).1
                            · simp [hsc_t] at hsc_branch
              obtain ⟨subRs₁, hfor₁, hr₁⟩ := except_bind_ok hr₁
              obtain ⟨subRs₂, hfor₂, hr₂⟩ := except_bind_ok hr₂
              obtain ⟨ys₁, hs₁, hys₁⟩ := gc_forIn_yield_append_ok
                (rawResolve { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } nst₁) _
                (fun x s b hgx => by
                  change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
                  rw [hgx])
                (fun x s e v hgx hbad => by
                  change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
                  rw [hgx] at hbad; dsimp only at hbad
                  split at hbad
                  · split at hbad <;> cases hbad
                  · cases hbad)
                subTys.zipIdx [] subRs₁ hfor₁
              obtain ⟨ys₂, hs₂, hys₂⟩ := gc_forIn_yield_append_ok
                (rawResolve { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } nst₂) _
                (fun x s b hgx => by
                  change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
                  rw [hgx])
                (fun x s e v hgx hbad => by
                  change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
                  rw [hgx] at hbad; dsimp only at hbad
                  split at hbad
                  · split at hbad <;> cases hbad
                  · cases hbad)
                subTys.zipIdx [] subRs₂ hfor₂
              rw [List.nil_append] at hys₁ hys₂
              rw [hys₁] at hr₁; rw [hys₂] at hr₂
              have hmTys₁ : ys₁.map (·.ty) = subMonoTys :=
                hstep_ty _ _ (fun idx hi => ⟨rTys'[idx]'(hprime_len ▸ hi), List.getElem?_eq_getElem (hprime_len ▸ hi), (hprime_ty idx hi).1⟩) subTys 0 subMonoTys ys₁ hsubM hs₁
              have hmTys₂ : ys₂.map (·.ty) = subMonoTys :=
                hstep_ty _ _ (fun idx hi => ⟨rTys[idx]'hi, List.getElem?_eq_getElem hi, rfl⟩) subTys 0 subMonoTys ys₂ hsubM hs₂
              dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
              obtain ⟨trp₁, _, hr₁⟩ := except_bind_ok hr₁
              obtain ⟨trp₂, _, hr₂⟩ := except_bind_ok hr₂
              cases hsk : subAdt.kind with
              | Alias _ => rw [hsk] at hnotAlias; cases hnotAlias
              | Struct _ | Union _ | Enum _ | Opaque =>
                rw [hsk] at hr₁ hr₂; dsimp only at hr₁ hr₂
                have hr₁ := if_throw_eq_ok hr₁
                have hr₂ := if_throw_eq_ok hr₂
                obtain ⟨e₁, pi₁, hm₁, hd₁, ht₁, hpi₁, hty₁, hpt₁⟩ :
                    ∃ subE pi, subE ∈ bundle.oracle.entries ∧ subE.declId = subDecl ∧
                      subE.typeArgs = subMonoTys ∧ subE.pointeeInfo = some pi ∧
                      r₁.ty = subE.monoTy ∧ r₁.pointee = pi := by
                  cases hlk₁ : bundle.oracle.lookup? subDecl (ys₁.map (·.ty)) [] (ys₁.map (·.pointee)) trp₁.1
                      (ys₁.map (·.isPointeeOnly)) (normNicheTrees (ys₁.map (·.nicheTree)))
                      (normDynAssocs (ys₁.map (·.dynAssocs))) (normDynAssocArgKeysList (ys₁.map (·.dynAssocArgKeys)))
                      (ys₁.map (·.dynAssocValKeys)) (ys₁.map (·.nominalKey))
                      (normRawMarkers (ys₁.map ResolvedTy.rawMarkersOpt)) with
                  | none =>
                    rw [hlk₁] at hr₁; dsimp only at hr₁
                    have hr₁ := if_throw_eq_ok hr₁
                    obtain ⟨_, _, hr₁⟩ := except_bind_ok hr₁
                    rcases ite_eq_ok hr₁ with hr₁ | hr₁
                    · first
                      | (obtain ⟨_, _, hr₁⟩ := except_bind_ok hr₁; split at hr₁ <;> cases hr₁)
                      | (dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure] at hr₁; split at hr₁ <;> cases hr₁)
                    · split at hr₁ <;> cases hr₁
                  | some subE =>
                    rw [hlk₁] at hr₁; dsimp only at hr₁
                    obtain ⟨hmem_e, hd_e, ht_e⟩ := lookup?_mem_decl_typeArgs hlk₁
                    have hr₁ := if_throw_eq_ok hr₁
                    cases hpi : subE.pointeeInfo with
                    | none => rw [hpi] at hr₁; cases hr₁
                    | some pi =>
                      rw [hpi] at hr₁; dsimp only at hr₁
                      have h1 : r₁.ty = subE.monoTy ∧ r₁.pointee = pi := by
                        rcases ite_eq_ok hr₁ with hr₁ | hr₁
                        · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                        · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                          · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                          · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                            · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                              · cases hhd : ys₁.head? <;> rw [hhd] at hr₁ <;>
                                  (dsimp only at hr₁; injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                              · first
                                | (obtain ⟨_, _, hr₁⟩ := except_bind_ok hr₁; injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                                | (injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                            · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                      exact ⟨subE, pi, hmem_e, hd_e, ht_e.trans hmTys₁, hpi, h1.1, h1.2⟩
                obtain ⟨e₂, pi₂, hm₂, hd₂, ht₂, hpi₂, hty₂, hpt₂⟩ :
                    ∃ subE pi, subE ∈ bundle.oracle.entries ∧ subE.declId = subDecl ∧
                      subE.typeArgs = subMonoTys ∧ subE.pointeeInfo = some pi ∧
                      r₂.ty = subE.monoTy ∧ r₂.pointee = pi := by
                  cases hlk₂ : bundle.oracle.lookup? subDecl (ys₂.map (·.ty)) [] (ys₂.map (·.pointee)) trp₂.1
                      (ys₂.map (·.isPointeeOnly)) (normNicheTrees (ys₂.map (·.nicheTree)))
                      (normDynAssocs (ys₂.map (·.dynAssocs))) (normDynAssocArgKeysList (ys₂.map (·.dynAssocArgKeys)))
                      (ys₂.map (·.dynAssocValKeys)) (ys₂.map (·.nominalKey))
                      (normRawMarkers (ys₂.map ResolvedTy.rawMarkersOpt)) with
                  | none =>
                    rw [hlk₂] at hr₂; dsimp only at hr₂
                    have hr₂ := if_throw_eq_ok hr₂
                    obtain ⟨_, _, hr₂⟩ := except_bind_ok hr₂
                    rcases ite_eq_ok hr₂ with hr₂ | hr₂
                    · first
                      | (obtain ⟨_, _, hr₂⟩ := except_bind_ok hr₂; split at hr₂ <;> cases hr₂)
                      | (dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure] at hr₂; split at hr₂ <;> cases hr₂)
                    · split at hr₂ <;> cases hr₂
                  | some subE =>
                    rw [hlk₂] at hr₂; dsimp only at hr₂
                    obtain ⟨hmem_e, hd_e, ht_e⟩ := lookup?_mem_decl_typeArgs hlk₂
                    have hr₂ := if_throw_eq_ok hr₂
                    cases hpi : subE.pointeeInfo with
                    | none => rw [hpi] at hr₂; cases hr₂
                    | some pi =>
                      rw [hpi] at hr₂; dsimp only at hr₂
                      have h2 : r₂.ty = subE.monoTy ∧ r₂.pointee = pi := by
                        rcases ite_eq_ok hr₂ with hr₂ | hr₂
                        · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                        · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                          · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                          · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                            · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                              · cases hhd : ys₂.head? <;> rw [hhd] at hr₂ <;>
                                  (dsimp only at hr₂; injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                              · first
                                | (obtain ⟨_, _, hr₂⟩ := except_bind_ok hr₂; injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                                | (injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                            · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                      exact ⟨subE, pi, hmem_e, hd_e, ht_e.trans hmTys₂, hpi, h2.1, h2.2⟩
                obtain ⟨hmono_eq, hpi_eq⟩ := checkSubAdtEntriesUnique_agree hmap_ok ⟨hm₁, hd₁, ht₁⟩ ⟨hm₂, hd₂, ht₂⟩
                rw [hpi₁, hpi₂] at hpi_eq; injection hpi_eq with hpi_eq'
                exact ⟨hty₁.trans (hmono_eq.trans hty₂.symm), hpt₁.trans (hpi_eq'.trans hpt₂.symm)⟩
        | _ => dsimp only at hchk; cases hchk

private theorem zip_all_destructCompat_to_list {xs bs : List ResolvedTraitRef}
    (hlen : xs.length = bs.length)
    (hall : (xs.zip bs).all (fun (a, b) => a.destructCompat b) = true) :
    ResolvedTraitRef.destructCompatList xs bs = true := by
  induction xs generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons => simp at hlen
  | cons a xs' ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      unfold ResolvedTraitRef.destructCompatList
      simp only [Bool.and_eq_true]
      exact ⟨hall.1, ih hlen hall.2⟩

theorem checkBundleOracleExactBool_sound {prog : Program} {bundle : PolyBundle}
    (hfresh : bundle.withFreshClosures = bundle)
    (hcl : checkAllPolyAdtClausesBool bundle = true)
    (hentries : checkOracleEntriesExactBool prog bundle = true) :
    ∀ declId, OracleDeclExactNonLegacy X86_64 prog bundle declId := by
  unfold checkAllPolyAdtClausesBool at hcl
  unfold checkOracleEntriesExactBool at hentries
  rw [List.all_eq_true] at hcl hentries
  intro declId adt hadt
  refine ⟨?_, ?_⟩
  · intro tArgs cArgs trArgs hmem_p
    have hp := hcl (.Adt declId tArgs cArgs trArgs) hmem_p
    dsimp only at hp
    rw [hadt] at hp
    exact beq_iff_eq.mp hp
  · intro entry hmem_e hdecl_e
    have he := hentries entry hmem_e
    rw [hdecl_e, hadt] at he
    dsimp only at he
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
    rcases he with ⟨⟨⟨⟨⟨⟨hl_pt, hl_po⟩, hl_tr⟩, hwit⟩, htr_wf⟩, hda_empty⟩, hf_coh⟩
    refine ⟨hl_pt, hl_po, hl_tr, ?_, ?_, ?_, ?_⟩
    · rw [hfresh]
      exact checkOracleEntryParentsCoherent_sound hwit
    · intro tr htr
      exact checkResolvedTraitRefWfFuel_sound 16 tr (htr_wf tr htr)
    · intro da hda
      rw [List.isEmpty_iff.mp (hda_empty da hda)]
      trivial
    · intro rTys mConsts rTraits _ _ hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
      rw [hfresh] at hr₁
      unfold OracleEntry.matchesKeyDestructCompat at hcompat
      simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      have htys_eq : entry.typeArgs = rTys.map (·.ty) := hcompat.1.1.1.1.1.1.1.1.1.1.2
      have hpts_eq : entry.typeArgPointees = rTys.map (·.pointee) := hcompat.1.1.1.1.1.1.1.1.2
      have htr_len : entry.resolvedTraitArgs.length = rTraits.length := hcompat.1.1.1.1.1.1.1.2.1
      have htr_zip : (entry.resolvedTraitArgs.zip rTraits).all (fun (a, b) => a.destructCompat b) = true :=
        hcompat.1.1.1.1.1.1.1.2.2
      have htrs_compat := zip_all_destructCompat_to_list htr_len htr_zip
      have hprime_len : rTys'.length = rTys.length := by
        dsimp only [rTys']; simp
      have hprime_ty : ∀ i (hi : i < rTys.length),
          (rTys'[i]'(hprime_len ▸ hi)).ty = (rTys[i]'hi).ty ∧
          (rTys'[i]'(hprime_len ▸ hi)).pointee = (rTys[i]'hi).pointee := by
        intro i hi
        dsimp only [rTys']
        simp only [List.getElem_map, List.getElem_zipIdx]
        exact ⟨trivial, trivial⟩
      have hfid_coh : checkOracleFieldCoherent bundle entry 8 fid = true := by
        cases hk : adt.kind with
        | Struct fs | Union fs =>
          rw [hk] at hf_coh hfid
          exact List.all_eq_true.mp hf_coh fid hfid
        | Enum vs =>
          rw [hk] at hf_coh hfid
          rcases hfid with ⟨vn, vd, fs, hmem_v, hmem_f⟩
          have hv := List.all_eq_true.mp hf_coh (vn, vd, fs) hmem_v
          exact List.all_eq_true.mp hv fid hmem_f
        | Opaque | Alias _ =>
          rw [hk] at hfid; exact False.elim hfid
      exact checkOracleFieldCoherent_sound htys_eq hpts_eq hprime_len hprime_ty htrs_compat
        8 50 fid hfid_coh hr₁ hr₂

private theorem containersProgBundle_allPolyAdtClauses :
    checkAllPolyAdtClausesBool containersProgBundle = true := by
  decide +kernel

private theorem containersProgBundle_oracleEntriesExact :
    checkOracleEntriesExactBool containersMonoProg containersProgBundle = true := by
  gc_kernel_cbv

theorem containersProgBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 containersMonoProg containersProgBundle declId :=
  checkBundleOracleExactBool_sound containersProgBundle_withFreshClosures_eq
    containersProgBundle_allPolyAdtClauses containersProgBundle_oracleEntriesExact

/-- Canonical `ProgCtx X86_64` over `containersProgBundle` for any `env` with `env.prog = containersMonoProg`. -/
noncomputable def mkContainersProgCtx (env : GlobalEnv (BasicMem X86_64))
    (hprog : env.prog = containersMonoProg) : ProgCtx X86_64 where
  bundle := containersProgBundle
  env := env
  oracleValid := hprog ▸ containersProgBundle_oracleValid
  polyTysWf := hprog ▸ containersProgBundle_polyTysWf
  oracleExact := fun d => hprog ▸ containersProgBundle_oracleExact d
  noCycleStubs := containersProgBundle_noCycleStubs

/-- `lfn_spec` depends on `ProgCtx` solely through `pc.env`. -/
theorem lfn_spec_env_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc₁ pc₂ : ProgCtx X86_64} (henv : pc₁.env = pc₂.env)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF) :
    lfn_spec pc₁ TermPost func spec = lfn_spec pc₂ TermPost func spec := by
  unfold lfn_spec lfn_wp
  rw [henv]

end ConcreteTypesAndOracle

/-! ## Section 2: Function Declarations, Layout/WF/ABI Helpers, & `MainLocals` -/

section DeclsAndHelpers

def emptyMonoEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }

private def gcDummyFd : MiniRust.LLBC.FunDecl :=
  { id := 0
    itemMeta := { name := "", shortName := "" }
    generics := {}
    signature := { output := .Never } }

private def gcDummyPf : PolyFunction :=
  { id := 0, name := "", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0,
    locals := [], args := [], ret := 0, callingConvention := .Rust, implicitWrites := false,
    blocks := [], start := 0 }

private def gcDummyMfn : Function := makeStartFunction ⟨mkName 0⟩

private def gcDummyFp : MiniRust.LLBC.FnPtr :=
  { kind := .Fun 0, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] } }

private def gcDummyKey : MonoKey := { funId := 0, env := emptyMonoEnv }

private noncomputable def findCrateFunDecl (fid : Nat) : MiniRust.LLBC.FunDecl :=
  ((containersCrate.funDecls.toList[fid]?).join).getD gcDummyFd

noncomputable def arraySumFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 0
noncomputable def firstOfTwoFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 1
noncomputable def sliceSumFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 2
noncomputable def boxAddFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 3
noncomputable def evalDynFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 4
noncomputable def mainFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 5
noncomputable def constValEvalFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 11
noncomputable def doubleValEvalFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 12
noncomputable def constValVtShimFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 38
noncomputable def doubleValVtShimFd : MiniRust.LLBC.FunDecl := findCrateFunDecl 40

private noncomputable def findBundleFun (fid : Nat) : PolyFunction :=
  ((containersProgBundle.functions.toList.take 64).find? (·.id == fid)).getD gcDummyPf

noncomputable def arraySumPf : PolyFunction := findBundleFun 0
noncomputable def firstOfTwoPf : PolyFunction := findBundleFun 1
noncomputable def sliceSumPf : PolyFunction := findBundleFun 2
noncomputable def boxAddPf : PolyFunction := findBundleFun 3
noncomputable def evalDynPf : PolyFunction := findBundleFun 4
noncomputable def mainPf : PolyFunction := findBundleFun 5
noncomputable def constValEvalPf : PolyFunction := findBundleFun 11
noncomputable def doubleValEvalPf : PolyFunction := findBundleFun 12
noncomputable def constValVtShimPf : PolyFunction := findBundleFun 38
noncomputable def doubleValVtShimPf : PolyFunction := findBundleFun 40

def mainName : FnName := ⟨mkName 0⟩
noncomputable def mainMfn : Function := (containersMonoProg.functions.get mainName).getD gcDummyMfn

noncomputable def arraySum3Name : FnName :=
  (containersTbl.fnOfKey { funId := 0, env := { tyArgs := [], constArgs := [3], traitArgs := [] } }).getD mainName
noncomputable def arraySum3Mfn : Function := (containersMonoProg.functions.get arraySum3Name).getD gcDummyMfn

noncomputable def sliceSumName : FnName := (containersTbl.fnOfKey { funId := 2, env := emptyMonoEnv }).getD mainName
noncomputable def sliceSumMfn : Function := (containersMonoProg.functions.get sliceSumName).getD gcDummyMfn

noncomputable def boxAddName : FnName := (containersTbl.fnOfKey { funId := 3, env := emptyMonoEnv }).getD mainName
noncomputable def boxAddMfn : Function := (containersMonoProg.functions.get boxAddName).getD gcDummyMfn

noncomputable def evalDynName : FnName := (containersTbl.fnOfKey { funId := 4, env := emptyMonoEnv }).getD mainName
noncomputable def evalDynMfn : Function := (containersMonoProg.functions.get evalDynName).getD gcDummyMfn

noncomputable def printName : FnName := (containersTbl.fnOfKey { funId := 6, env := emptyMonoEnv }).getD mainName
noncomputable def printMfn : Function := (containersMonoProg.functions.get printName).getD gcDummyMfn

noncomputable def constValEvalName : FnName := (containersTbl.fnOfKey { funId := 11, env := emptyMonoEnv }).getD mainName
noncomputable def constValEvalMfn : Function := (containersMonoProg.functions.get constValEvalName).getD gcDummyMfn

noncomputable def doubleValEvalName : FnName := (containersTbl.fnOfKey { funId := 12, env := emptyMonoEnv }).getD mainName
noncomputable def doubleValEvalMfn : Function := (containersMonoProg.functions.get doubleValEvalName).getD gcDummyMfn

noncomputable def constValVtShimName : FnName := (containersTbl.fnOfKey { funId := 38, env := emptyMonoEnv }).getD mainName
noncomputable def constValVtShimMfn : Function := (containersMonoProg.functions.get constValVtShimName).getD gcDummyMfn

noncomputable def doubleValVtShimName : FnName := (containersTbl.fnOfKey { funId := 40, env := emptyMonoEnv }).getD mainName
noncomputable def doubleValVtShimMfn : Function := (containersMonoProg.functions.get doubleValVtShimName).getD gcDummyMfn

theorem gc_u64_layout : gcU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
theorem gc_bool_layout : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized gcSz1 gcAl1) := by decide
theorem gc_unit_layout : gcUnitTy.layout? X86_64 = some (.Sized gcSz0 gcAl1) := by decide
theorem gc_tupleU64Bool_layout : gcTupleU64BoolTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := by decide
theorem gc_arr3U64_layout : gcArr3U64Ty.layout? X86_64 = some (.Sized gcSz24 gcAl8) := by decide
theorem gc_refShrArr3U64_layout : gcRefShrArr3U64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
theorem gc_refShrSliceU64_layout : gcRefShrSliceU64Ty.layout? X86_64 = some (.Sized gcSz16 gcAl8) := by decide
theorem gc_boxU64_layout : gcBoxU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
theorem gc_structU64_layout : gcStructU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
theorem gc_refShrStructU64_layout : gcRefShrStructU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide

theorem gc_u64_wf (prog : Program) : gcU64Ty.Wf X86_64 prog := by
  unfold Ty.Wf gcU64Ty gcU64Int Ty.checkWf IntType.checkWf; rfl

theorem gc_bool_wf (prog : Program) : MiniRust.Ty.Bool.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf; rfl

theorem gc_unit_wf (prog : Program) : gcUnitTy.Wf X86_64 prog := by
  unfold Ty.Wf gcUnitTy MiniRust.unitTy; cbv

theorem gc_tupleU64Bool_wf (prog : Program) : gcTupleU64BoolTy.Wf X86_64 prog := by
  unfold Ty.Wf gcTupleU64BoolTy gcU64Ty gcU64Int; cbv

theorem gc_u64_noSafePtrs : gcU64Ty.hasNoSafePtrs = true := by cbv
theorem gc_bool_noSafePtrs : MiniRust.Ty.Bool.hasNoSafePtrs = true := by cbv
theorem gc_unit_noSafePtrs : gcUnitTy.hasNoSafePtrs = true := by cbv
theorem gc_tupleU64Bool_noSafePtrs : gcTupleU64BoolTy.hasNoSafePtrs = true := by cbv
theorem gc_arr3U64_noSafePtrs : gcArr3U64Ty.hasNoSafePtrs = true := by cbv
theorem gc_structU64_noSafePtrs : gcStructU64Ty.hasNoSafePtrs = true := by cbv

theorem gc_u64_bringInBounds_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    gcU64Int.bringInBounds (Int.ofNat n) = Int.ofNat n := by
  simp only [IntType.bringInBounds, SpecInt.bringInBounds, gcU64Int]
  have h0 : ({ raw := 8 } : Size).isZero = false := by decide
  change (if ({ raw := 8 } : Size).isZero = true then 0 else Int.emod (Int.ofNat n) (Int.ofNat (2 ^ (({ raw := 8 } : Size).raw * 8)))) = Int.ofNat n
  rw [h0]; dsimp only
  exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn)

theorem gc_u64_canRepresent_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    gcU64Int.canRepresent (Int.ofNat n) = true := by
  simp only [IntType.canRepresent, SpecInt.inBounds, gcU64Int]
  have h0 : ({ raw := 8 } : Size).isZero = false := by decide
  change (!({ raw := 8 } : Size).isZero && (Int.ofNat n == gcU64Int.bringInBounds (Int.ofNat n))) = true
  rw [h0, gc_u64_bringInBounds_of_lt hn]; simp

theorem gc_u64_canRepresent_uint64 (x : UInt64) :
    gcU64Int.canRepresent (Int.ofNat x.toNat) = true :=
  gc_u64_canRepresent_of_lt x.toFin.isLt

theorem gc_u64_val_valid {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (n : UInt64) :
    ⊢@{IProp GF} val_valid X86_64 env (.Int (Int.ofNat n.toNat)) gcU64Ty := by
  unfold val_valid gcU64Ty; ipureintro; exact gc_u64_canRepresent_uint64 n

/-- Reflection helper: every `PolyTyId` matching `checkTyLowers krate 8 bundle ty` resolves to `expectedTy`. -/
def checkAllMatchingPolyTysResolve (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (ty : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  ((List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle ty)).all fun pt =>
    match resolvePolyTy? X86_64 bundle env pt with
    | .ok t => t == expectedTy
    | .error _ => false

theorem resolvePolyTy_of_tyLowers_check {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {ty : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingPolyTysResolve krate bundle env ty expectedTy = true)
    (hlow : TyLowers krate 8 bundle ty pt) :
    resolvePolyTy? X86_64 bundle env pt = .ok expectedTy := by
  unfold checkAllMatchingPolyTysResolve at hchk
  rw [List.all_eq_true] at hchk
  have hlt : pt < bundle.polyTypes.size := by
    cases Nat.lt_or_ge pt bundle.polyTypes.size with
    | inl h => exact h
    | inr hge =>
      have hnone : bundle.polyTypes[pt]? = none := Array.getElem?_eq_none hge
      dsimp only [TyLowers, checkTyLowers] at hlow
      rw [checkTyLowersAux.eq_def] at hlow
      simp [hnone] at hlow
  have hmem : pt ∈ (List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle ty) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hlow⟩
  have hr := hchk pt hmem
  cases hres : resolvePolyTy? X86_64 bundle env pt with
  | error _ => rw [hres] at hr; cases hr
  | ok t => rw [hres] at hr; exact congrArg Except.ok (beq_iff_eq.mp hr)

theorem gc_placeLowersAux_local {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n fuel : Nat}
    (hpl : checkPlaceLowersAux krate 8 bundle { kind := .Local n, ty := ty } mp (fuel + 1) = true) :
    mp = .Local n := by
  cases mp with
  | Local k =>
    unfold checkPlaceLowersAux at hpl
    simp only [beq_iff_eq] at hpl
    exact congrArg PolyPlaceExpr.Local hpl.symm
  | _ => unfold checkPlaceLowersAux at hpl; cases hpl

theorem gc_placeLowers_local {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n : Nat}
    (hpl : PlaceLowers krate 8 bundle { kind := .Local n, ty := ty } mp) :
    mp = .Local n :=
  gc_placeLowersAux_local hpl

theorem gc_opLowersAux_copyLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n fuel : Nat}
    (hop : checkOperandLowersAux krate 8 bundle (.Copy { kind := .Local n, ty := ty }) mOp (fuel + 2) = true) :
    mOp = .Load (.Local n) := by
  have hnone : packedSubsliceInfoAny? krate { kind := .Local n, ty := ty } = none := by
    unfold packedSubsliceInfoAny?; rfl
  cases mOp with
  | Load mp =>
    unfold checkOperandLowersAux at hop
    dsimp only at hop
    rw [hnone] at hop
    dsimp only at hop
    exact congrArg PolyValueExpr.Load (gc_placeLowersAux_local hop)
  | _ =>
    unfold checkOperandLowersAux at hop
    dsimp only at hop
    rw [hnone] at hop
    cases hop

theorem gc_opLowers_copyLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers krate 8 bundle (.Copy { kind := .Local n, ty := ty }) mOp) :
    mOp = .Load (.Local n) :=
  gc_opLowersAux_copyLocal hop

theorem gc_opLowersAux_moveLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n fuel : Nat}
    (hop : checkOperandLowersAux krate 8 bundle (.Move { kind := .Local n, ty := ty }) mOp (fuel + 2) = true) :
    mOp = .Load (.Local n) := by
  have hnone : packedSubsliceInfoAny? krate { kind := .Local n, ty := ty } = none := by
    unfold packedSubsliceInfoAny?; rfl
  cases mOp with
  | Load mp =>
    unfold checkOperandLowersAux at hop
    dsimp only at hop
    rw [hnone] at hop
    dsimp only at hop
    exact congrArg PolyValueExpr.Load (gc_placeLowersAux_local hop)
  | _ =>
    unfold checkOperandLowersAux at hop
    dsimp only at hop
    rw [hnone] at hop
    cases hop

theorem gc_opLowers_moveLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers krate 8 bundle (.Move { kind := .Local n, ty := ty }) mOp) :
    mOp = .Load (.Local n) :=
  gc_opLowersAux_moveLocal hop

theorem gc_constLowers_int {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {v : Int} {it : MiniRust.LLBC.IntegerTy} {cty : MiniRust.LLBC.Ty} {pc : PolyConst}
    (h : ConstLowers krate 8 bundle { kind := .Integer { value := v, ty := it }, ty := cty } pc) :
    pc = .Int v (integerTyToMini 8 it) := by
  dsimp only [ConstLowers, checkConstLowers] at h
  rw [checkConstLowersAux.eq_def] at h
  dsimp only at h
  cases pc with
  | Int iv mit =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2]
  | _ => cases h

theorem gc_opLowers_constInt {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {v : Int} {it : MiniRust.LLBC.IntegerTy} {cty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hop : OperandLowers krate 8 bundle (.Const { kind := .Integer { value := v, ty := it }, ty := cty }) mOp) :
    ∃ pt, mOp = .Constant (.Int v (integerTyToMini 8 it)) pt ∧ TyLowers krate 8 bundle cty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop
  dsimp only at hop
  rw [checkConstOperandLowers.eq_def] at hop
  cases mOp with
  | Constant pc pt =>
    dsimp only at hop
    simp only [Bool.and_eq_true] at hop
    exact ⟨pt, congrArg (PolyValueExpr.Constant · pt) (gc_constLowers_int hop.1), hop.2⟩
  | _ => dsimp only at hop; cases hop

theorem gc_placeInst_local {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {allowPo : Bool} {n : Nat} {mmP : PlaceExpr}
    (h : PlaceInstCore X86_64 bundle prog tbl monoEnv allowPo (.Local n) mmP) :
    mmP = .Local ⟨mkName n⟩ := by
  cases h; rfl

theorem gc_valueInst_loadLocal {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {n : Nat} {mmV : ValueExpr}
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Load (.Local n)) mmV) :
    mmV = .Load (.Local ⟨mkName n⟩) := by
  cases h; next mPlace hp => rw [gc_placeInst_local hp]

theorem gc_valueInst_constInt {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {v : Int} {it : IntType} {pt : PolyTyId} {expectedTy : MiniRust.Ty} {mmV : ValueExpr}
    (hres : resolvePolyTy? X86_64 bundle monoEnv pt = .ok (.Int it))
    (hexp : expectedTy = .Int it)
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Constant (.Int v it) pt) mmV) :
    mmV = .Constant (.Int v) expectedTy := by
  subst hexp
  cases h
  · next a => rw [hres] at a; cases a
  · next a => rw [hres] at a; cases a
  · next a hci => rw [hres] at a; cases a; cases hci; rfl

theorem gc_constLowers_bool {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {b : Bool} {cty : MiniRust.LLBC.Ty} {pc : PolyConst}
    (h : ConstLowers krate 8 bundle { kind := .Bool b, ty := cty } pc) :
    pc = .Bool b := by
  dsimp only [ConstLowers, checkConstLowers] at h
  rw [checkConstLowersAux.eq_def] at h
  cases pc with
  | Bool b2 => dsimp only at h; exact congrArg PolyConst.Bool (beq_iff_eq.mp h).symm
  | _ => cases h

theorem gc_constLowers_var {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {dv : MiniRust.LLBC.DbVar} {cty : MiniRust.LLBC.Ty} {pc : PolyConst}
    (h : ConstLowers krate 8 bundle { kind := .Var dv, ty := cty } pc) :
    pc = .Var dv.depth dv.id := by
  dsimp only [ConstLowers, checkConstLowers] at h
  rw [checkConstLowersAux.eq_def] at h
  cases pc with
  | Var d i =>
    dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2]
  | _ => cases h

theorem gc_opLowers_constBool {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {b : Bool} {cty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hop : OperandLowers krate 8 bundle (.Const { kind := .Bool b, ty := cty }) mOp) :
    ∃ pt, mOp = .Constant (.Bool b) pt ∧ TyLowers krate 8 bundle cty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop; dsimp only at hop
  rw [checkConstOperandLowers.eq_def] at hop
  cases mOp with
  | Constant pc pt =>
    dsimp only at hop; simp only [Bool.and_eq_true] at hop
    exact ⟨pt, congrArg (PolyValueExpr.Constant · pt) (gc_constLowers_bool hop.1), hop.2⟩
  | _ => dsimp only at hop; cases hop

theorem gc_opLowers_constVar {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {dv : MiniRust.LLBC.DbVar} {cty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hop : OperandLowers krate 8 bundle (.Const { kind := .Var dv, ty := cty }) mOp) :
    ∃ pt, mOp = .Constant (.Var dv.depth dv.id) pt ∧ TyLowers krate 8 bundle cty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop; dsimp only at hop
  rw [checkConstOperandLowers.eq_def] at hop
  cases mOp with
  | Constant pc pt =>
    dsimp only at hop; simp only [Bool.and_eq_true] at hop
    exact ⟨pt, congrArg (PolyValueExpr.Constant · pt) (gc_constLowers_var hop.1), hop.2⟩
  | _ => dsimp only at hop; cases hop

theorem gc_valueInst_constBool {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {b : Bool} {pt : PolyTyId} {mmV : ValueExpr}
    (hres : resolvePolyTy? X86_64 bundle monoEnv pt = .ok .Bool)
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Constant (.Bool b) pt) mmV) :
    mmV = .Constant (.Bool b) .Bool := by
  cases h with
  | constant _ _ mTy _ hr _ hci =>
    rw [hres] at hr; injection hr with hm; subst hm
    cases hci; rfl

theorem gc_valueInst_constVar {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {cid : Nat} {val : Int} {pt : PolyTyId} {it : IntType} {mmV : ValueExpr}
    (hres : resolvePolyTy? X86_64 bundle monoEnv pt = .ok (.Int it))
    (hget : monoEnv.constArgs[cid]? = some val)
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Constant (.Var 0 cid) pt) mmV) :
    mmV = .Constant (.Int val) (.Int it) := by
  cases h with
  | constantEnumVar _ _ _ _ _ _ _ _ _ hr _ _ => rw [hres] at hr; cases hr
  | constantUnitVar _ _ _ _ _ hr => rw [hres] at hr; cases hr
  | constant _ _ mTy _ hr _ hci =>
    rw [hres] at hr; injection hr with hm; subst hm
    cases hci with
    | varNonBool _ n _ _ _ hget' =>
      rw [hget] at hget'; injection hget' with hn; subst hn; rfl

/-- Reflection helper enumerating all lowered `PolyCallee`s of an `LLBC.FnPtr` whose `constGenerics`
    are concrete integers, booleans, or DeBruijn variables (e.g. `array_sum::<3>`). -/
def gc_lowerConstSimple? (ptrSize : Nat) (c : MiniRust.LLBC.ConstExpr) : Option PolyConst :=
  match c.kind with
  | .Integer iv => some (.Int iv.value (integerTyToMini ptrSize iv.ty))
  | .Bool b => some (.Bool b)
  | .Var dv => some (.Var dv.depth dv.id)
  | _ => none

private def gc_listProduct {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (gc_listProduct xss).map (x :: ·)

def gc_matchingPolyTys (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (ty : MiniRust.LLBC.Ty) : List PolyTyId :=
  (List.range bundle.polyTypes.size).filter (checkTyLowers krate ptrSize bundle ty)

def gc_matchingTraitRefs (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (tr : MiniRust.LLBC.TraitRef) : List TraitRefId :=
  (List.range bundle.traitRefs.size).filter (checkTraitRefLowers krate ptrSize bundle tr)

def gc_allLoweredCallees? (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (fp : MiniRust.LLBC.FnPtr) : Option (List PolyCallee) :=
  match fp.kind, fp.generics.constGenerics.mapM (gc_lowerConstSimple? ptrSize) with
  | .Fun fid, some cArgs =>
    let tLists := gc_listProduct (fp.generics.types.map (gc_matchingPolyTys krate ptrSize bundle))
    let trLists := gc_listProduct (fp.generics.traitRefs.map (gc_matchingTraitRefs krate ptrSize bundle))
    some (tLists.flatMap fun tArgs => trLists.map fun trArgs =>
      .Fun { funId := fid, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs })
  | _, _ => none

private theorem gc_mem_matchingPolyTys {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {pt : PolyTyId}
    (h : checkTyLowers krate 8 bundle ty pt = true) :
    pt ∈ gc_matchingPolyTys krate 8 bundle ty := by
  simp only [gc_matchingPolyTys, List.mem_filter, List.mem_range]
  refine ⟨?_, h⟩
  cases Nat.lt_or_ge pt bundle.polyTypes.size with
  | inl hlt => exact hlt
  | inr hle =>
    have hnone : bundle.polyTypes[pt]? = none := Array.getElem?_eq_none hle
    dsimp only [checkTyLowers] at h
    rw [checkTyLowersAux.eq_def] at h; simp [hnone] at h

private theorem gc_mem_matchingTraitRefs {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tr : MiniRust.LLBC.TraitRef} {tid : TraitRefId}
    (h : checkTraitRefLowers krate 8 bundle tr tid = true) :
    tid ∈ gc_matchingTraitRefs krate 8 bundle tr := by
  simp only [gc_matchingTraitRefs, List.mem_filter, List.mem_range]
  refine ⟨?_, h⟩
  cases Nat.lt_or_ge tid bundle.traitRefs.size with
  | inl hlt => exact hlt
  | inr hle =>
    have hnone : bundle.traitRefs[tid]? = none := Array.getElem?_eq_none hle
    dsimp only [checkTraitRefLowers] at h
    rw [checkTraitRefLowersAux.eq_def] at h; simp [hnone] at h

private theorem gc_checkTyListLowersAux_mem {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tys : List MiniRust.LLBC.Ty} {pts : List PolyTyId}
    (h : checkTyListLowersAux krate 8 bundle tys pts 64 = true) :
    pts ∈ gc_listProduct (tys.map (gc_matchingPolyTys krate 8 bundle)) := by
  induction tys generalizing pts with
  | nil =>
    cases pts with
    | nil => simp [gc_listProduct]
    | cons => change false = true at h; cases h
  | cons t ts ih =>
    cases pts with
    | nil => change false = true at h; cases h
    | cons p ps =>
      change (checkTyLowersAux krate 8 bundle t p 64 && checkTyListLowersAux krate 8 bundle ts ps 64) = true at h
      simp only [Bool.and_eq_true] at h
      simp only [List.map_cons, gc_listProduct, List.mem_flatMap, List.mem_map]
      exact ⟨p, gc_mem_matchingPolyTys h.1, ps, ih h.2, rfl⟩

private theorem gc_checkTraitRefListLowersAux_mem {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {trs : List MiniRust.LLBC.TraitRef} {tids : List TraitRefId}
    (h : checkTraitRefListLowersAux krate 8 bundle trs tids 64 = true) :
    tids ∈ gc_listProduct (trs.map (gc_matchingTraitRefs krate 8 bundle)) := by
  induction trs generalizing tids with
  | nil =>
    cases tids with
    | nil => simp [gc_listProduct]
    | cons => change false = true at h; cases h
  | cons t ts ih =>
    cases tids with
    | nil => change false = true at h; cases h
    | cons p ps =>
      change (checkTraitRefLowersAux krate 8 bundle t p 64 && checkTraitRefListLowersAux krate 8 bundle ts ps 64) = true at h
      simp only [Bool.and_eq_true] at h
      simp only [List.map_cons, gc_listProduct, List.mem_flatMap, List.mem_map]
      exact ⟨p, gc_mem_matchingTraitRefs h.1, ps, ih h.2, rfl⟩

private theorem gc_checkConstListLowersAux_eq {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {cs : List MiniRust.LLBC.ConstExpr} {pcs cArgs : List PolyConst}
    (hmap : cs.mapM (gc_lowerConstSimple? 8) = some cArgs)
    (h : checkConstListLowersAux krate 8 bundle cs pcs 64 = true) :
    pcs = cArgs := by
  induction cs generalizing pcs cArgs with
  | nil =>
    cases pcs with
    | nil => simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hmap; exact hmap
    | cons => change false = true at h; cases h
  | cons c cs ih =>
    cases pcs with
    | nil => change false = true at h; cases h
    | cons pc pcs' =>
      change (checkConstLowersAux krate 8 bundle c pc 64 && checkConstListLowersAux krate 8 bundle cs pcs' 64) = true at h
      simp only [Bool.and_eq_true] at h
      cases hc0 : gc_lowerConstSimple? 8 c with
      | none => simp [List.mapM_cons, hc0, bind, Option.bind] at hmap
      | some c0 =>
        cases hcs0 : cs.mapM (gc_lowerConstSimple? 8) with
        | none => simp [List.mapM_cons, hc0, hcs0, bind, Option.bind] at hmap
        | some cs0 =>
          simp only [List.mapM_cons, hc0, hcs0, bind, Option.bind, Pure.pure, Option.some.injEq] at hmap
          subst hmap
          have hpc : pc = c0 := by
            unfold gc_lowerConstSimple? at hc0
            cases hck : c.kind <;> rw [hck] at hc0 <;> try cases hc0
            · exact gc_constLowers_bool (show ConstLowers krate 8 bundle { kind := .Bool _, ty := c.ty } pc by
                rcases c with ⟨ck, cty⟩; dsimp only at hck; subst hck; exact h.1)
            · exact gc_constLowers_int (show ConstLowers krate 8 bundle { kind := .Integer _, ty := c.ty } pc by
                rcases c with ⟨ck, cty⟩; dsimp only at hck; subst hck; exact h.1)
            · exact gc_constLowers_var (show ConstLowers krate 8 bundle { kind := .Var _, ty := c.ty } pc by
                rcases c with ⟨ck, cty⟩; dsimp only at hck; subst hck; exact h.1)
          rw [hpc, ih hcs0 h.2]

theorem gc_allLoweredCallees?_mem {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {fp : MiniRust.LLBC.FnPtr} {cands : List PolyCallee} {callee : PolyCallee}
    (hc : gc_allLoweredCallees? krate 8 bundle fp = some cands)
    (hfp : FnPtrLowers krate 8 bundle fp callee) :
    callee ∈ cands := by
  unfold gc_allLoweredCallees? at hc
  cases hk : fp.kind with
  | Fun fid =>
    rw [hk] at hc
    cases hm : fp.generics.constGenerics.mapM (gc_lowerConstSimple? 8) with
    | none => rw [hm] at hc; cases hc
    | some cArgs =>
      rw [hm] at hc; injection hc with hc_eq; subst hc_eq
      unfold FnPtrLowers checkFnPtrLowers at hfp; rw [hk] at hfp
      cases callee with
      | Fun fr =>
        rcases fr with ⟨fid', ta, ca, tra⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hfp
        rcases hfp with ⟨⟨⟨rfl, hta⟩, hca⟩, htra⟩
        have hca_eq := gc_checkConstListLowersAux_eq hm hca; subst hca_eq
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨ta, gc_checkTyListLowersAux_mem hta, tra, gc_checkTraitRefListLowersAux_mem htra, rfl⟩
      | _ => cases hfp
  | _ => rw [hk] at hc; cases hc

def checkAllLoweredCalleesResolveTo (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (tbl : MonoTables) (monoEnv : MonoEnv) (fp : MiniRust.LLBC.FnPtr) (expected : FnName) : Bool :=
  match gc_allLoweredCallees? krate 8 bundle fp with
  | none => false
  | some cands =>
    cands.all fun callee =>
      match resolveCalleeFull? X86_64 bundle monoEnv callee with
      | .ok (.mono key) => tbl.fnOfKey key == some expected
      | _ => false

theorem gc_calleeInst_of_fnPtr {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv}
    {fp : MiniRust.LLBC.FnPtr} {expected fnName : FnName} {callee : PolyCallee}
    (hchk : checkAllLoweredCalleesResolveTo krate bundle tbl monoEnv fp expected = true)
    (hfp : FnPtrLowers krate 8 bundle fp callee)
    (hci : CalleeInst X86_64 bundle prog tbl monoEnv callee (some fnName)) :
    fnName = expected := by
  unfold checkAllLoweredCalleesResolveTo at hchk
  cases hc : gc_allLoweredCallees? krate 8 bundle fp with
  | none => rw [hc] at hchk; cases hchk
  | some cands =>
    rw [hc] at hchk; dsimp only at hchk
    rw [List.all_eq_true] at hchk
    have h1 := hchk callee (gc_allLoweredCallees?_mem hc hfp)
    cases hr : resolveCalleeFull? X86_64 bundle monoEnv callee with
    | error _ => rw [hr] at h1; cases h1
    | ok rc =>
      rw [hr] at h1
      cases rc <;> try (cases h1; done)
      next key =>
        dsimp only at h1; rw [beq_iff_eq] at h1
        cases hci <;> simp_all

def gc_stmtFnPtr? : MiniRust.LLBC.Statement → Option MiniRust.LLBC.FnPtr
  | .Call { func := .Regular fp, .. } _ _ => some fp
  | .Drop _ fp _ _ => some fp
  | _ => none

noncomputable def gc_findLoweredCalleeKey? (monoEnv : MonoEnv) (fp : MiniRust.LLBC.FnPtr) : Option MonoKey :=
  match gc_allLoweredCallees? containersCrate 8 containersBundle fp with
  | some (c :: _) =>
    match resolveCalleeFull? X86_64 containersBundle monoEnv c with
    | .ok (.mono key) => some key
    | _ => none
  | _ => none

noncomputable def gc_findLoweredCalleeFnName? (monoEnv : MonoEnv) (fp : MiniRust.LLBC.FnPtr) : Option FnName :=
  (gc_findLoweredCalleeKey? monoEnv fp).bind containersTbl.fnOfKey

noncomputable def gcRefShrDynEvalTy : MiniRust.Ty := (evalDynMfn.locals.get ⟨mkName 1⟩).getD gcUnitTy
noncomputable def gcNonZeroU64Ty : MiniRust.Ty := (mainMfn.locals.get ⟨mkName 5⟩).getD gcUnitTy
noncomputable def gcOptNonZeroU64Ty : MiniRust.Ty := (mainMfn.locals.get ⟨mkName 6⟩).getD gcUnitTy

private noncomputable def mainBodyStmts : List MiniRust.LLBC.Statement :=
  (mainFd.body.map (·.body.statements)).getD []

private noncomputable def boxAddBodyStmts : List MiniRust.LLBC.Statement :=
  (boxAddFd.body.map (·.body.statements)).getD []

private noncomputable def sliceSumBodyStmts : List MiniRust.LLBC.Statement :=
  (sliceSumFd.body.map (·.body.statements)).getD []

/-- Extract the direct `PolyCallee.Fun` targeting `targetFunId` from a `PolyFunction`'s blocks. -/
def gc_findCalleeInFun (pf : PolyFunction) (targetFunId : Nat) : Option PolyCallee :=
  pf.blocks.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Call (.Fun c) .. => if c.funId == targetFunId then some (.Fun c) else none
    | _ => none

/-- Extract the `.Drop` callee `PolyCallee` from a `PolyFunction`'s blocks. -/
def gc_findDropCalleeInFun (pf : PolyFunction) : Option PolyCallee :=
  pf.blocks.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Drop _ _ callee .. => some callee
    | _ => none

noncomputable def gc_resolveMonoKeyFromCall (callerEnv : MonoEnv) (pf : PolyFunction) (targetFunId : Nat) : Option MonoKey :=
  match gc_findCalleeInFun pf targetFunId with
  | some callee =>
    match resolveCalleeFull? X86_64 (containersSmallLookupBundle containersProgBundle) callerEnv callee with
    | .ok (.mono k) => some k
    | _ => none
  | none => none

noncomputable def gc_resolveMonoKeyFromDrop (callerEnv : MonoEnv) (pf : PolyFunction) : Option MonoKey :=
  match gc_findDropCalleeInFun pf with
  | some callee =>
    match resolveCalleeFull? X86_64 (containersSmallLookupBundle containersProgBundle) callerEnv callee with
    | .ok (.mono k) => some k
    | _ => none
  | none => none

noncomputable def firstOfTwoNzFp : MiniRust.LLBC.FnPtr := ((mainBodyStmts[38]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def firstOfTwoNzKey : MonoKey := (gc_resolveMonoKeyFromCall emptyMonoEnv mainPf 1).getD gcDummyKey
noncomputable def firstOfTwoNzName : FnName := (containersTbl.fnOfKey firstOfTwoNzKey).getD mainName
noncomputable def firstOfTwoNzMfn : Function := (containersMonoProg.functions.get firstOfTwoNzName).getD gcDummyMfn

noncomputable def nonZeroNewFp : MiniRust.LLBC.FnPtr := ((mainBodyStmts[20]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def nonZeroNewKey : MonoKey := (gc_resolveMonoKeyFromCall emptyMonoEnv mainPf 13).getD gcDummyKey
noncomputable def nonZeroNewName : FnName := (containersTbl.fnOfKey nonZeroNewKey).getD mainName
noncomputable def nonZeroNewMfn : Function := (containersMonoProg.functions.get nonZeroNewName).getD gcDummyMfn

noncomputable def optUnwrapNzFp : MiniRust.LLBC.FnPtr := ((mainBodyStmts[21]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def optUnwrapNzKey : MonoKey := (gc_resolveMonoKeyFromCall emptyMonoEnv mainPf 14).getD gcDummyKey
noncomputable def optUnwrapNzName : FnName := (containersTbl.fnOfKey optUnwrapNzKey).getD mainName
noncomputable def optUnwrapNzMfn : Function := (containersMonoProg.functions.get optUnwrapNzName).getD gcDummyMfn

noncomputable def nonZeroGetFp : MiniRust.LLBC.FnPtr := ((mainBodyStmts[40]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def nonZeroGetKey : MonoKey := (gc_resolveMonoKeyFromCall emptyMonoEnv mainPf 15).getD gcDummyKey
noncomputable def nonZeroGetName : FnName := (containersTbl.fnOfKey nonZeroGetKey).getD mainName
noncomputable def nonZeroGetMfn : Function := (containersMonoProg.functions.get nonZeroGetName).getD gcDummyMfn

noncomputable def boxNewU64Fp : MiniRust.LLBC.FnPtr := ((mainBodyStmts[57]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def boxNewU64Key : MonoKey := (gc_resolveMonoKeyFromCall emptyMonoEnv mainPf 16).getD gcDummyKey
noncomputable def boxNewU64Name : FnName := (containersTbl.fnOfKey boxNewU64Key).getD mainName
noncomputable def boxNewU64Mfn : Function := (containersMonoProg.functions.get boxNewU64Name).getD gcDummyMfn

noncomputable def addOverflowU64Fp : MiniRust.LLBC.FnPtr := ((boxAddBodyStmts[10]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def addOverflowU64Key : MonoKey := (gc_resolveMonoKeyFromCall emptyMonoEnv boxAddPf 8).getD gcDummyKey
noncomputable def addOverflowU64Name : FnName := (containersTbl.fnOfKey addOverflowU64Key).getD mainName
noncomputable def addOverflowU64Mfn : Function := (containersMonoProg.functions.get addOverflowU64Name).getD gcDummyMfn

noncomputable def boxDropGlueU64Fp : MiniRust.LLBC.FnPtr := ((boxAddBodyStmts[15]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def boxDropGlueU64Key : MonoKey := (gc_resolveMonoKeyFromDrop emptyMonoEnv boxAddPf).getD gcDummyKey
noncomputable def boxDropGlueU64Name : FnName := (containersTbl.fnOfKey boxDropGlueU64Key).getD mainName
noncomputable def boxDropGlueU64Mfn : Function := (containersMonoProg.functions.get boxDropGlueU64Name).getD gcDummyMfn

noncomputable def sliceLenFp : MiniRust.LLBC.FnPtr := ((sliceSumBodyStmts[12]?).bind gc_stmtFnPtr?).getD gcDummyFp
noncomputable def sliceLenKey : MonoKey := (gc_resolveMonoKeyFromCall emptyMonoEnv sliceSumPf 10).getD gcDummyKey
noncomputable def sliceLenName : FnName := (containersTbl.fnOfKey sliceLenKey).getD mainName
noncomputable def sliceLenMfn : Function := (containersMonoProg.functions.get sliceLenName).getD gcDummyMfn

/-! ### `MainLocals` Sorted Frame Tracker -/

@[reducible] def gcLocalEq (a b : LocalName) : Bool := a.raw.raw == b.raw.raw

theorem gcLocalEq_iff (a b : LocalName) : gcLocalEq a b = true ↔ a = b := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
  simp [gcLocalEq, beq_iff_eq]

theorem gcLocalEq_mkName (a b : Nat) :
    gcLocalEq ⟨mkName a⟩ ⟨mkName b⟩ = (a % 4294967296 == b % 4294967296) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, mkName]
  rw [← UInt32.toNat_inj]
  simp

@[reducible] def gcHasLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) : Bool :=
  match l with
  | [] => false
  | (k, _) :: tl => if gcLocalEq k loc then true else gcHasLocal loc tl

@[reducible] def gcRemoveLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    List (LocalName × α) :=
  match l with
  | [] => []
  | (k, v) :: tl => if gcLocalEq k loc then gcRemoveLocal loc tl else (k, v) :: gcRemoveLocal loc tl

theorem gcHasLocal_eq_false_iff {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    gcHasLocal loc l = false ↔ loc ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [gcHasLocal]
  | cons hd tl ih =>
    rcases hd with ⟨k, _⟩
    simp only [gcHasLocal, List.map_cons, List.mem_cons, not_or]
    cases heq : gcLocalEq k loc
    · have hne : loc ≠ k := fun h => by
        subst h; exact Bool.noConfusion ((gcLocalEq_iff loc loc).mpr rfl ▸ heq)
      simpa [hne] using ih
    · have hkl : loc = k := ((gcLocalEq_iff k loc).mp heq).symm
      simp [hkl]

theorem gcRemoveLocal_eq_filter {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    gcRemoveLocal loc l = l.filter (fun p => decide (p.1 ≠ loc)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [gcRemoveLocal, List.filter_cons]
    cases heq : gcLocalEq k loc
    · have hne : decide (k ≠ loc) = true := decide_eq_true fun h => by
        subst h; exact Bool.noConfusion ((gcLocalEq_iff k k).mpr rfl ▸ heq)
      simp [hne, ih]
    · have hkl : k = loc := (gcLocalEq_iff k loc).mp heq
      subst hkl; simp [ih]

private theorem gcPerm_cons_filter_ne {α β : Type} [DecidableEq α]
    (l : List (α × β)) (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    List.Perm ((k, v) :: l.filter (fun p => decide (p.1 ≠ k))) l := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hflt : tl.filter (fun p => decide (p.1 ≠ k)) = tl := by
        apply List.filter_eq_self.mpr
        intro q hq; simp only [decide_eq_true_eq, ne_eq]
        intro heq; exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [hflt]
    · have hne : hd.1 ≠ k := by
        intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(hd.1, v), hmem', rfl⟩)
      have hih := ih (List.nodup_cons.mp hnd).2 hmem'
      have hd1 : decide (hd.1 ≠ k) = true := decide_eq_true hne
      simp only [List.filter_cons, hd1, ↓reduceIte]; exact (List.Perm.swap hd (k, v) _).trans (hih.cons hd)

private theorem gcMap_fst_filter_ne {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) :
    (l.filter (fun p => decide (p.1 ≠ k))).map Prod.fst = (l.map Prod.fst).filter (fun x => decide (x ≠ k)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h : hd.1 ≠ k
    · have ht : decide (hd.1 ≠ k) = true := decide_eq_true h
      simp only [List.filter_cons, List.map_cons, ht, ↓reduceIte, ih]
    · have hf : decide (hd.1 ≠ k) = false := decide_eq_false h
      simp only [List.filter_cons, List.map_cons, hf, Bool.false_eq_true, ↓reduceIte, ih]

structure MainLocals
    (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (live : List (LocalName × ThinPointer (BasicProvenance Unit))) : Prop where
  sorted : specMapSorted m
  perm   : List.Perm m.entries live
  nodup  : (live.map Prod.fst).Nodup
  gets   : ∀ p ∈ live, m.get p.1 = some p.2

theorem MainLocals.of_perm_sorted
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hsorted : specMapSorted m) (hperm : List.Perm m.entries live) : MainLocals m live :=
  ⟨hsorted, hperm, (hperm.map Prod.fst).nodup_iff.mp (specMap_nodup_keys_of_sorted hsorted),
    fun _ hp => specMap_get_of_perm_sorted hsorted hperm hp⟩

theorem MainLocals.get {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) : m.get loc = some ptr :=
  h.gets (loc, ptr) hmem

theorem MainLocals.get_none {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} (hnotin : gcHasLocal loc live = false) :
    m.get loc = none := by
  have hnotin' := (gcHasLocal_eq_false_iff loc live).mp hnotin
  exact specMap_get_none_of_perm_not_mem h.sorted h.perm fun v hv =>
    hnotin' (List.mem_map.mpr ⟨(loc, v), hv, rfl⟩)

theorem MainLocals.insert_fresh {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} (ptr : ThinPointer (BasicProvenance Unit))
    (hnotin : gcHasLocal loc live = false) :
    MainLocals (m.insertOnly loc ptr) ((loc, ptr) :: live) := by
  have hnotin' := (gcHasLocal_eq_false_iff loc live).mp hnotin
  have hnone := h.get_none hnotin
  refine ⟨specMapSorted_insertOnly m loc ptr h.sorted,
    (specMap_perm_insertOnly_of_get_none m loc ptr hnone).trans (h.perm.cons (loc, ptr)),
    List.nodup_cons.mpr ⟨hnotin', h.nodup⟩, ?_⟩
  intro p hp; simp only [List.mem_cons] at hp
  rcases hp with rfl | hp'
  · exact IrisExt.specMap_get_insertOnly_self m loc ptr
  · have hne : loc ≠ p.1 := fun heq => hnotin' (heq ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
    rw [IrisExt.specMap_get_insertOnly_ne m hne ptr]; exact h.gets p hp'

theorem MainLocals.remove {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) :
    ∃ locals', m.remove loc = (some ptr, locals') ∧ MainLocals locals' (gcRemoveLocal loc live) := by
  rw [gcRemoveLocal_eq_filter]
  obtain ⟨locals', hrem, hs', _, hgets'⟩ := specMap_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem)
  have hperm' : List.Perm m.entries ((loc, ptr) :: locals'.entries) := by
    have hp := specMap_perm_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem)
    rwa [hrem] at hp
  have hperm_flt := gcPerm_cons_filter_ne live h.nodup hmem
  have hperm_out : List.Perm locals'.entries (live.filter (fun p => decide (p.1 ≠ loc))) :=
    ((hperm'.symm.trans h.perm).trans hperm_flt.symm).cons_inv
  have hnodup_out : ((live.filter (fun p => decide (p.1 ≠ loc))).map Prod.fst).Nodup := by
    rw [gcMap_fst_filter_ne]; exact h.nodup.filter _
  refine ⟨locals', hrem, hs', hperm_out, hnodup_out, ?_⟩
  intro p hp; simp only [List.mem_filter, decide_eq_true_eq] at hp; rw [hgets' p.1 hp.2]; exact h.gets p hp.1

theorem gc_stackPlace_widen_eq (id : AllocId) (ba : Address) :
    ({ ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
       aligned := true } : MrPlace) = stackPlace id ba := rfl

theorem gc_sameRuntime_frame
    {callers : SpecList (StackFrame (BasicMem X86_64))} {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {fr0 : StackFrame (BasicMem X86_64)} {th0 th1 : Thread (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th0 th1)
    (hth0 : th0 = { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up }) :
    ∃ fr1, th1 = { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } ∧
      fr1.func = fr0.func ∧ fr1.locals = fr0.locals := by
  rcases hsr with ⟨c', f1, f2, u', h1, h2, hfn, hloc, _⟩; rw [hth0] at h1
  have hst := congrArg Thread.stack h1; have hup := congrArg Thread.unwind_payloads h1; dsimp only at hst hup
  have hrev := congrArg List.reverse hst
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
  have hc : callers = c' := by simpa using congrArg List.reverse hrev.2
  subst hc hup; have hf1 : fr0 = f1 := hrev.1; subst hf1; exact ⟨f2, h2, hfn, hloc⟩

end DeclsAndHelpers

/-! ## Section 3: Foreign Harness (`minirust_print`) & `add_with_overflow` Intrinsic Shim Specs -/

section ShimSpecs

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem gc_localPlace_of_allocInfo (fr : StackFrame (BasicMem X86_64)) (k : Nat) (id : AllocId) (ba : Address)
    (ty : MiniRust.Ty) (sz : Size) (al : Align) (hfty : fr.func.locals.get ⟨mkName k⟩ = some ty)
    (hloc : fr.locals.get ⟨mkName k⟩ = some ⟨ba, some (id, ())⟩) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF} localPlace X86_64 fr k id ba ty sz al := by
  unfold localPlace; iintro H; isplitr; { ipureintro; exact ⟨hfty, hloc⟩ }; iexact H

noncomputable def printSpec (env : GlobalEnv (BasicMem X86_64)) (x : UInt64) (s : String) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat x.toNat), gcU64Ty)]⌝ ∗ output_is env.stdout s)
  Post := fun _ rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout (s ++ toString x.toNat ++ "\n"))

private def gcOptBbEq (o : Option BasicBlock) (bb : BasicBlock) : Bool :=
  match o with
  | some b => b.statements == bb.statements && b.terminator == bb.terminator && b.kind == bb.kind
  | none => false

private theorem gcOptBbEq_sound {o : Option BasicBlock} {bb : BasicBlock}
    (h : gcOptBbEq o bb = true) : o = some bb := by
  cases o with
  | none => cases h
  | some b =>
    rcases b with ⟨ss, tm, kd⟩; rcases bb with ⟨ss', tm', kd'⟩
    simp only [gcOptBbEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, h.2]

private def gcOptIsU64Ty : Option MiniRust.Ty → Bool
  | some (.Int it) => it == gcU64Int
  | _ => false

private theorem gcOptIsU64Ty_sound {o : Option MiniRust.Ty} (h : gcOptIsU64Ty o = true) :
    o = some gcU64Ty := by
  cases o with
  | none => cases h
  | some t =>
    cases t <;> try (cases h; done)
    rename_i it; simp only [gcOptIsU64Ty, beq_iff_eq] at h; rw [h]; rfl

private def gcOptIsUnitTy : Option MiniRust.Ty → Bool
  | some (.Tuple [] hl none) => hl == { «end» := Size.ZERO, align := Align.ONE, packed_align := none }
  | _ => false

private theorem gcOptIsUnitTy_sound {o : Option MiniRust.Ty} (h : gcOptIsUnitTy o = true) :
    o = some MiniRust.unitTy := by
  cases o with
  | none => cases h
  | some t =>
    rcases t with _ | _ | _ | _ | ⟨_ | _, hl, _ | _⟩ | _ | _ | _ | _ | _ <;> try (cases h; done)
    simp only [gcOptIsUnitTy, beq_iff_eq] at h; rw [h]; rfl

/-- Verified specification for the synthesized 2-BB foreign harness shim `minirust_print`,
    appending `toString x.toNat ++ "\n"` to `stdout`. -/
theorem printMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (x : UInt64) (s : String) :
    ⊢@{IProp GF} lfn_spec pc TermPost printMfn (printSpec pc.env x s) := by
  have hstart_p : printMfn.start = ⟨mkName 0⟩ := beq_iff_eq.mp (by gc_kernel_cbv)
  have hret_print : printMfn.ret = ⟨mkName 0⟩ := beq_iff_eq.mp (by gc_kernel_cbv)
  have hargs_print : printMfn.args = [⟨mkName 1⟩] := beq_iff_eq.mp (by gc_kernel_cbv)
  have hloc0_p : printMfn.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := gcOptIsUnitTy_sound (by gc_kernel_cbv)
  have hloc1_p : printMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty := gcOptIsU64Ty_sound (by gc_kernel_cbv)
  let bb0 : BasicBlock := {
    statements := [.Validate (.Local ⟨mkName 1⟩) true],
    terminator := .Intrinsic .PrintStdout [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩),
    kind := .Regular }
  let bb1 : BasicBlock := { statements := [], terminator := .Return, kind := .Regular }
  have hbb0_p : printMfn.blocks.get ⟨mkName 0⟩ = some bb0 := gcOptBbEq_sound (by gc_kernel_cbv)
  have hbb1_p : printMfn.blocks.get ⟨mkName 1⟩ = some bb1 := gcOptBbEq_sound (by gc_kernel_cbv)
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec; imodintro; iapply (lfn_wp_of_LCfgWP κ0 TermPost printMfn (printSpec pc.env x s))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold printSpec at Hpre; icases Hpre with ⟨%hargs, Hout⟩
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = MiniRust.unitTy := by
    rw [hret_print, hloc0_p] at hret_ty; exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr
    icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    change MiniRust.Ty.layout? X86_64 gcUnitTy = some (.Sized sz0 al0) at hlay0
    rw [gc_unit_layout] at hlay0; cases hlay0
    rw [hret_print, hargs_print] at hperm; irevert Hargs_fr; rw [hargs_print, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]; iintro ⟨Harg1, _⟩
    iunfold live_frame_arg_pts at Harg1
    icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have haty1 : aty1 = gcU64Ty := by
      rw [hfn, hloc1_p] at hfty1; exact (Option.some.inj hfty1).symm
    subst haty1; rw [gc_u64_layout] at hlay1; cases hlay1
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some gcU64Ty := by rw [hfn]; exact hloc1_p
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by rw [hfn]; exact hloc0_p
    have Hlp1 := gc_localPlace_of_allocInfo (GF := GF) callee_fr 1 id1 ba1 gcU64Ty gcSz8 gcAl8 hfty1' hget1
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0 := by
      rw [hfn, hnb, hstart_p]; exact hbb0_p
    have hne0 : (callee_fr.next_stmt == bb0.statements.len) = false := by rw [hns]; rfl
    have hstmt0 : bb0.statements.indexAtM callee_fr.next_stmt = .ret (.Validate (.Local ⟨mkName 1⟩) true) := by rw [hns]; rfl
    let RestPrint : IProp GF := iprop(
      stackSlotTok X86_64 id0 .Stack ba0 gcSz0 gcAl1 ∗ stackSlotTok X86_64 id1 .Stack ba1 gcSz8 gcAl8 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (printSpec pc.env x s).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗ threadWP pc.env TermPost tid caller_th'))
    irevert Hp1; dsimp only; rw [gc_stackPlace_widen_eq]; iintro Hp1
    irevert Hun0; rw [gc_stackPlace_widen_eq]; iintro Hun0
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) callee_fr up bb0 (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext
    have Hval_step : iprop(live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
        output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗ RestPrint) ⊢@{IProp GF}
        LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } (.Validate (.Local ⟨mkName 1⟩) true)
          (fun th1 => iprop(∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
            LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ (.Local ⟨mkName 1⟩) true _ _ ?_
      iintro ⟨Hp1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩; ihave #Hlp1_val := Hlp1 $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ callee_fr 1 id1 ba1 gcU64Ty gcSz8 gcAl8
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1_val
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont] Hpl1
      iintro %p_v %ty_v ⟨%hp_v, %hty_v⟩; subst hp_v hty_v; iexists (.Int (Int.ofNat x.toNat))
      isplitr; { ipureintro; exact ⟨hpc ▸ gc_u64_wf _, containers_widePtrWf, gc_u64_noSafePtrs, callers ++ [caller_fr], callee_fr, rfl⟩ }
      isplitl [Hp1]; { dsimp only [stackPlace]; iexact Hp1 }; iintro Hp1; irevert Hp1; dsimp only; iintro Hp1
      iexists callers ++ [caller_fr], callee_fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
      have heq0_1 : (fr1.next_stmt == bb0.statements.len) = true := by dsimp only [fr1]; rw [hns]; rfl
      iapply (lcfg_intrinsic_printStdout containers_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr1 up bb0 [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) ⟨mkName 1⟩ hbb0 heq0_1 rfl (hpc ▸ gc_unit_wf _) s
        iprop(output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
          live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗ RestPrint))
      · iintro ⟨Hout, Hun0, Hp1, Htok0, Htok1, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id1 .Stack ba1 gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
        icases stackSlotTok_extract_info id0 .Stack ba0 gcSz0 gcAl1 $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
        ihave #Hlp1_fr1 := gc_localPlace_of_allocInfo fr1 1 id1 ba1 gcU64Ty gcSz8 gcAl8 hfty1' hget1 $$ Hinfo1'
        ihave #Hlp0_fr1 := gc_localPlace_of_allocInfo fr1 0 id0 ba0 MiniRust.unitTy gcSz0 gcAl1 hfty0' hget0 $$ Hinfo0'
        let th1 : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
        ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th1 fr1 0 id0 ba0
          MiniRust.unitTy gcSz0 gcAl1 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp0_fr1
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hpl0
        iintro %rp %rt ⟨%hrp, %hrt⟩; subst hrp hrt
        ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th1 fr1 1 id1 ba1 gcU64Ty gcSz8 gcAl8 (.own 1)
          (.Int (Int.ofNat x.toNat)) (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) (hpc ▸ gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp1_fr1 Hp1
        iapply (LValTypedListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _
          iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th1 (.Load (.Local ⟨mkName 1⟩))
              (fun mv mty => iprop(⌜mv = .Int (Int.ofNat x.toNat) ∧ mty = gcU64Ty⌝ ∗ live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty)) ∗
            output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗ RestPrint) ?_)
        · iintro ⟨Hlv1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
          iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Htok0 Htok1 HdstU Hcont] Hlv1
          iintro %mv %mty ⟨⟨%hmv, %hmty⟩, Hp1⟩; subst hmv hmty
          ihave Hnil := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th1 $$ []; { itrivial }
          iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hnil
          iintro %evalArgs %heval; subst heval
          isplitr; { ipureintro; refine ⟨rfl, fun p hp => ?_⟩; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; subst hp; exact Or.inl ⟨Int.ofNat x.toNat, rfl⟩ }
          isplitl [Hout]; { iexact Hout }; isplitl [Hun0]; { iexact Hun0 }
          iintro %th4 %hjmp Hout' Hret_pts
          have hth4_eq : th4 = { stack := (callers ++ [caller_fr]) ++ [fr1.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := up } := by
            have h := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up ⟨mkName 1⟩; rw [h] at hjmp; exact ITree.ret.inj hjmp.symm
          subst hth4_eq; let fr2 := fr1.jumpToBlock ⟨mkName 1⟩
          have hbb1 : fr2.func.blocks.get fr2.next_block = some bb1 := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hbb1_p
          have hloc0_2 : fr2.locals.get fr2.func.ret = some ⟨ba0, some (id0, ())⟩ := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn, hret_print]; exact hget0
          have hperm2 : fr2.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := hperm
          obtain ⟨pref, suff, hentries2⟩ := List.append_of_mem (hperm2.mem_iff.mpr (List.mem_cons_self ..))
          have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] (pref ++ suff) := ((hperm2.symm.trans (by rw [hentries2])).trans List.perm_middle).cons_inv
          have hDeref : (emp : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
              langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
            iintro _; have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env unitValue MiniRust.unitTy) := by
              unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
            iapply IrisITree.wpi_wand
            · iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy gc_unit_noSafePtrs); istop; exact hvu
            · iintro %u _; cases u; itrivial
          have hret_fr2 : fr2.func.ret = ⟨mkName 0⟩ := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hret_print
          rw [← hret_fr2] at hentries2; rw [List.append_assoc, show fr1.jumpToBlock ⟨mkName 1⟩ = fr2 from rfl,
            show ([caller_fr] ++ [fr2] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr2] from rfl]
          iapply (lcfg_return_live containers_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F)
            caller_fr fr2 callers up bb1 nb ub caller_ret_ptr ⟨ba0, some (id0, ())⟩ MiniRust.unitTy unitValue pref suff iprop(emp) hbb1 rfl rfl hpop
            (by rw [hret_fr2]; exact hfty0') hloc0_2 hentries2 (hpc ▸ gc_unit_wf _) hDeref)
          isplitr; { itrivial }
          isplitl [Htok0]; { iexists id0, gcSz0, gcAl1; isplitr; { ipureintro; exact ⟨rfl, gc_unit_layout⟩ }; iexact Htok0 }
          isplitl [Hret_pts]; { irevert Hret_pts; dsimp only [stackPlace]; iintro Hret_pts; iexact Hret_pts }
          isplitl [Htok1 Hp1]
          · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr2.func) hperm_rest).mp; dsimp only [listSep]; isplitl [Htok1 Hp1]
            · iunfold live_local_slot_res; iexists id1, gcSz8, gcAl8, gcU64Ty
              isplitr; { ipureintro; exact ⟨by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; exact hfty1', gc_u64_layout, rfl⟩ }
              isplitl [Htok1]; { iexact Htok1 }; iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty); dsimp only [stackPlace]; iexact Hp1
            · itrivial
          isplitl [HdstU]; { iexact HdstU }; iintro _ Hpool Hcaller_pts
          iapply Hcont $$ [] [Hout'] Hpool Hcaller_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
          iunfold printSpec; isplitr; { ipureintro; rfl }
          have hout : (output_is pc.env.stdout (s ++ evalPrintOutput [(.Int (Int.ofNat x.toNat), gcU64Ty)]) : IProp GF) = output_is pc.env.stdout (s ++ toString x.toNat ++ "\n") := by
            simp [evalPrintOutput, String.append_assoc, Int.repr]
          rw [← hout]; iexact Hout'
        · dsimp only [RestPrint]; iframe Hlv1 Hout Hun0 Htok0 Htok1 HdstU Hcont
      · inext; dsimp only [RestPrint]; iframe Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont
    iapply Hval_step; dsimp only [RestPrint]; iframe Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont

def ovRawInt (iop : IntBinOpWithOverflow) (l r : Int) : Int :=
  match iop with
  | .Add => l + r
  | .Sub => l - r
  | .Mul => l * r

@[reducible] def ovRaw (iop : IntBinOpWithOverflow) (x y : UInt64) : Int :=
  ovRawInt iop (Int.ofNat x.toNat) (Int.ofNat y.toNat)

private theorem gc_u64_withOverflow : gcU64Int.withOverflow X86_64 = .ret gcTupleU64BoolTy := rfl

private theorem lval_binOp_intWithOverflow_ov {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem X86_64)) (op : IntBinOpWithOverflow) (left right : ValueExpr)
    (Φ : MrValue → MiniRust.Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ l r int_ty ty,
              ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                int_ty.withOverflow X86_64 = .ret (ty : MiniRust.Ty)⌝ ∗
              let raw := ovRawInt op l r
              Φ (.Tuple [.Int (int_ty.bringInBounds raw), .Bool (!int_ty.canRepresent raw)]) ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.IntWithOverflow op) left right) Φ := by
  cases op <;>
  · refine lval_binOp_intWithOverflow κ γt γf SpawnOblig TermPost tid (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) self _ left right Φ P ?_
    dsimp only [ovRawInt] at hstep
    exact hstep

noncomputable def intWithOverflowSpec (iop : IntBinOpWithOverflow) (x y : UInt64) : LFnSpec GF where
  Pre := fun _ args =>
    iprop(⌜args = [(.Int (Int.ofNat x.toNat), gcU64Ty), (.Int (Int.ofNat y.toNat), gcU64Ty)]⌝)
  Post := fun _ rv =>
    let raw := ovRaw iop x y
    iprop(⌜rv = .Tuple [.Int (gcU64Int.bringInBounds raw), .Bool (!gcU64Int.canRepresent raw)]⌝)

/-- Parametric `lfn_spec` for Charon's 1-BB `add_with_overflow` / `sub_with_overflow` / `mul_with_overflow`
    intrinsic shim on `u64` / `usize` (`X86_64`). -/
theorem intWithOverflowMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (mfn : Function) (iop : IntBinOpWithOverflow)
    (hstart_m : mfn.start = ⟨mkName 0⟩) (hret : mfn.ret = ⟨mkName 0⟩) (hargs_m : mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩])
    (hl0 : mfn.locals.get ⟨mkName 0⟩ = some gcTupleU64BoolTy)
    (hl1 : mfn.locals.get ⟨mkName 1⟩ = some gcU64Ty) (hl2 : mfn.locals.get ⟨mkName 2⟩ = some gcU64Ty)
    (hbb0_m : mfn.blocks.get ⟨mkName 0⟩ = some {
      statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true,
        .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))],
      terminator := .Return, kind := .Regular })
    (x y : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn (intWithOverflowSpec (GF := GF) iop x y) := by
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec; imodintro; iapply (lfn_wp_of_LCfgWP κ0 TermPost mfn (intWithOverflowSpec (GF := GF) iop x y))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold intWithOverflowSpec at Hpre; icases Hpre with %hargs
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = gcTupleU64BoolTy := by rw [hret, hl0] at hret_ty; exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr
    icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rcases (LayoutStrategy.Sized.inj (Option.some.inj (hlay0.symm.trans gc_tupleU64Bool_layout))) with ⟨rfl, rfl⟩
    rw [hret, hargs_m] at hperm; irevert Hargs_fr; rw [hargs_m, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]; iintro ⟨Harg1, Harg2, _⟩
    iunfold live_frame_arg_pts at Harg1 Harg2
    icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    icases Harg2 with ⟨%id2, %sz2, %al2, %aty2, %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have haty1 : aty1 = gcU64Ty := by rw [hfn, hl1] at hfty1; exact (Option.some.inj hfty1).symm
    have haty2 : aty2 = gcU64Ty := by rw [hfn, hl2] at hfty2; exact (Option.some.inj hfty2).symm
    subst haty1 haty2
    rcases (LayoutStrategy.Sized.inj (Option.some.inj (hlay1.symm.trans gc_u64_layout))) with ⟨rfl, rfl⟩
    rcases (LayoutStrategy.Sized.inj (Option.some.inj (hlay2.symm.trans gc_u64_layout))) with ⟨rfl, rfl⟩
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
    rcases p2 with ⟨ba2, prov2⟩; dsimp only at hprov2; subst hprov2
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    let bb0 : BasicBlock := {
      statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true,
        .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))],
      terminator := .Return, kind := .Regular }
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0 := by rw [hfn, hnb, hstart_m]; exact hbb0_m
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget2 : callee_fr.locals.get ⟨mkName 2⟩ = some ⟨ba2, some (id2, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some gcTupleU64BoolTy := by rw [hfn]; exact hl0
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some gcU64Ty := by rw [hfn]; exact hl1
    have hfty2' : callee_fr.func.locals.get ⟨mkName 2⟩ = some gcU64Ty := by rw [hfn]; exact hl2
    irevert Hun0 Hp1 Hp2; dsimp only; rw [gc_stackPlace_widen_eq, gc_stackPlace_widen_eq, gc_stackPlace_widen_eq]; iintro Hun0 Hp1 Hp2
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    have hne0 : (callee_fr.next_stmt == bb0.statements.len) = false := by rw [hns]; rfl
    have hstmt0 : bb0.statements.indexAtM callee_fr.next_stmt = .ret (.Validate (.Local ⟨mkName 1⟩) true) := by rw [hns]; rfl
    let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
    let fr2 : StackFrame (BasicMem X86_64) := { fr1 with next_stmt := fr1.next_stmt + 1 }
    have Hlp1_mk := gc_localPlace_of_allocInfo (GF := GF) callee_fr 1 id1 ba1 gcU64Ty gcSz8 gcAl8 hfty1' hget1
    have Hlp2_mk := gc_localPlace_of_allocInfo (GF := GF) fr1 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hfty2' hget2
    have Hlp0'_mk := gc_localPlace_of_allocInfo (GF := GF) fr2 0 id0 ba0 gcTupleU64BoolTy gcSz16 gcAl8 hfty0' hget0
    have Hlp1'_mk : alloc_info (T := X86_64) id1 .Stack ba1 gcSz8 gcAl8 ⊢@{IProp GF} localPlace X86_64 fr2 1 id1 ba1 gcU64Ty gcSz8 gcAl8 := Hlp1_mk
    have Hlp2'_mk : alloc_info (T := X86_64) id2 .Stack ba2 gcSz8 gcAl8 ⊢@{IProp GF} localPlace X86_64 fr2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 := Hlp2_mk
    let P_step : IProp GF := iprop(
      live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
      live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) gcTupleU64BoolTy ∗
      stackSlotTok X86_64 id0 .Stack ba0 gcSz16 gcAl8 ∗ stackSlotTok X86_64 id1 .Stack ba1 gcSz8 gcAl8 ∗ stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) gcTupleU64BoolTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (intWithOverflowSpec iop x y).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val gcTupleU64BoolTy -∗ threadWP pc.env TermPost tid caller_th'))
    have Hstep1 : P_step ⊢@{IProp GF} LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } (.Validate (.Local ⟨mkName 1⟩) true)
        (fun th1 => iprop(∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
          LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ (.Local ⟨mkName 1⟩) true _ P_step ?_
      iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩; ihave #Hlp1 := Hlp1_mk $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ callee_fr 1 id1 ba1 gcU64Ty gcSz8 gcAl8
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl1
      iintro %pv1 %tv1 ⟨%hpv1, %htv1⟩; subst hpv1 htv1; iexists (.Int (Int.ofNat x.toNat))
      isplitr; { ipureintro; exact ⟨hpc ▸ gc_u64_wf _, containers_widePtrWf, gc_u64_noSafePtrs, callers ++ [caller_fr], callee_fr, rfl⟩ }
      isplitl [Hp1]; { iexact Hp1 }; iintro Hp1; iexists callers ++ [caller_fr], callee_fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      have hne1 : (fr1.next_stmt == bb0.statements.len) = false := by dsimp only [fr1]; rw [hns]; rfl
      have hstmt1 : bb0.statements.indexAtM fr1.next_stmt = .ret (.Validate (.Local ⟨mkName 2⟩) true) := by dsimp only [fr1]; rw [hns]; rfl
      have Hstep2 : P_step ⊢@{IProp GF} LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up } (.Validate (.Local ⟨mkName 2⟩) true)
          (fun th2 => iprop(∃ init2 fr2, ⌜th2.stack = init2 ++ [fr2] ∧ th2.state = .Enabled⌝ ∗
            LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th2 with stack := init2 ++ [{ fr2 with next_stmt := fr2.next_stmt + 1 }] })) := by
        refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ (.Local ⟨mkName 2⟩) true _ P_step ?_
        iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id2 .Stack ba2 gcSz8 gcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩; ihave #Hlp2 := Hlp2_mk $$ Hinfo2
        ihave Hpl2 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ fr1 2 id2 ba2 gcU64Ty gcSz8 gcAl8
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp2
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl2
        iintro %pv2 %tv2 ⟨%hpv2, %htv2⟩; subst hpv2 htv2; iexists (.Int (Int.ofNat y.toNat))
        isplitr; { ipureintro; exact ⟨hpc ▸ gc_u64_wf _, containers_widePtrWf, gc_u64_noSafePtrs, callers ++ [caller_fr], fr1, rfl⟩ }
        isplitl [Hp2]; { iexact Hp2 }; iintro Hp2; iexists callers ++ [caller_fr], fr1; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
        have hne2 : (fr2.next_stmt == bb0.statements.len) = false := by dsimp only [fr2, fr1]; rw [hns]; rfl
        have hstmt2 : bb0.statements.indexAtM fr2.next_stmt = .ret (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))) := by
          dsimp only [fr2, fr1]; rw [hns]; rfl
        let th2 : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
        have Hstep3 : P_step ⊢@{IProp GF} LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2
            (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩))))
            (fun th3 => iprop(∃ init3 fr3, ⌜th3.stack = init3 ++ [fr3] ∧ th3.state = .Enabled⌝ ∗
              LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th3 with stack := init3 ++ [{ fr3 with next_stmt := fr3.next_stmt + 1 }] })) := by
          refine lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) th2 _ _ _ P_step ?_
          iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
          icases stackSlotTok_extract_info id0 .Stack ba0 gcSz16 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
          icases stackSlotTok_extract_info id1 .Stack ba1 gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
          icases stackSlotTok_extract_info id2 .Stack ba2 gcSz8 gcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2'⟩
          ihave #Hlp0' := Hlp0'_mk $$ Hinfo0'; ihave #Hlp1' := Hlp1'_mk $$ Hinfo1'; ihave #Hlp2' := Hlp2'_mk $$ Hinfo2'
          ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) th2 fr2 0 id0 ba0
            gcTupleU64BoolTy gcSz16 gcAl8 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) $$ Hlp0'
          iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl0
          iintro %rp0 %rt0 ⟨%hrp0, %hrt0⟩; subst hrp0 hrt0
          ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th2 fr2 1 id1 ba1 gcU64Ty gcSz8 gcAl8 (.own 1)
            (.Int (Int.ofNat x.toNat)) (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) (hpc ▸ gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp1' Hp1
          ihave Hlv2 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th2 fr2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 (.own 1)
            (.Int (Int.ofNat y.toNat)) (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) (hpc ▸ gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp2' Hp2
          iapply (lval_binOp_intWithOverflow_ov κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) th2 iop
            (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)) _
            iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2 (.Load (.Local ⟨mkName 1⟩))
                (fun v1 t1 => iprop(⌜v1 = .Int (Int.ofNat x.toNat) ∧ t1 = gcU64Ty⌝ ∗ live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty)) ∗
              LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2 (.Load (.Local ⟨mkName 2⟩))
                (fun v2 t2 => iprop(⌜v2 = .Int (Int.ofNat y.toNat) ∧ t2 = gcU64Ty⌝ ∗ live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty)) ∗
              live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) gcTupleU64BoolTy ∗
              stackSlotTok X86_64 id0 .Stack ba0 gcSz16 gcAl8 ∗ stackSlotTok X86_64 id1 .Stack ba1 gcSz8 gcAl8 ∗ stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 ∗
              live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) gcTupleU64BoolTy ∗
              (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
                (intWithOverflowSpec iop x y).Post γt ret_val -∗ NaPool γt F -∗
                live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val gcTupleU64BoolTy -∗ threadWP pc.env TermPost tid caller_th')) ?_)
          · iintro ⟨Hlv1, Hlv2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hlv2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hlv1
            iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp1⟩; subst hv1 ht1
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hlv2
            iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp2⟩; subst hv2 ht2
            iexists Int.ofNat x.toNat, Int.ofNat y.toNat, gcU64Int, gcTupleU64BoolTy
            isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, gc_u64_withOverflow⟩ }
            isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, hpc ▸ gc_tupleU64Bool_wf _⟩ }; isplitl [Hun0]; { iexact Hun0 }
            let raw := ovRaw iop x y
            have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env (.Tuple [.Int (gcU64Int.bringInBounds raw), .Bool (!gcU64Int.canRepresent raw)]) gcTupleU64BoolTy) := by
              unfold val_valid gcTupleU64BoolTy tuple_fields_valid; isplitr; { ipureintro; rfl }
              isplitr; { unfold val_valid gcU64Ty IntType.canRepresent; dsimp only; ipureintro; exact specInt_inBounds_bringInBounds raw .Unsigned { raw := 8 } (by decide) }
              unfold tuple_fields_valid; isplitr; { unfold val_valid; itrivial }; unfold tuple_fields_valid; itrivial
            isplitr; { exact hvu }; iintro Hp0; iexists callers ++ [caller_fr], fr2; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
            let fr3 : StackFrame (BasicMem X86_64) := { fr2 with next_stmt := fr2.next_stmt + 1 }
            have heq3 : (fr3.next_stmt == bb0.statements.len) = true := by dsimp only [fr3, fr2, fr1]; rw [hns]; rfl
            have hloc0_3 : fr3.locals.get fr3.func.ret = some ⟨ba0, some (id0, ())⟩ := by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]; exact hget0
            have hperm3 : fr3.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := hperm
            obtain ⟨pref, suff, hentries3⟩ := List.append_of_mem (hperm3.mem_iff.mpr (List.mem_cons_self ..))
            have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] (pref ++ suff) :=
              ((hperm3.symm.trans (by rw [hentries3])).trans List.perm_middle).cons_inv
            have hDeref : (emp : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang
                (.Tuple [.Int (gcU64Int.bringInBounds raw), .Bool (!gcU64Int.canRepresent raw)]) gcTupleU64BoolTy).run) @>
                langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
              iintro _; iapply IrisITree.wpi_wand
              · iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env _ gcTupleU64BoolTy gc_tupleU64Bool_noSafePtrs); istop; exact hvu
              · iintro %u _; cases u; itrivial
            have hret_fr3 : fr3.func.ret = ⟨mkName 0⟩ := by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]
            rw [← hret_fr3] at hentries3; rw [List.append_assoc, show ([caller_fr] ++ [fr3] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr3] from rfl]
            iapply (lcfg_return_live containers_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F) caller_fr fr3 callers up bb0 nb ub caller_ret_ptr ⟨ba0, some (id0, ())⟩
              gcTupleU64BoolTy (.Tuple [.Int (gcU64Int.bringInBounds raw), .Bool (!gcU64Int.canRepresent raw)]) pref suff iprop(emp) hbb0 heq3 rfl hpop
              (by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]; exact hl0) hloc0_3 hentries3 (hpc ▸ gc_tupleU64Bool_wf _) hDeref)
            isplitr; { itrivial }
            isplitl [Htok0]; { iexists id0, gcSz16, gcAl8; isplitr; { ipureintro; exact ⟨rfl, gc_tupleU64Bool_layout⟩ }; iexact Htok0 }
            isplitl [Hp0]; { irevert Hp0; dsimp only [stackPlace, raw, ovRaw]; iintro Hp0; iexact Hp0 }
            isplitl [Htok1 Hp1 Htok2 Hp2]
            · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr3.func) hperm_rest).mp; dsimp only [listSep]
              isplitl [Htok1 Hp1]
              · iunfold live_local_slot_res; iexists id1, gcSz8, gcAl8, gcU64Ty; isplitr; { ipureintro; exact ⟨hfty1', gc_u64_layout, rfl⟩ }
                isplitl [Htok1]; { iexact Htok1 }; iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty); dsimp only [stackPlace]; iexact Hp1
              isplitl [Htok2 Hp2]
              · iunfold live_local_slot_res; iexists id2, gcSz8, gcAl8, gcU64Ty; isplitr; { ipureintro; exact ⟨hfty2', gc_u64_layout, rfl⟩ }
                isplitl [Htok2]; { iexact Htok2 }; iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty); dsimp only [stackPlace]; iexact Hp2
              · itrivial
            isplitl [HdstU]; { iexact HdstU }; iintro _ Hpool Hcaller_pts
            iapply Hcont $$ [] [] Hpool Hcaller_pts
            · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
            · iunfold intWithOverflowSpec; ipureintro; rfl
          · iframe Hlv1 Hlv2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
        iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr2 up bb0
          (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow iop) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))) hbb0 hne2 hstmt2)
        inext; iapply Hstep3; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up bb0 (.Validate (.Local ⟨mkName 2⟩) true) hbb0 hne1 hstmt1)
      inext; iapply Hstep2; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) callee_fr up bb0 (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext; iapply Hstep1; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont

/-! ### Reusable `LAstWP` `StorageLive` / `StorageDead` Combinators over `MainLocals` -/

theorem gc_step_sl {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (loc : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageLive loc :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (_hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (hnotin : gcHasLocal ⟨mkName loc⟩ live = false) :
    (∀ id ba fr' st',
      ⌜0 < ba ∧ al.isAligned ba = true ∧
        SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        fr'.func = ctx.mfn ∧
        MainLocals fr'.locals ((⟨mkName loc⟩, ⟨ba, some (id, ())⟩) :: live) ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      stackSlotTok X86_64 id .Stack ba sz al -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty -∗
      alloc_info (T := X86_64) id .Stack ba sz al -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageLive loc :: rest) post st := by
  iintro Hk
  iapply (last_storageLive_raw_fresh' hns hmfn hlay hwf)
  iintro %fr_sl %⟨hst_sl, _, _⟩
  have hfr_eq : fr_sl = fr := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl.symm.trans hst)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
  isplitr; · (ipureintro; rw [hfr_eq]; exact hlocs.get_none hnotin)
  iintro %id %ba %fr' %st' %⟨hba, hal, hinb, _, hfn', hloc', _, hst'⟩ Htok Hun
  irevert Hun; rw [gc_stackPlace_widen_eq]; iintro Hun
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok, #Hinfo⟩
  have hlocs' : MainLocals fr'.locals ((⟨mkName loc⟩, ⟨ba, some (id, ())⟩) :: live) := by
    rw [hloc', hfr_eq]; exact hlocs.insert_fresh _ hnotin
  iapply Hk $$ %id %ba %fr' %st' [] Htok Hun Hinfo
  ipureintro; exact ⟨hba, hal, hinb, hfn', hlocs', hst'⟩

theorem gc_step_sd_uninit {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (loc : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageDead loc :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (_hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (hmem : (⟨mkName loc⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (gcRemoveLocal ⟨mkName loc⟩ live) ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  iintro ⟨Htok, Hun, Hk⟩
  iapply (last_storageDead_raw_uninit' hns hmfn hlay hwf)
  iintro %fr_a %⟨hst_a, _, _⟩
  have hfr_eq : fr_a = fr := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_a.symm.trans hst)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
  obtain ⟨locs_exp, hrem_exp, hlocs_exp⟩ := hlocs.remove hmem
  iexists id, ⟨ba, some (id, ())⟩
  isplitr; · (ipureintro; rw [hfr_eq]; exact ⟨hlocs.get hmem, rfl⟩)
  isplitl [Htok]; · iexact Htok
  isplitl [Hun]; · (rw [gc_stackPlace_widen_eq]; iexact Hun)
  iintro %locs' %fr' %st' %⟨hrem', _, _, _, hfn', hloc', hst'⟩
  have hlocs' : MainLocals fr'.locals (gcRemoveLocal ⟨mkName loc⟩ live) := by
    rw [hfr_eq, hrem_exp] at hrem'; injection hrem' with _ h_eq; rw [hloc', ← h_eq]; exact hlocs_exp
  iapply Hk $$ %fr' %st' []; · (ipureintro; exact ⟨hfn', hlocs', hst'⟩)

theorem gc_step_sd_live {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (loc : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageDead loc :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (v : MrValue) (hmem : (⟨mkName loc⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗
      live_place_pts X86_64 pc0.env (stackPlace id ba) (.own 1) v ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (gcRemoveLocal ⟨mkName loc⟩ live) ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  iintro ⟨Htok, Hp, Hk⟩
  ihave Hun := live_place_pts_to_uninit pc0.env (stackPlace id ba) (.own 1) v ty $$ Hp
  iapply (gc_step_sd_uninit loc ty sz al fr hst hfn hlocs hns hmfn hlay hwf id ba hmem)
  iframe Htok Hun Hk

end ShimSpecs

/-! ## Section 4: `Kernel.whnf`-Accelerated Certificate Synthesis (`gc_prove_lowered`, `gc_prove_inst`, `gc_let_ctx`) -/

section GcCertTactics

open Lean Meta Elab Tactic

theorem gc_body_eq_some_getD {fd : MiniRust.LLBC.FunDecl} (d : MiniRust.LLBC.StructuredBody)
    (h : fd.body.isSome = true) : fd.body = some (fd.body.getD d) := by
  cases hb : fd.body with
  | none => rw [hb] at h; cases h
  | some _ => rfl

private def gcReduceCertInput (e : Expr) : MetaM Expr := do
  let e ← Meta.zetaReduce (← instantiateMVars e)
  let unfoldNames : List Lean.Name :=
    [``LLBC.InstCtx.monoEnv, ``LLBC.ProgCtx.bundle, ``LLBC.ProgCtx.env, ``MiniRust.GlobalEnv.prog]
  Meta.transform e (pre := fun sub => do
    if let .proj _ _ _ := sub then
      if let some r ← Meta.reduceProj? sub then
        return .visit r
    let fn := sub.getAppFn
    if let .const n _ := fn then
      let env ← getEnv
      if Bool.or (env.isProjectionFn n) (unfoldNames.contains n) then
        if let some r ← Meta.unfoldDefinition? sub then
          return .visit r.headBeta
    if fn.isLambda && sub.isApp then
      return .visit sub.headBeta
    return .continue)

private partial def gcReduceMonoEnv (e : Expr) : MetaM Expr := do
  let e ← gcReduceCertInput e
  if !e.hasFVar then
    return e
  let e ← Meta.whnf e
  if !e.hasFVar then
    return e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConst then
    let env ← getEnv
    if (env.find? fn.constName!).any (·.isCtor) then
      let args' ← args.mapM fun a => do
        if a.hasFVar then gcReduceMonoEnv a else pure a
      return mkAppN fn args'
  return e

private partial def gcEvalDataWithKernelCbv (tmpls : Array GcWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) : Nat → Expr → TacticM Expr
  | 0, e => return e
  | fuel + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "gcEvalDataWithKernelCbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    let args := w.getAppArgs
    if fn.isConstOf ``Bool.rec && args.size ≥ 4 then
      let (b, _) ← gcEvalClosedBool tmpls cache args[3]!
      let next := mkAppN (if b then args[2]! else args[1]!) (args.extract 4 args.size)
      return ← gcEvalDataWithKernelCbv tmpls cache (fuel + 1) next
    if fn.isConstOf ``Decidable.rec && args.size ≥ 4 then
      let pW ← match Lean.Kernel.whnf env {} args[0]! with | .ok pw => pure pw | .error _ => pure args[0]!
      if pW.isAppOfArity ``Eq 3 && pW.getAppArgs[0]!.isConstOf ``Bool then
        let eqArgs := pW.getAppArgs
        let (bL, pfL) ← gcEvalClosedBool tmpls cache eqArgs[1]!
        let (bR, _) ← gcEvalClosedBool tmpls cache eqArgs[2]!
        let isPos := bL == bR
        let pfProp :=
          if bR then
            if bL then pfL else mkApp2 (mkConst ``gc_not_eq_true_of_eq_false) eqArgs[1]! pfL
          else
            if !bL then pfL else mkApp2 (mkConst ``gc_not_eq_false_of_eq_true) eqArgs[1]! pfL
        let next := mkAppN (mkApp2 args[2]! (toExpr isPos) pfProp) (args.extract 4 args.size)
        return ← gcEvalDataWithKernelCbv tmpls cache (fuel + 1) next
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← gcEvalDataWithKernelCbv tmpls cache fuel args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

elab "gc_prove_lowered" : tactic => withMainContext do
  let goalType ← whnfR (← instantiateMVars (← getMainTarget))
  if !goalType.isAppOfArity ``LLBC.AstFunLowered 5 then
    throwError "gc_prove_lowered: expected `AstFunLowered krate ptrSize bundle fd pf`, got:\n{goalType}"
  let args := goalType.getAppArgs
  let krate ← gcReduceCertInput args[0]!
  let ptrSize ← gcReduceCertInput args[1]!
  let bundle ← gcReduceCertInput args[2]!
  let fd ← gcReduceCertInput args[3]!
  let pf ← gcReduceCertInput args[4]!
  let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunCert?)
    #[krate, ptrSize, bundle, fd, pf, mkNatLit 1024]
  let tmpls ← gcBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  let optCertExpr ← gcEvalDataWithKernelCbv tmpls cache 2048 synthExpr
  if !optCertExpr.isAppOfArity ``Option.some 2 then
    throwError "gc_prove_lowered: `buildAstFunCert?` did not reduce to `some cert`:\n{optCertExpr}"
  let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
  evalTactic (← `(tactic| exact LLBC.checkAstFunLowers_sound (cert := $certStx) (by gc_kernel_cbv)))

elab "gc_prove_inst" : tactic => withMainContext do
  let goalType ← whnfR (← instantiateMVars (← getMainTarget))
  let args := goalType.getAppArgs
  let tmpls ← gcBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  if goalType.isAppOfArity ``LLBC.AstFunInst 8 then
    let T ← gcReduceCertInput args[0]!
    let instT ← gcReduceCertInput args[1]!
    let bundle ← gcReduceCertInput args[2]!
    let prog ← gcReduceCertInput args[3]!
    let tbl ← gcReduceCertInput args[4]!
    let pf ← gcReduceCertInput args[5]!
    let env ← gcReduceMonoEnv args[6]!
    let mfn ← gcReduceCertInput args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let optCertExpr ← gcEvalDataWithKernelCbv tmpls cache 2048 synthExpr
    if !optCertExpr.isAppOfArity ``Option.some 2 then
      throwError "gc_prove_inst: `buildAstFunInstCert?` did not reduce to `some cert`:\n{optCertExpr}"
    let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
    evalTactic (← `(tactic| exact LLBC.checkAstFunInst_sound _ (cert := $certStx) (by gc_kernel_cbv)))
  else if goalType.isAppOfArity ``LLBC.Poly.StandardFunInst 8 then
    let T ← gcReduceCertInput args[0]!
    let instT ← gcReduceCertInput args[1]!
    let bundle ← gcReduceCertInput args[2]!
    let prog ← gcReduceCertInput args[3]!
    let tbl ← gcReduceCertInput args[4]!
    let pf ← gcReduceCertInput args[5]!
    let env ← gcReduceMonoEnv args[6]!
    let mfn ← gcReduceCertInput args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildStandardFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let optCertExpr ← gcEvalDataWithKernelCbv tmpls cache 2048 synthExpr
    if !optCertExpr.isAppOfArity ``Option.some 2 then
      throwError "gc_prove_inst: `buildStandardFunInstCert?` did not reduce to `some cert`:\n{optCertExpr}"
    let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
    evalTactic (← `(tactic| exact LLBC.checkStandardFunInst_sound _ (cert := $certStx) (by gc_kernel_cbv)))
  else
    throwError "gc_prove_inst: expected `AstFunInst ...` or `StandardFunInst ...`, got:\n{goalType}"

macro "gc_mk_ctx "
    κ:term:max tbl:term:max krate:term:max ptrSize:term:max fd:term:max pf:term:max mfn:term:max : tactic =>
  `(tactic| (
    refine AstFunCtx.mk $κ $tbl $krate $ptrSize $fd
      (($fd).body.getD { argCount := 0, locals := [], body := { statements := [] } }) $pf $mfn ?_ ?_ ?_ ?_
    · exact containers_widePtrWf
    · exact gc_body_eq_some_getD _ (by gc_kernel_cbv)
    · gc_prove_lowered
    · gc_prove_inst))

macro "gc_let_ctx " id:ident " := "
    κ:term:max tbl:term:max krate:term:max ptrSize:term:max fd:term:max pf:term:max mfn:term:max : tactic =>
  `(tactic| let $id : AstFunCtx _ _ _ _ := by gc_mk_ctx $κ $tbl $krate $ptrSize $fd $pf $mfn)

end GcCertTactics

end LLBC.Showcases.GenericsAndContainers
