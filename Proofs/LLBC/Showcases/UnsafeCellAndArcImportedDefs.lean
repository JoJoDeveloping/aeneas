/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Tools.ImportMeta
import Proofs.LLBC.AstTactics
import Proofs.LLBC.ImportedAdequacy
import Proofs.LLBC.Lib.CellAndArc

/-!
# Showcase #4 (`UnsafeCellAndArcImportedDefs`): `import_llbc`, `OracleValid`, & Shims

Imports Charon `0.1.341` `Proofs/LLBC/Showcases/rust_arc/arc.llbc` via `import_llbc`, defines
`ArcImportedGF`, proves `OracleValid` / `BundlePolyTysWf` / `OracleDeclExactNonLegacy` on
`arcProgBundle`, and verifies `printMfn_lfn_spec`, `addOverflowU64Mfn_lfn_spec`, and `MainLocals`
`StorageLive` / `StorageDead` combinators.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option compiler.extract_closed false

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArcImported

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

/-! ## Section 1: Charon `import_llbc`, `ArcImportedGF`, & Unconditional `OracleValid` / `ProgCtx` -/

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true)
  "Proofs/LLBC/Showcases/rust_arc/arc.llbc" as arc

section GhostFunctors

/-- Extra ghost functors extending `LLBCGF` with `CellValF` (`MyCell<T>`) and `ArcGhostF` (`MyArc<T>`). -/
noncomputable def arcImportedExtraGF : Nat → GFunctor
  | 0 => ⟨LLBC.Lib.CellValF⟩
  | 1 => ⟨LLBC.Lib.ArcGhostF⟩
  | _ + 2 => ⟨constOF Unit⟩

/-- Closed `BundledGFunctors` carrier for `arcMonoProg` machine adequacy. -/
noncomputable abbrev ArcImportedGF : BundledGFunctors :=
  extendLLBCGF arcImportedExtraGF

noncomputable instance : LLBC.Lib.CellLibGS ArcImportedGF where
  cellValElem := extendLLBCGF_extra arcImportedExtraGF 0 rfl

noncomputable instance : LLBC.Lib.ArcLibGS ArcImportedGF where
  arcElem := extendLLBCGF_extra arcImportedExtraGF 1 rfl

end GhostFunctors

noncomputable section OracleAndProgCtx

theorem arcMonoProg_initOk : arcMonoProg.InitOk X86_64 = true := by
  unfold MiniRust.Program.InitOk
  rw [show (arcMonoProg.checkWf X86_64).isOk = true from
    MiniRust.Poly.checkProgramWfFuel_sound X86_64 arcMonoProg 128 (by decide +kernel)]
  decide +kernel

theorem arc_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf
  rfl

theorem except_isOk_eq_ok_unit {x : Except String Unit} (h : x.isOk = true) : x = .ok () := by
  cases x with
  | error _ => cases h
  | ok u => cases u; rfl

/-- Computable `BundlePolyTysWf` checker (independent of `bundle.oracle`, using direct list indexing
    instead of `Array.size` to avoid O(N²) length scans in the kernel). -/
def checkOnePolyTyWfBool (T : Type) [Target T] (prog : Program) (tys : List PolyTyDef) (p : PolyTyDef) : Bool :=
  match p with
  | .Int i _ => Target.validSize T i.size
  | .DynTrait tid .. => prog.traits.containsKey ⟨mkName tid⟩
  | .VTablePtr tid => prog.traits.containsKey ⟨mkName tid⟩
  | .Pattern base (some pat) =>
    match tys[base]? with
    | some (.Int it _) => (checkPatternCompat (.Int it) pat).isOk
    | some (.RawPtr _ _) => pat == .PatternedPtrNonNull
    | _ => false
  | _ => true

def checkBundlePolyTysWfBool (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Bool :=
  let tys := bundle.polyTypes.toList
  TargetBasicWf T &&
  tys.all (checkOnePolyTyWfBool T prog tys) &&
  bundle.adts.toList.all (fun a =>
    match a.ptrMetadata with
    | some (.VTable tid) => prog.traits.containsKey ⟨mkName tid⟩
    | _ => true)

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
    {env : MonoEnv} {base : PolyTyId} {it : IntType} {ps allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.Int it ps))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel = .ok r) :
    r.ty = .Int it := by
  cases fuel with
  | zero =>
    unfold MiniRust.Poly.resolvePoly? at hr
    simp [throw, throwThe, MonadExceptOf.throw] at hr
  | succ _ =>
    unfold MiniRust.Poly.resolvePoly? at hr
    rw [hget] at hr
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
    obtain ⟨v, hsr, hv⟩ := except_bind_ok hr
    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Int it) true hsr
    simp only [Except.ok.injEq] at hv
    rw [← hv]

private theorem resolvePoly?_rawPtr_ty_exists {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {base inner : PolyTyId} {mutbl : Mutability} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.RawPtr mutbl inner))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel = .ok r) :
    ∃ mk, r.ty = .Ptr (.Raw mk) := by
  cases fuel with
  | zero =>
    unfold MiniRust.Poly.resolvePoly? at hr; cases hr
  | succ _ =>
    unfold MiniRust.Poly.resolvePoly? at hr; rw [hget] at hr
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
    obtain ⟨mk, _, hr1⟩ := except_bind_ok hr
    obtain ⟨v, hsr, hr2⟩ := except_bind_ok hr1
    obtain ⟨_, _, hv⟩ := except_bind_ok hr2
    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Raw mk)) true hsr
    injection hv with hv'; rw [← hv']; exact ⟨mk, rfl⟩

private theorem getPolyTy?_of_toList_some {b : PolyBundle} {id : PolyTyId} {d : PolyTyDef}
    (h : b.polyTypes.toList[id]? = some d) : getPolyTy? b id = .ok d := by
  have ha : b.polyTypes[id]? = some d := by rw [← Array.getElem?_toList]; exact h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp ha
  simp [getPolyTy?, hlt, hget, Pure.pure, Except.pure]

theorem checkBundlePolyTysWfBool_sound {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (h : checkBundlePolyTysWfBool T prog bundle = true) :
    BundlePolyTysWf T prog bundle := by
  unfold checkBundlePolyTysWfBool at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨htgt, hpoly⟩, hadts⟩
  rw [List.all_eq_true] at hpoly hadts
  refine ⟨htgt, ?_, ?_, ?_, ?_, ?_⟩
  · intro it isPtrSized hit; exact hpoly (.Int it isPtrSized) hit
  · intro tid assocs isF isU assocT rawU rawUU autoIds hmem
    exact hpoly (.DynTrait tid assocs isF isU assocT rawU rawUU autoIds) hmem
  · intro tid hmem; exact hpoly (.VTablePtr tid) hmem
  · intro adt tid hmem hpm; have ha := hadts adt hmem; rw [hpm] at ha; exact ha
  · intro base pat hmem env allowPo fuel r _ hr _
    have hp := hpoly (.Pattern base (some pat)) hmem
    unfold checkOnePolyTyWfBool at hp
    dsimp only at hp
    cases hgb : bundle.polyTypes.toList[base]? with
    | none => rw [hgb] at hp; cases hp
    | some bdef =>
      have hgb' := getPolyTy?_of_toList_some hgb
      cases bdef with
      | Int it ps =>
        rw [hgb] at hp; dsimp only at hp
        rw [resolvePoly?_int_ty_eq hgb' hr]; exact except_isOk_eq_ok_unit hp
      | RawPtr mutbl inner =>
        rw [hgb] at hp; dsimp only at hp
        have hpat : pat = .PatternedPtrNonNull := beq_iff_eq.mp hp
        obtain ⟨mk, hty⟩ := resolvePoly?_rawPtr_ty_exists hgb' hr
        rw [hpat, hty]; rfl
      | _ => rw [hgb] at hp; cases hp

private theorem checkBundlePolyTysWfBool_congr {T : Type} [Target T]
    (prog : Program) {b1 b2 : PolyBundle}
    (hp : b1.polyTypes = b2.polyTypes) (ha : b1.adts = b2.adts) :
    checkBundlePolyTysWfBool T prog b1 = checkBundlePolyTysWfBool T prog b2 := by
  unfold checkBundlePolyTysWfBool
  simp only [hp, ha]

private theorem arcBundle_polyTysWfBool_ok :
    checkBundlePolyTysWfBool X86_64 arcMonoProg arcBundle = true := by
  decide +kernel

/-- Universal-oracle `BundlePolyTysWf` for `{ arcBundle with oracle := o }`, holding for EVERY
    `o : LayoutOracle` (used by polymorphic `MyCell<T: Copy>` proofs). -/
theorem arcBundle_polyTysWf_withOracle (o : LayoutOracle) :
    BundlePolyTysWf X86_64 arcMonoProg { arcBundle with oracle := o } :=
  checkBundlePolyTysWfBool_sound (by
    have hcongr : checkBundlePolyTysWfBool X86_64 arcMonoProg { arcBundle with oracle := o } =
        checkBundlePolyTysWfBool X86_64 arcMonoProg arcBundle :=
      checkBundlePolyTysWfBool_congr (T := X86_64) arcMonoProg rfl rfl
    rw [hcongr]
    exact arcBundle_polyTysWfBool_ok)

theorem arcBundle_polyTysWf :
    BundlePolyTysWf X86_64 arcMonoProg arcBundle :=
  arcBundle_polyTysWf_withOracle arcBundle.oracle

theorem arcBundle_noCycleStubs : OracleNoCycleStubs arcBundle := by
  intro e he
  have hall : arcBundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

end OracleAndProgCtx

section SmallWitnessElab
open Lean Elab Command Meta

private partial def collectListExprElems (e : Expr) : Array Expr :=
  if e.isAppOfArity ``List.append 3 then
    collectListExprElems (e.getArg! 1) ++ collectListExprElems (e.getArg! 2)
  else if e.isAppOfArity ``List.cons 3 then
    #[e.getArg! 1] ++ collectListExprElems (e.getArg! 2)
  else
    #[]

private partial def mkBalancedListExpr (ty : Expr) (elems : Array Expr) (lo hi : Nat) : Expr :=
  let len := hi - lo
  if len <= 32 then
    let nil := mkApp (mkConst ``List.nil [Level.zero]) ty
    Id.run do
      let mut acc := nil
      let mut i := hi
      while i > lo do
        i := i - 1
        acc := mkApp3 (mkConst ``List.cons [Level.zero]) ty elems[i]! acc
      return acc
  else
    let mid := lo + len / 2
    mkApp3 (mkConst ``List.append [Level.zero]) ty
      (mkBalancedListExpr ty elems lo mid)
      (mkBalancedListExpr ty elems mid hi)

private def extractNatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => e.getAppArgs.findSome? fun a => match a with | .lit (.natVal n) => some n | _ => none

private def sliceArrayExpr (arrExpr : Expr) (maxLen : Nat) : MetaM Expr := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "sliceArrayExpr: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := collectListExprElems (arrExpr.getArg! 1)
  let sliced := elems.extract 0 (Nat.min maxLen elems.size)
  return mkApp2 (mkConst ``Array.mk [Level.zero]) ty (mkBalancedListExpr ty sliced 0 sliced.size)

private def filterNatArrayExprLt (arrExpr : Expr) (bound : Nat) : MetaM (Expr × Bool) := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "filterNatArrayExprLt: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := collectListExprElems (arrExpr.getArg! 1)
  let kept := elems.filter fun x => match extractNatLit? x with | some n => n <= bound | none => false
  return (mkApp2 (mkConst ``Array.mk [Level.zero]) ty (mkBalancedListExpr ty kept 0 kept.size), !kept.isEmpty)

private def isU64IntTypeExpr (itExpr : Expr) : Bool :=
  let iArgs := itExpr.getAppArgs
  match iArgs[0]?, iArgs[1]? with
  | some sExpr, some szExpr =>
    sExpr.isConstOf ``Specr.Signedness.Unsigned &&
    match szExpr.getAppArgs[0]? >>= extractNatLit? with
    | some 8 => true
    | _ => extractNatLit? szExpr == some 8
  | _, _ => false

private def isSimpleNominalKeyExpr (allowedIds : List Nat) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let fn := e.getAppFn
    if fn.isConstOf ``MiniRust.Poly.NominalTyKey.bool then
      true
    else if fn.isConstOf ``MiniRust.Poly.NominalTyKey.int then
      match e.getAppArgs[0]? with
      | some itExpr => isU64IntTypeExpr itExpr
      | none => false
    else if fn.isConstOf ``MiniRust.Poly.NominalTyKey.nonNull ||
            fn.isConstOf ``MiniRust.Poly.NominalTyKey.pattern then
      match e.getAppArgs[0]? with
      | some base => isSimpleNominalKeyExpr allowedIds fuel base
      | none => false
    else if fn.isConstOf ``MiniRust.Poly.NominalTyKey.rawPtr ||
            fn.isConstOf ``MiniRust.Poly.NominalTyKey.ref then
      match e.getAppArgs[1]? with
      | some base => isSimpleNominalKeyExpr allowedIds fuel base
      | none => false
    else if fn.isConstOf ``MiniRust.Poly.NominalTyKey.adt then
      let args := e.getAppArgs
      match args[0]? >>= extractNatLit?, args[1]?, args[2]? with
      | some d, some subExpr, some cExpr =>
        allowedIds.contains d &&
        (collectListExprElems cExpr).isEmpty &&
        (collectListExprElems subExpr).all (isSimpleNominalKeyExpr allowedIds fuel)
      | _, _, _ => false
    else
      false

private def addSmallWitnessDecl (stx : Syntax) (declName : Lean.Name) (tyExpr valExpr : Expr) : CommandElabM Unit := do
  liftTermElabM do
    let env ← getEnv
    let height := valExpr.foldConsts 0 fun c h =>
      match env.find? c with
      | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
      | _ => h
    addDecl (.defnDecl {
      name := declName, levelParams := [], type := tyExpr, value := valExpr,
      hints := .regular height, safety := .safe
    })
    modifyEnv (Lean.addNoncomputable · declName)
    addDeclarationRangesFromSyntax declName stx

elab stx:"define_arc_small_witnesses" : command => do
  let ns ← getCurrNamespace
  modifyEnv fun e =>
    [ns ++ `arcCrate, ns ++ `arcRustcBundle, ns ++ `arcBundle, ns ++ `arcMonoProg].foldl
      Lean.addNoncomputable e
  let env ← getEnv
  let some (.defnInfo bInfo) := env.find? (ns ++ `arcRustcBundle)
    | throwError "define_arc_small_witnesses: missing arcRustcBundle"
  let bArgs := bInfo.value.getAppArgs
  let oListExpr := bArgs[7]!.getArg! 0
  let oTy := mkConst ``MiniRust.Poly.OracleEntry
  let allowedIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
  let oElems := (collectListExprElems oListExpr).filter fun e =>
    let eArgs := e.getAppArgs
    match eArgs[0]? >>= extractNatLit?, eArgs[1]?, eArgs[14]? with
    | some d, some tKeysExpr, some poExpr =>
      allowedIds.contains d && poExpr.isConstOf ``false &&
      (collectListExprElems tKeysExpr).all (isSimpleNominalKeyExpr allowedIds 4)
    | _, _, _ => false
  let maxOracleTrLen : Nat := oElems.foldl (fun mx e =>
    match e.getAppArgs[5]? with
    | some trsExpr =>
      (collectListExprElems trsExpr).foldl
        (fun m x => max m ((extractNatLit? x).getD 0 + 16)) mx
    | none => mx) 1200
  let progOracleName := ns ++ `arcProgOracle
  let progOracleExpr := mkApp (mkConst ``MiniRust.Poly.LayoutOracle.mk)
    (mkBalancedListExpr oTy oElems 0 oElems.size)
  addSmallWitnessDecl stx progOracleName (mkConst ``MiniRust.Poly.LayoutOracle) progOracleExpr

  let (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, noop17) ← liftTermElabM do
    let poly4 ← sliceArrayExpr bArgs[4]! 1600
    let mono5 ← sliceArrayExpr bArgs[5]! 0
    let tr6 ← sliceArrayExpr bArgs[6]! maxOracleTrLen
    let adt8 ← sliceArrayExpr bArgs[8]! 32
    let trt9 ← sliceArrayExpr bArgs[9]! 100
    let impl10 ← sliceArrayExpr bArgs[10]! 600
    let gl11 ← sliceArrayExpr bArgs[11]! 0
    let vt12 ← sliceArrayExpr bArgs[12]! 0
    let fn13 ← sliceArrayExpr bArgs[13]! 64
    let sk14 ← sliceArrayExpr bArgs[14]! 0
    let (noop17, _) ← filterNatArrayExprLt bArgs[17]! 32
    return (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, noop17)
  let nilRustcOracle := mkApp (mkConst ``List.nil [Level.zero]) oTy
  let mut newBArgs := bArgs
  newBArgs := newBArgs.set! 4 poly4 |>.set! 5 mono5 |>.set! 6 tr6
    |>.set! 7 (mkConst progOracleName) |>.set! 8 adt8 |>.set! 9 trt9 |>.set! 10 impl10
    |>.set! 11 gl11 |>.set! 12 vt12 |>.set! 13 fn13 |>.set! 14 sk14
    |>.set! 16 (mkConst ``false) |>.set! 17 noop17 |>.set! 18 nilRustcOracle
  let progBundleExpr := mkAppN bInfo.value.getAppFn newBArgs
  addSmallWitnessDecl stx (ns ++ `arcProgBundle) (mkConst ``MiniRust.Poly.PolyBundle) progBundleExpr
  addSmallWitnessDecl stx (ns ++ `arcProgAdtsList)
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``MiniRust.Poly.PolyAdtDecl))
    (adt8.getArg! 1)

end SmallWitnessElab

define_arc_small_witnesses

private theorem arc_boolRec_eq_true.{u} {R : Sort u} {c : Bool} (hc : c = true) (fB tB : R) :
    @Bool.rec (fun _ => R) fB tB c = tB := by rw [hc]

private theorem arc_boolRec_eq_false.{u} {R : Sort u} {c : Bool} (hc : c = false) (fB tB : R) :
    @Bool.rec (fun _ => R) fB tB c = fB := by rw [hc]

private theorem arc_decRec4_pos.{u} {R : Sort u} {p : Prop} (hp : p)
    (mkB : (b : Bool) → b.Reflects p → R) (d : Decidable p) :
    @Decidable.rec p (fun _ => R) mkB d = mkB true hp := by
  cases d with
  | isFalse h => exact False.elim (h hp)
  | isTrue _ => rfl

private theorem arc_decRec4_neg.{u} {R : Sort u} {p : Prop} (hnp : ¬p)
    (mkB : (b : Bool) → b.Reflects p → R) (d : Decidable p) :
    @Decidable.rec p (fun _ => R) mkB d = mkB false hnp := by
  cases d with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnp h)

private theorem arc_decDecide_pos {p : Prop} (hp : p) (d : Decidable p) :
    @Decidable.decide p d = true := by
  cases d with
  | isFalse h => exact False.elim (h hp)
  | isTrue _ => rfl

private theorem arc_decDecide_neg {p : Prop} (hnp : ¬p) (d : Decidable p) :
    @Decidable.decide p d = false := by
  cases d with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnp h)

private theorem arc_not_eq_true_of_eq_false {c : Bool} (hc : c = false) : ¬(c = true) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem arc_not_eq_false_of_eq_true {c : Bool} (hc : c = true) : ¬(c = false) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem arc_congrFunDep.{u, v} {α : Sort u} {β : α → Sort v}
    {f g : (x : α) → β x} (h : f = g) (a : α) : f a = g a :=
  h ▸ rfl

private theorem arc_exceptRec_error.{u₁, u₂, u₃} {ε : Type u₂} {α : Type u₃} {R : Sort u₁}
    {t : Except ε α} {a : ε} (ht : t = .error a) (fErr : ε → R) (fOk : α → R) :
    @Except.rec ε α (fun _ => R) fErr fOk t = fErr a := by rw [ht]

private theorem arc_exceptRec_ok.{u₁, u₂, u₃} {ε : Type u₂} {α : Type u₃} {R : Sort u₁}
    {t : Except ε α} {a : α} (ht : t = .ok a) (fErr : ε → R) (fOk : α → R) :
    @Except.rec ε α (fun _ => R) fErr fOk t = fOk a := by rw [ht]

private theorem arc_optionRec_none.{u₁, u₂} {α : Type u₂} {R : Sort u₁}
    {t : Option α} (ht : t = none) (fNone : R) (fSome : α → R) :
    @Option.rec α (fun _ => R) fNone fSome t = fNone := by rw [ht]

private theorem arc_optionRec_some.{u₁, u₂} {α : Type u₂} {R : Sort u₁}
    {t : Option α} {a : α} (ht : t = some a) (fNone : R) (fSome : α → R) :
    @Option.rec α (fun _ => R) fNone fSome t = fSome a := by rw [ht]

private theorem arc_prodRec_mk.{u₁, u₂, u₃} {α : Type u₂} {β : Type u₃} {R : Sort u₁}
    {t : α × β} {a : α} {b : β} (ht : t = (a, b)) (fMk : α → β → R) :
    @Prod.rec α β (fun _ => R) fMk t = fMk a b := by rw [ht]

private theorem arc_listRec_nil.{u₁, u₂} {α : Type u₂} {R : Sort u₁}
    {t : List α} (ht : t = []) (fNil : R) (fCons : α → List α → R → R) :
    @List.rec α (fun _ => R) fNil fCons t = fNil := by rw [ht]

private theorem arc_listRec_cons.{u₁, u₂} {α : Type u₂} {R : Sort u₁}
    {t : List α} {hd : α} {tl : List α} (ht : t = hd :: tl)
    (fNil : R) (fCons : α → List α → R → R) :
    @List.rec α (fun _ => R) fNil fCons t = fCons hd tl (@List.rec α (fun _ => R) fNil fCons tl) := by
  rw [ht]

private theorem arc_accRec_step.{u₁, u₂} {α : Sort u₂} {r : α → α → Prop}
    {motive : (a : α) → Acc r a → Sort u₁}
    (fIntro : (x : α) → (h : ∀ y, r y x → Acc r y) → ((y : α) → (hy : r y x) → motive y (h y hy)) → motive x (Acc.intro x h))
    (a : α) (t : Acc r a) :
    @Acc.rec α r motive fIntro a t =
      fIntro a (fun _ hy => Acc.inv t hy) (fun y hy => @Acc.rec α r motive fIntro y (Acc.inv t hy)) := by
  cases t
  rfl

section KernelCbvTactic

open Lean Meta Elab Tactic

structure ArcWfBoolTmpl where
  fnName : Lean.Name
  isUnary : Bool
  fixFn : Expr
  arity : Nat
  arg5Pat : Expr
  arg6Pat? : Option Expr
  xId : FVarId
  yId : FVarId

def arcBuildWfBoolTmpls : MetaM (Array ArcWfBoolTmpl) := do
  let env ← getEnv
  let cands : Array Lean.Name := #[
    ``MiniRust.Ty.beq, ``MiniRust.Variant.beq, ``MiniRust.Ty.beqFields,
    ``MiniRust.Ty.beqOpt, ``MiniRust.Ty.beqVariantEntries,
    ``MiniRust.Discriminator.beq, ``MiniRust.Discriminator.beqChildren,
    ``MiniRust.Poly.NominalTyKey.beq, ``MiniRust.Poly.NominalTyKey.beqOpt,
    ``MiniRust.Poly.NominalTyKey.beqList, ``MiniRust.Poly.NominalTyKey.beqAssocList,
    ``MiniRust.Poly.NominalTyKey.beqAssocTraitArgs,
    ``MiniRust.Poly.TraitArgKey.beq, ``MiniRust.Poly.TraitArgKey.beqOpt,
    ``MiniRust.Poly.TraitArgKey.beqOptList,
    ``MiniRust.Poly.ResolvedTraitRef.beq, ``MiniRust.Poly.ResolvedTraitRef.beqList,
    ``MiniRust.Poly.ResolvedTraitRef.beqExact, ``MiniRust.Poly.ResolvedTraitRef.beqListExact,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompat,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompatList,
    ``MiniRust.ValueExpr.beq, ``MiniRust.PlaceExpr.beq, ``MiniRust.ValueExpr.beqList
  ]
  let mut out : Array ArcWfBoolTmpl := #[]
  for fnName in cands do
    if let some ci := env.find? fnName then
      if ci.levelParams.isEmpty then
        let tmpl? ← forallBoundedTelescope ci.type (some 2) fun xs retTy => do
          if (Bool.or (xs.size == 1) (xs.size == 2)) && retTy.isConstOf ``Bool then
            let isUnary := xs.size == 1
            let lctx ← getLCtx
            match Lean.Kernel.whnf env lctx (mkAppN (mkConst fnName) xs) with
            | .ok w =>
              if w.getAppFn.isConstOf ``WellFounded.fix && w.getAppArgs.size ≥ 6 then
                let args := w.getAppArgs
                return some {
                  fnName
                  isUnary
                  fixFn := args[4]!
                  arity := args.size
                  arg5Pat := args[5]!
                  arg6Pat? := if args.size > 6 then some args[6]! else none
                  xId := xs[0]!.fvarId!
                  yId := if isUnary then xs[0]!.fvarId! else xs[1]!.fvarId!
                }
              else return none
            | .error _ => return none
          else return none
        if let some t := tmpl? then
          out := out.push t
  return out

private partial def arcMatchWfPat (env : Environment) (pat actual : Expr)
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
        cur ← arcMatchWfPat env pArgs[i]! aArgs[i]! xId yId cur
    return cur
  else
    failure

private def arcKernelNormCtorTree (env : Environment) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "arc_kernel_cbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← arcKernelNormCtorTree env fuel args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def arcApplyExtraArgs (env : Environment) (retTy lhs0 rhs0 h0 : Expr)
    (extraArgs : Array Expr) : MetaM (Expr × Expr) := do
  let mut curTy := retTy
  let mut curL := lhs0
  let mut curR := rhs0
  let mut curH := h0
  for a in extraArgs do
    let tyW ← match Lean.Kernel.whnf env {} curTy with
      | .ok w => pure w
      | .error err => throwError "arc_kernel_cbv: Kernel.whnf on type failed: {err.toMessageData (← getOptions)}"
    let .forallE nm dom body bi := tyW
      | throwError "arc_kernel_cbv: expected forall type for extra arg, got {tyW}"
    let u ← getLevel dom
    let v ← withLocalDecl nm bi dom fun x => getLevel (body.instantiate1 x)
    let β := Lean.mkLambda nm bi dom body
    curH := mkApp6 (mkConst ``arc_congrFunDep [u, v]) dom β curL curR curH a
    curL := mkApp curL a
    curR := mkApp curR a
    curTy := body.instantiate1 a
  return (curR, curH)

private def arcTryProveEqByCbv (eqTy : Expr) : TacticM (Option Expr) :=
  observing? do
    let m ← mkFreshExprMVar (some eqTy)
    let rem ← Elab.Tactic.run m.mvarId! (Elab.Tactic.evalTactic (← `(tactic| (cbv; try rfl))))
    if !rem.isEmpty then
      throwError "cbv left open goals"
    instantiateMVars m

private partial def arcAbstractClosedTarget (target : Expr) (depth : Nat) (cur : Expr) : Expr :=
  if cur == target then
    mkBVar depth
  else
    match cur with
    | .app f a => mkApp (arcAbstractClosedTarget target depth f) (arcAbstractClosedTarget target depth a)
    | .lam n d b bi =>
      Lean.mkLambda n bi (arcAbstractClosedTarget target depth d) (arcAbstractClosedTarget target (depth + 1) b)
    | .forallE n d b bi =>
      Lean.mkForall n bi (arcAbstractClosedTarget target depth d) (arcAbstractClosedTarget target (depth + 1) b)
    | .letE n t v b nd =>
      Lean.mkLet n (arcAbstractClosedTarget target depth t) (arcAbstractClosedTarget target depth v)
        (arcAbstractClosedTarget target (depth + 1) b) nd
    | .mdata m sub => mkMData m (arcAbstractClosedTarget target depth sub)
    | .proj tn i sub => mkProj tn i (arcAbstractClosedTarget target depth sub)
    | _ => cur

partial def arcEvalClosedVal (tmpls : Array ArcWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (fuel : Nat)
    (ty : Expr) (uTy : Level) (e : Expr) : TacticM (Expr × Expr) := do
  if fuel == 0 then
    throwError "arc_kernel_cbv: fuel exhausted on:\n{e}"
  let fuel' := fuel - 1
  let env ← getEnv
  let w ← match Lean.Kernel.whnf env {} e with
    | .ok w => pure w
    | .error err => throwError "arc_kernel_cbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
  if w.isLit then
    return (w, mkApp2 (mkConst ``Eq.refl [uTy]) ty w)
  let evalBoolSub (sub : Expr) : TacticM (Bool × Expr) := do
    let (vB, pfB) ← arcEvalClosedVal tmpls cache fuel' (mkConst ``Bool) Level.one sub
    if vB.isConstOf ``Bool.true then return (true, pfB)
    else if vB.isConstOf ``Bool.false then return (false, pfB)
    else throwError "arc_kernel_cbv: Bool subterm did not evaluate to true/false:\n{vB}"
  let evalDecProp (p : Expr) : TacticM (Bool × Expr) := do
    let pW ← match Lean.Kernel.whnf env {} p with
      | .ok pw => pure pw
      | .error err => throwError "arc_kernel_cbv: Kernel.whnf on prop failed: {err.toMessageData (← getOptions)}"
    if pW.isAppOfArity ``Eq 3 && pW.getAppArgs[0]!.isConstOf ``Bool then
      let eqArgs := pW.getAppArgs
      let lhsC := eqArgs[1]!
      let rhsC := eqArgs[2]!
      let rhsW ← match Lean.Kernel.whnf env {} rhsC with | .ok rw => pure rw | .error _ => pure rhsC
      if rhsW.isConstOf ``Bool.true then
        let (bC, pfC) ← evalBoolSub lhsC
        if bC then return (true, pfC)
        else return (false, mkApp2 (mkConst ``arc_not_eq_true_of_eq_false) lhsC pfC)
      else if rhsW.isConstOf ``Bool.false then
        let (bC, pfC) ← evalBoolSub lhsC
        if !bC then return (true, pfC)
        else return (false, mkApp2 (mkConst ``arc_not_eq_false_of_eq_true) lhsC pfC)
      else
        throwError "arc_kernel_cbv: unsupported Bool equality prop: {pW}"
    else
      throwError "arc_kernel_cbv: unsupported Decidable prop: {pW}"
  if let .proj typeName idx s := w then
    if typeName == ``Decidable && idx == 0 then
      let dTy ← inferType s
      let dTyW ← match Lean.Kernel.whnf env {} dTy with | .ok tw => pure tw | .error _ => pure dTy
      if !dTyW.isAppOfArity ``Decidable 1 then
        throwError "arc_kernel_cbv: expected Decidable type on proj, got {dTyW}"
      let p := dTyW.appArg!
      let (isPos, pfProp) ← evalDecProp p
      let pf := mkApp3 (mkConst (if isPos then ``arc_decDecide_pos else ``arc_decDecide_neg)) p pfProp s
      return (toExpr isPos, pf)
    else
      let sTy ← inferType s
      let uSTy ← getLevel sTy
      let (vS, pfS) ← arcEvalClosedVal tmpls cache fuel' sTy uSTy s
      let nextExpr := Expr.proj typeName idx vS
      let pfStep := mkAppN (mkConst ``congrArg [uSTy, uTy])
        #[sTy, ty, s, vS, Lean.mkLambda `x .default sTy (.proj typeName idx (.bvar 0)), pfS]
      let (vRest, pfRest) ← arcEvalClosedVal tmpls cache fuel' ty uTy nextExpr
      let pfTotal := mkApp6 (mkConst ``Eq.trans [uTy]) ty e nextExpr vRest pfStep pfRest
      return (vRest, pfTotal)
  let fn := w.getAppFn
  let args := w.getAppArgs
  if fn.isConst then
    if (env.find? fn.constName!).any (·.isCtor) then
      return (w, mkApp2 (mkConst ``Eq.refl [uTy]) ty w)
  if fn.isConstOf ``Decidable.decide && args.size == 2 then
    let p := args[0]!
    let d := args[1]!
    let (isPos, pfProp) ← evalDecProp p
    let pf := mkApp3 (mkConst (if isPos then ``arc_decDecide_pos else ``arc_decDecide_neg)) p pfProp d
    return (toExpr isPos, pf)
  let nonDepMotiveBody? (motive : Expr) : TacticM (Option Expr) := do
    if !motive.isLambda then
      return none
    let b0 := motive.bindingBody!.headBeta
    if !b0.hasLooseBVar 0 then
      return some b0
    withLocalDecl motive.bindingName! motive.bindingInfo! motive.bindingDomain! fun x => do
      match Lean.Kernel.whnf env (← getLCtx) (b0.instantiate1 x) with
      | .ok bw => if bw.containsFVar x.fvarId! then return none else return some bw
      | .error _ => return none
  let stepAfterRec (R headL headR headH : Expr) (extra : Array Expr) : TacticM (Expr × Expr) := do
    let (nextExpr, pfStep) ← arcApplyExtraArgs env R headL headR headH extra
    let (vRest, pfRest) ← arcEvalClosedVal tmpls cache fuel' ty uTy nextExpr
    let pfTotal := mkApp6 (mkConst ``Eq.trans [uTy]) ty e nextExpr vRest pfStep pfRest
    return (vRest, pfTotal)
  let stepDepScrut (scrutTy : Expr) (uScrut : Level) (scrut vScrut pfScrut : Expr) : TacticM (Expr × Expr) := do
    let absBody := arcAbstractClosedTarget scrut 0 w
    let lam := Lean.mkLambda `x .default scrutTy absBody
    let nextExpr := absBody.instantiate1 vScrut
    let pfStep := mkAppN (mkConst ``congrArg [uScrut, uTy]) #[scrutTy, ty, scrut, vScrut, lam, pfScrut]
    let (vRest, pfRest) ← arcEvalClosedVal tmpls cache fuel' ty uTy nextExpr
    let pfTotal := mkApp6 (mkConst ``Eq.trans [uTy]) ty e nextExpr vRest pfStep pfRest
    return (vRest, pfTotal)
  if fn.isConstOf ``Bool.rec && args.size ≥ 4 then
    let u := fn.constLevels![0]!
    let motive := args[0]!
    let fB := args[1]!
    let tB := args[2]!
    let scrut := args[3]!
    let extra := args.extract 4 args.size
    let (bScrut, pfScrut) ← evalBoolSub scrut
    if let some R ← nonDepMotiveBody? motive then
      let headL := mkApp4 fn motive fB tB scrut
      let headR := if bScrut then tB else fB
      let headH :=
        if bScrut then mkApp5 (mkConst ``arc_boolRec_eq_true [u]) R scrut pfScrut fB tB
        else mkApp5 (mkConst ``arc_boolRec_eq_false [u]) R scrut pfScrut fB tB
      return ← stepAfterRec R headL headR headH extra
    else
      return ← stepDepScrut (mkConst ``Bool) Level.one scrut (toExpr bScrut) pfScrut
  if fn.isConstOf ``Decidable.rec && args.size ≥ 4 then
    let u := fn.constLevels![0]!
    let p := args[0]!
    let motive := args[1]!
    let mkB := args[2]!
    let decInst := args[3]!
    let extra := args.extract 4 args.size
    let some R ← nonDepMotiveBody? motive
      | throwError "arc_kernel_cbv: dependent Decidable.rec motive unsupported: {motive}"
    let (isPos, pfProp) ← evalDecProp p
    let headL := mkApp4 fn p motive mkB decInst
    let headR := mkApp2 mkB (toExpr isPos) pfProp
    let headH :=
      if isPos then mkApp5 (mkConst ``arc_decRec4_pos [u]) R p pfProp mkB decInst
      else mkApp5 (mkConst ``arc_decRec4_neg [u]) R p pfProp mkB decInst
    return ← stepAfterRec R headL headR headH extra
  if fn.isConstOf ``Except.rec && args.size ≥ 6 then
    let lvls := fn.constLevels!
    let u₁ := lvls[0]!; let u₂ := lvls[1]!; let u₃ := lvls[2]!
    let ε := args[0]!; let α := args[1]!; let motive := args[2]!
    let fErr := args[3]!; let fOk := args[4]!; let scrut := args[5]!
    let extra := args.extract 6 args.size
    let scrutTy := mkApp2 (mkConst ``Except [u₂, u₃]) ε α
    let uScrut := Level.succ (Level.max u₂ u₃)
    let (vScrut, pfScrut) ← arcEvalClosedVal tmpls cache fuel' scrutTy uScrut scrut
    if let some R ← nonDepMotiveBody? motive then
      let headL := mkApp6 fn ε α motive fErr fOk scrut
      if vScrut.isAppOfArity ``Except.error 3 then
        let a := vScrut.getAppArgs[2]!
        let headH := mkAppN (mkConst ``arc_exceptRec_error [u₁, u₂, u₃]) #[ε, α, R, scrut, a, pfScrut, fErr, fOk]
        return ← stepAfterRec R headL (mkApp fErr a) headH extra
      else if vScrut.isAppOfArity ``Except.ok 3 then
        let a := vScrut.getAppArgs[2]!
        let headH := mkAppN (mkConst ``arc_exceptRec_ok [u₁, u₂, u₃]) #[ε, α, R, scrut, a, pfScrut, fErr, fOk]
        return ← stepAfterRec R headL (mkApp fOk a) headH extra
      else
        throwError "arc_kernel_cbv: unexpected Except scrutinee value: {vScrut}"
    else
      return ← stepDepScrut scrutTy uScrut scrut vScrut pfScrut
  if fn.isConstOf ``Option.rec && args.size ≥ 5 then
    let lvls := fn.constLevels!
    let u₁ := lvls[0]!; let u₂ := lvls[1]!
    let α := args[0]!; let motive := args[1]!
    let fNone := args[2]!; let fSome := args[3]!; let scrut := args[4]!
    let extra := args.extract 5 args.size
    let scrutTy := mkApp (mkConst ``Option [u₂]) α
    let uScrut := Level.succ u₂
    let (vScrut, pfScrut) ← arcEvalClosedVal tmpls cache fuel' scrutTy uScrut scrut
    if let some R ← nonDepMotiveBody? motive then
      let headL := mkApp5 fn α motive fNone fSome scrut
      if vScrut.isAppOfArity ``Option.none 1 then
        let headH := mkAppN (mkConst ``arc_optionRec_none [u₁, u₂]) #[α, R, scrut, pfScrut, fNone, fSome]
        return ← stepAfterRec R headL fNone headH extra
      else if vScrut.isAppOfArity ``Option.some 2 then
        let a := vScrut.getAppArgs[1]!
        let headH := mkAppN (mkConst ``arc_optionRec_some [u₁, u₂]) #[α, R, scrut, a, pfScrut, fNone, fSome]
        return ← stepAfterRec R headL (mkApp fSome a) headH extra
      else
        throwError "arc_kernel_cbv: unexpected Option scrutinee value: {vScrut}"
    else
      return ← stepDepScrut scrutTy uScrut scrut vScrut pfScrut
  if fn.isConstOf ``Prod.rec && args.size ≥ 5 then
    let lvls := fn.constLevels!
    let u₁ := lvls[0]!; let u₂ := lvls[1]!; let u₃ := lvls[2]!
    let α := args[0]!; let β := args[1]!; let motive := args[2]!
    let fMk := args[3]!; let scrut := args[4]!
    let extra := args.extract 5 args.size
    let scrutTy := mkApp2 (mkConst ``Prod [u₂, u₃]) α β
    let uScrut := Level.succ (Level.max u₂ u₃)
    let (vScrut, pfScrut) ← arcEvalClosedVal tmpls cache fuel' scrutTy uScrut scrut
    if let some R ← nonDepMotiveBody? motive then
      let headL := mkApp5 fn α β motive fMk scrut
      if vScrut.isAppOfArity ``Prod.mk 4 then
        let a := vScrut.getAppArgs[2]!; let b := vScrut.getAppArgs[3]!
        let headH := mkAppN (mkConst ``arc_prodRec_mk [u₁, u₂, u₃]) #[α, β, R, scrut, a, b, pfScrut, fMk]
        return ← stepAfterRec R headL (mkApp2 fMk a b) headH extra
      else
        throwError "arc_kernel_cbv: unexpected Prod scrutinee value: {vScrut}"
    else
      return ← stepDepScrut scrutTy uScrut scrut vScrut pfScrut
  if fn.isConstOf ``List.rec && args.size ≥ 5 then
    let lvls := fn.constLevels!
    let u₁ := lvls[0]!; let u₂ := lvls[1]!
    let α := args[0]!; let motive := args[1]!
    let fNil := args[2]!; let fCons := args[3]!; let scrut := args[4]!
    let extra := args.extract 5 args.size
    let scrutTy := mkApp (mkConst ``List [u₂]) α
    let uScrut := Level.succ u₂
    let (vScrut, pfScrut) ← arcEvalClosedVal tmpls cache fuel' scrutTy uScrut scrut
    if let some R ← nonDepMotiveBody? motive then
      let headL := mkApp5 fn α motive fNil fCons scrut
      if vScrut.isAppOfArity ``List.nil 1 then
        let headH := mkAppN (mkConst ``arc_listRec_nil [u₁, u₂]) #[α, R, scrut, pfScrut, fNil, fCons]
        return ← stepAfterRec R headL fNil headH extra
      else if vScrut.isAppOfArity ``List.cons 3 then
        let hd := vScrut.getAppArgs[1]!; let tl := vScrut.getAppArgs[2]!
        let headR := mkApp3 fCons hd tl (mkApp5 fn α motive fNil fCons tl)
        let headH := mkAppN (mkConst ``arc_listRec_cons [u₁, u₂]) #[α, R, scrut, hd, tl, pfScrut, fNil, fCons]
        return ← stepAfterRec R headL headR headH extra
      else
        throwError "arc_kernel_cbv: unexpected List scrutinee value: {vScrut}"
    else
      return ← stepDepScrut scrutTy uScrut scrut vScrut pfScrut
  if ty.isConstOf ``Bool && fn.isConstOf ``WellFounded.fix && args.size ≥ 6 then
    for t in tmpls do
      if args.size == t.arity && args[4]! == t.fixFn then
        let m1 := arcMatchWfPat env t.arg5Pat args[5]! t.xId t.yId (none, none)
        let m2 := match m1, t.arg6Pat? with
          | some cur, some p6 => arcMatchWfPat env p6 args[6]! t.xId t.yId cur
          | cur, none => cur
          | none, _ => none
        let origCall? : Option Expr ←
          if t.isUnary then
            match m2 with
            | some (some rawX, _) =>
              let xNorm ← arcKernelNormCtorTree env 64 rawX
              pure (some (mkApp (mkConst t.fnName) xNorm))
            | _ => pure none
          else
            match m2 with
            | some (some rawX, some rawY) =>
              let xNorm ← arcKernelNormCtorTree env 64 rawX
              let yNorm ← arcKernelNormCtorTree env 64 rawY
              pure (some (mkApp2 (mkConst t.fnName) xNorm yNorm))
            | _ => pure none
        if let some origCall := origCall? then
          if let some res := (← cache.get)[origCall]? then
            return (toExpr res.1, res.2)
          let eqTrue := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) origCall (mkConst ``Bool.true)
          if let some pfT ← arcTryProveEqByCbv eqTrue then
            cache.modify (·.insert origCall (true, pfT))
            return (mkConst ``Bool.true, pfT)
          let eqFalse := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) origCall (mkConst ``Bool.false)
          if let some pfF ← arcTryProveEqByCbv eqFalse then
            cache.modify (·.insert origCall (false, pfF))
            return (mkConst ``Bool.false, pfF)
          throwError "arc_kernel_cbv: cbv could not decide {origCall}"
  if fn.isConstOf ``WellFounded.fix && args.size ≥ 6 then
    let lvls := fn.constLevels!
    let u₁ := lvls[0]!; let u₂ := lvls[1]!
    let α := args[0]!; let C := args[1]!; let r := args[2]!
    let hwf := args[3]!; let F := args[4]!; let x := args[5]!
    let extra := args.extract 6 args.size
    let retTy := mkApp C x
    let headL := mkApp6 fn α C r hwf F x
    let ihSub := Lean.mkLambda `y .default α
      (Lean.mkLambda `hy .default (mkApp2 r (.bvar 0) x)
        (mkApp6 fn α C r hwf F (.bvar 1)))
    let headR := mkApp2 F x ihSub
    let headH := mkApp6 (mkConst ``WellFounded.fix_eq [u₁, u₂]) α C r hwf F x
    return ← stepAfterRec retTy headL headR headH extra
  if fn.isConstOf ``Acc.rec && args.size ≥ 6 then
    let lvls := fn.constLevels!
    let u₁ := lvls[0]!; let u₂ := lvls[1]!
    let α := args[0]!; let r := args[1]!; let motive := args[2]!
    let fIntro := args[3]!; let a := args[4]!; let t := args[5]!
    let extra := args.extract 6 args.size
    let retTy := mkApp2 motive a t
    let headL := mkApp6 fn α r motive fIntro a t
    let accInvSub := mkApp6 (mkConst ``Acc.inv [u₂]) α r a (.bvar 1) t (.bvar 0)
    let hSub := Lean.mkLambda `y .default α
      (Lean.mkLambda `hy .default (mkApp2 r (.bvar 0) a) accInvSub)
    let ihSub := Lean.mkLambda `y .default α
      (Lean.mkLambda `hy .default (mkApp2 r (.bvar 0) a)
        (mkApp6 fn α r motive fIntro (.bvar 1) accInvSub))
    let headR := mkApp3 fIntro a hSub ihSub
    let headH := mkApp6 (mkConst ``arc_accRec_step [u₁, u₂]) α r motive fIntro a t
    return ← stepAfterRec retTy headL headR headH extra
  throwError "arc_kernel_cbv: stuck on unrecognized WHNF head `{fn}` (arity {args.size}, ty `{ty}`):\n{w}"

def arcEvalClosedBool (tmpls : Array ArcWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (fuel : Nat) (e : Expr) : TacticM (Bool × Expr) := do
  let (v, pf) ← arcEvalClosedVal tmpls cache fuel (mkConst ``Bool) Level.one e
  if v.isConstOf ``Bool.true then return (true, pf)
  else if v.isConstOf ``Bool.false then return (false, pf)
  else throwError "arc_kernel_cbv: expected Bool literal, got {v}"

/-- Hybrid C++ `Kernel.whnf` + localized `cbv` Bool equality solver for `arcBundle` / `arcProgBundle`. -/
elab "arc_kernel_cbv" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if !(goal.isAppOfArity ``Eq 3 && goal.getAppArgs[0]!.isConstOf ``Bool) then
    throwError "arc_kernel_cbv: expected goal `lhs = true` or `lhs = false` on Bool, got:\n{goal}"
  let gArgs := goal.getAppArgs
  let lhs ← Meta.zetaReduce gArgs[1]!
  let rhs ← Meta.zetaReduce gArgs[2]!
  let expBool ←
    if rhs.isConstOf ``Bool.true then pure true
    else if rhs.isConstOf ``Bool.false then pure false
    else throwError "arc_kernel_cbv: RHS must be `true` or `false`, got {rhs}"
  let tmpls ← arcBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  let (actualBool, pf) ← arcEvalClosedBool tmpls cache 16384 lhs
  if actualBool != expBool then
    throwError "arc_kernel_cbv: expression evaluated to `{actualBool}`, expected `{expBool}`"
  closeMainGoal `arc_kernel_cbv pf

/-- Close `lhs = rhs` directly via C++ `Kernel.isDefEq` (bypassing `Meta.isDefEq`'s 512 recursion depth limit). -/
elab "arc_kernel_rfl" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if !goal.isAppOfArity ``Eq 3 then
    throwError "arc_kernel_rfl: expected equality goal, got {goal}"
  let args := goal.getAppArgs
  let u := goal.getAppFn.constLevels![0]!
  closeMainGoal `arc_kernel_rfl (mkApp2 (mkConst ``Eq.refl [u]) args[0]! args[1]!)

-- Pre-realize equational lemmas synchronously before any `theorem` runs `arc_kernel_cbv`.
set_option Elab.async false in
private theorem _arc_warm_cbv_eqns :
    MiniRust.Ty.beq .Bool .Bool = true ∧
    MiniRust.Poly.NominalTyKey.beq .bool .bool = true ∧
    MiniRust.Poly.TraitArgKey.beqOptList [] [] = true ∧
    MiniRust.Poly.ResolvedTraitRef.beq .NoopDestruct .NoopDestruct = true ∧
    MiniRust.Poly.ResolvedTraitRef.destructCompat .NoopDestruct .NoopDestruct = true := by
  cbv

end KernelCbvTactic

noncomputable section OracleAndProgCtx

set_option Elab.async false in
theorem arcProgBundle_oracleValid :
    OracleValid X86_64 arcMonoProg arcProgBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 arcMonoProg arcProgBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    rw [Bool.and_eq_true]
    exact ⟨by arc_kernel_cbv, by arc_kernel_cbv⟩)

theorem arcProgBundle_polyTysWf :
    BundlePolyTysWf X86_64 arcMonoProg arcProgBundle :=
  checkBundlePolyTysWfBool_sound (by decide +kernel)

theorem arcProgBundle_noCycleStubs : OracleNoCycleStubs arcProgBundle := by
  intro e he
  have hall : arcProgBundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

def checkResolvedTyWfBool (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Bool :=
  MiniRust.Poly.checkTyWfFuel T prog r.ty 128 &&
  (r.ty.layout? T == some r.pointee.layout) &&
  MiniRust.Poly.checkPointeeInfoWfFuel T prog r.pointee 128

theorem checkResolvedTyWfBool_sound {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : checkResolvedTyWfBool T prog r = true) :
    ResolvedTyWf T prog r := by
  unfold checkResolvedTyWfBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  exact ⟨MiniRust.Poly.checkTyWfFuel_sound T prog r.ty 128 h1, h2,
    MiniRust.Poly.checkPointeeInfoWfFuel_sound T prog r.pointee 128 h3, dynAssocListAll_true _⟩

def checkResolvedTraitRefWfFuel (T : Type) [Target T] (prog : Program) :
    Nat → ResolvedTraitRef → Bool
  | 0, _ => false
  | _ + 1, .NoopDestruct
  | _ + 1, .UnknownDestruct
  | _ + 1, .UnsupportedDynAssocBound _ => true
  | _ + 1, .Builtin _ assocs _ =>
    assocs.all fun p => checkResolvedTyWfBool T prog p.2
  | fuel + 1, .Impl _ tys _ trs =>
    tys.all (checkResolvedTyWfBool T prog) &&
    trs.all (checkResolvedTraitRefWfFuel T prog fuel)
  | _ + 1, .Dyn _ tys _ _ _ _ _ _ =>
    tys.all (checkResolvedTyWfBool T prog)

theorem checkResolvedTraitRefWfFuel_sound {T : Type} [Target T] {prog : Program} :
    ∀ (fuel : Nat) (tr : ResolvedTraitRef),
      checkResolvedTraitRefWfFuel T prog fuel tr = true →
      ResolvedTraitRefWf T prog tr
  | 0, _, h => by cases h
  | _ + 1, .NoopDestruct, _ => by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | _ + 1, .UnknownDestruct, _ => by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | _ + 1, .UnsupportedDynAssocBound _, _ => by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | _ + 1, .Builtin _ assocs _, h => by
    simp only [checkResolvedTraitRefWfFuel, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact fun p hp => checkResolvedTyWfBool_sound (h p hp)
  | fuel + 1, .Impl _ tys _ trs, h => by
    simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact ⟨fun r hr => checkResolvedTyWfBool_sound (h.1 r hr),
      fun sub hsub => checkResolvedTraitRefWfFuel_sound fuel sub (h.2 sub hsub)⟩
  | _ + 1, .Dyn _ tys _ _ _ _ _ _, h => by
    simp only [checkResolvedTraitRefWfFuel, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact fun r hr => checkResolvedTyWfBool_sound (h r hr)

def checkMonoEnvWfBool (T : Type) [Target T] (prog : Program) (env : MonoEnv) : Bool :=
  env.tyArgs.all (checkResolvedTyWfBool T prog) &&
  env.traitArgs.all (checkResolvedTraitRefWfFuel T prog 8) &&
  match env.selfTraitRef? with
  | none => true
  | some tr => checkResolvedTraitRefWfFuel T prog 8 tr

theorem checkMonoEnvWfBool_sound {T : Type} [Target T] {prog : Program} {env : MonoEnv}
    (h : checkMonoEnvWfBool T prog env = true) :
    MonoEnvWf T prog env := by
  unfold checkMonoEnvWfBool at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  rw [List.all_eq_true] at h1 h2
  refine ⟨fun r hr => checkResolvedTyWfBool_sound (h1 r hr),
    fun tr htr => checkResolvedTraitRefWfFuel_sound 8 tr (h2 tr htr), ?_⟩
  intro tr hself
  rw [hself] at h3
  exact checkResolvedTraitRefWfFuel_sound 8 tr h3

def checkAllPolyAdtClausesBool (bundle : PolyBundle) : Bool :=
  bundle.polyTypes.toList.all fun p =>
    match p with
    | .Adt d _ _ trs =>
      match findAdt? bundle d with
      | .ok adt => trs.length == adt.numTraitClauses
      | .error _ => true
    | _ => true

def checkOracleDeclExactBool (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Bool :=
  checkAllPolyAdtClausesBool bundle &&
  (bundle.oracle.entries.all fun entry =>
    match findAdt? bundle entry.declId with
    | .error _ => true
    | .ok adt =>
      (entry.typeArgKeys.length == adt.numTypeVars) &&
      (entry.constArgs.length == adt.numConstVars) &&
      if entry.pointeeOnly then true
      else
        match buildEntryEnv? T bundle entry with
        | .error _ => true
        | .ok entryEnv =>
          checkMonoEnvWfBool T prog entryEnv &&
          entryEnv.tyArgs.all (fun x => !x.isCycleStub))

theorem checkOracleDeclExactBool_sound {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (h : checkOracleDeclExactBool T prog bundle = true) :
    ∀ declId, OracleDeclExactNonLegacy T prog bundle declId := by
  unfold checkOracleDeclExactBool checkAllPolyAdtClausesBool at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hclauses, hentries⟩
  rw [List.all_eq_true] at hclauses hentries
  intro declId adt hadt
  refine ⟨?_, ?_⟩
  · intro tArgs cArgs trArgs hmem
    have hp := hclauses (.Adt declId tArgs cArgs trArgs) hmem
    dsimp only at hp; rw [hadt] at hp
    exact beq_iff_eq.mp hp
  · intro entry hmem hdecl
    have he := hentries entry hmem
    rw [hdecl, hadt] at he
    dsimp only at he
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    rcases he with ⟨⟨hlenT, hlenC⟩, hpo⟩
    refine ⟨beq_iff_eq.mp hlenT, beq_iff_eq.mp hlenC, ?_⟩
    intro hpoFalse entryEnv henv
    simp only [hpoFalse, Bool.false_eq_true, ↓reduceIte] at hpo
    rw [henv] at hpo
    dsimp only at hpo
    rw [Bool.and_eq_true, List.all_eq_true] at hpo
    exact ⟨checkMonoEnvWfBool_sound hpo.1,
      fun x hx => by simpa only [Bool.not_eq_true'] using hpo.2 x hx⟩

end OracleAndProgCtx

/-! ## Section 2: Function Declarations, `MonoTables`, Concrete Types, & `MainLocals` -/

noncomputable section DeclsAndHelpers

def emptyMonoEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }

private def findArcBundleFun (fid : Nat) : Option PolyFunction :=
  (arcBundle.functions.toList.take 64).find? (·.id == fid)

/-- Prefix-trimmed view of `arcBundle` via `Array.mk (·.toList.take N)` (O(N) constructor without
    evaluating `Array.size` over 1,707 stdlib functions or `List.toArray`'s `foldl Array.push`,
    and disabling `hasPointeeOnly` for fast `MonoTables` lookup). -/
def arcSmallLookupBundle (bundle : PolyBundle) : PolyBundle :=
  { bundle with
    functions := Array.mk (bundle.functions.toList.take 64)
    hasPointeeOnly := false }

def arcTbl : MonoTables :=
  buildMonoTablesForBundleProg X86_64 (arcSmallLookupBundle arcBundle) arcMonoProg

def arcProgTbl : MonoTables :=
  buildMonoTablesForBundleProg X86_64 (arcSmallLookupBundle arcProgBundle) arcMonoProg

-- All 10 reachable user Rust `FunDecl`s (+ `minirust_print` & `add_with_overflow`)
def cellAliasTestFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[0]?).get rfl).get rfl
def arcClientFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[1]?).get rfl).get rfl
def mainFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[2]?).get rfl).get rfl
def myCellNewFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[4]?).get rfl).get rfl
def myCellGetFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[5]?).get rfl).get rfl
def myCellSetFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[6]?).get rfl).get rfl
def myArcNewFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[8]?).get rfl).get rfl
def myArcCloneFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[9]?).get rfl).get rfl
def myArcGetRefFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[10]?).get rfl).get rfl
def myArcDropFd : MiniRust.LLBC.FunDecl := ((arcCrate.funDecls.toList[11]?).get rfl).get rfl

def cellAliasTestPf : PolyFunction := (findArcBundleFun 0).get rfl
def arcClientPf : PolyFunction := (findArcBundleFun 1).get rfl
def mainPf : PolyFunction := (findArcBundleFun 2).get rfl
def myCellNewPf : PolyFunction := (findArcBundleFun 4).get rfl
def myCellGetPf : PolyFunction := (findArcBundleFun 5).get rfl
def myCellSetPf : PolyFunction := (findArcBundleFun 6).get rfl
def myArcNewPf : PolyFunction := (findArcBundleFun 8).get rfl
def myArcClonePf : PolyFunction := (findArcBundleFun 9).get rfl
def myArcGetRefPf : PolyFunction := (findArcBundleFun 10).get rfl
def myArcDropPf : PolyFunction := (findArcBundleFun 11).get rfl

/-- Extract the direct `PolyCallee.Fun` targeting `targetFunId` from a `PolyFunction`'s blocks. -/
def findCalleeInFun (pf : PolyFunction) (targetFunId : Nat) : Option PolyCallee :=
  pf.blocks.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Call (.Fun c) .. => if c.funId == targetFunId then some (.Fun c) else none
    | _ => none

def resolveMonoKeyFromCall (callerEnv : MonoEnv) (pf : PolyFunction) (targetFunId : Nat) : Option MonoKey :=
  match findCalleeInFun pf targetFunId with
  | some callee =>
    match resolveCalleeFull? X86_64 (arcSmallLookupBundle arcBundle) callerEnv callee with
    | .ok (.mono k) => some k
    | _ => none
  | none => none

/-- Extract all direct `.FnPointer` callees from `func.blocks` in sequential block-ID order `0..maxBid-1`. -/
def seqDirectCallees (maxBid : Nat) (func : Function) : List FnName :=
  (List.range maxBid).filterMap fun bid =>
    match func.blocks.get ⟨mkName bid⟩ with
    | some bb =>
      match bb.terminator with
      | .Call (.Constant (.FnPointer nm) _) .. => some nm
      | _ => none
    | none => none

def arcDummyKey : MonoKey := { funId := 0, env := emptyMonoEnv }

def mainName : FnName := ⟨mkName 0⟩
def mainMfn : Function := (arcMonoProg.functions.get mainName).get rfl

def myCellNewU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv mainPf 4).getD arcDummyKey
def myCellNewU64Name : FnName := ((seqDirectCallees 32 mainMfn)[0]?).get rfl
def myCellNewU64Mfn : Function := (arcMonoProg.functions.get myCellNewU64Name).get rfl

def cellAliasTestName : FnName := ((seqDirectCallees 32 mainMfn)[1]?).get rfl
def cellAliasTestMfn : Function := (arcMonoProg.functions.get cellAliasTestName).get rfl

def arcClientName : FnName := ((seqDirectCallees 32 mainMfn)[5]?).get rfl
def arcClientMfn : Function := (arcMonoProg.functions.get arcClientName).get rfl

def addOverflowU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv arcClientPf 12).getD arcDummyKey
def addOverflowU64Name : FnName := ((seqDirectCallees 32 mainMfn)[6]?).get rfl
def addOverflowU64Mfn : Function := (arcMonoProg.functions.get addOverflowU64Name).get rfl

def printName : FnName := (seqDirectCallees 32 mainMfn).getLast?.get rfl
def printMfn : Function := (arcMonoProg.functions.get printName).get rfl

def myCellSetU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv cellAliasTestPf 6).getD arcDummyKey
def myCellSetU64Name : FnName := ((seqDirectCallees 16 cellAliasTestMfn)[0]?).get rfl
def myCellSetU64Mfn : Function := (arcMonoProg.functions.get myCellSetU64Name).get rfl

def myCellGetU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv cellAliasTestPf 5).getD arcDummyKey
def myCellGetU64Name : FnName := ((seqDirectCallees 16 cellAliasTestMfn)[2]?).get rfl
def myCellGetU64Mfn : Function := (arcMonoProg.functions.get myCellGetU64Name).get rfl

def myArcNewU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv arcClientPf 8).getD arcDummyKey
def myArcNewU64Name : FnName := ((seqDirectCallees 32 arcClientMfn)[0]?).get rfl
def myArcNewU64Mfn : Function := (arcMonoProg.functions.get myArcNewU64Name).get rfl

def myArcCloneU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv arcClientPf 9).getD arcDummyKey
def myArcCloneU64Name : FnName := ((seqDirectCallees 32 arcClientMfn)[1]?).get rfl
def myArcCloneU64Mfn : Function := (arcMonoProg.functions.get myArcCloneU64Name).get rfl

def myArcGetRefU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv arcClientPf 10).getD arcDummyKey
def myArcGetRefU64Name : FnName := ((seqDirectCallees 32 arcClientMfn)[2]?).get rfl
def myArcGetRefU64Mfn : Function := (arcMonoProg.functions.get myArcGetRefU64Name).get rfl

def myArcDropU64Key : MonoKey := (resolveMonoKeyFromCall emptyMonoEnv arcClientPf 11).getD arcDummyKey
def myArcDropU64Name : FnName := (seqDirectCallees 32 arcClientMfn).getLast?.get rfl
def myArcDropU64Mfn : Function := (arcMonoProg.functions.get myArcDropU64Name).get rfl

def ucNewU64Key : MonoKey := (resolveMonoKeyFromCall myCellNewU64Key.env myCellNewPf 14).getD arcDummyKey
def ucNewU64Name : FnName := ((seqDirectCallees 16 myCellNewU64Mfn)[0]?).get rfl
def ucNewU64Mfn : Function := (arcMonoProg.functions.get ucNewU64Name).get rfl

def ucGetU64Key : MonoKey := (resolveMonoKeyFromCall myCellGetU64Key.env myCellGetPf 15).getD arcDummyKey
def ucGetU64Name : FnName := ((seqDirectCallees 16 myCellGetU64Mfn)[0]?).get rfl
def ucGetU64Mfn : Function := (arcMonoProg.functions.get ucGetU64Name).get rfl

-- Concrete MiniRust types (derived directly from `arcMonoProg` so layouts/pointees match by `rfl`!)
def arcU64Int : IntType := { signed := .Unsigned, size := { raw := 8 } }
def arcU64Ty : MiniRust.Ty := .Int arcU64Int
def arcUsizeInt : IntType := IntType.usizeTy X86_64
def arcUsizeTy : MiniRust.Ty := .Int arcUsizeInt
def arcUnitTy : MiniRust.Ty := MiniRust.unitTy

def arcSz0 : Specr.Size := { raw := 0 }
def arcAl1 : Specr.Align := { log2 := 0 }
def arcSz1 : Specr.Size := { raw := 1 }
def arcSz8 : Specr.Size := { raw := 8 }
def arcAl8 : Specr.Align := { log2 := 3 }
def arcSz16 : Specr.Size := { raw := 16 }

def arcU64Pointee : PointeeInfo :=
  { layout := .Sized arcSz8 arcAl8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def arcRefShrU64Ty : MiniRust.Ty := .Ptr (.Ref .Immutable arcU64Pointee)
def arcRawPtrTy : MiniRust.Ty := .Ptr (.Raw .None)

def arcTupleU64BoolTy : MiniRust.Ty :=
  .Tuple [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)]
    { «end» := arcSz16, align := arcAl8, packed_align := none } none

def arcMyCellU64Ty : MiniRust.Ty := (myCellNewU64Mfn.locals.get ⟨mkName 0⟩).getD arcUnitTy
def arcUcU64Ty : MiniRust.Ty := (myCellNewU64Mfn.locals.get ⟨mkName 2⟩).getD arcUnitTy
def arcRefShrMyCellU64Ty : MiniRust.Ty := (myCellGetU64Mfn.locals.get ⟨mkName 1⟩).getD arcUnitTy
def arcRefShrUcU64Ty : MiniRust.Ty := (myCellGetU64Mfn.locals.get ⟨mkName 3⟩).getD arcUnitTy

def arcMyArcU64Ty : MiniRust.Ty := (myArcNewU64Mfn.locals.get ⟨mkName 0⟩).getD arcUnitTy
def arcBoxInnerU64Ty : MiniRust.Ty := (myArcNewU64Mfn.locals.get ⟨mkName 2⟩).getD arcUnitTy
def arcInnerU64Ty : MiniRust.Ty := (myArcNewU64Mfn.locals.get ⟨mkName 3⟩).getD arcUnitTy
def arcAtomicUsizeTy : MiniRust.Ty := (myArcNewU64Mfn.locals.get ⟨mkName 4⟩).getD arcUnitTy
def arcRefShrMyArcU64Ty : MiniRust.Ty := (myArcCloneU64Mfn.locals.get ⟨mkName 1⟩).getD arcUnitTy
def arcRefShrAtomicUsizeTy : MiniRust.Ty := (myArcCloneU64Mfn.locals.get ⟨mkName 3⟩).getD arcUnitTy
def arcOrderingTy : MiniRust.Ty := (myArcCloneU64Mfn.locals.get ⟨mkName 4⟩).getD arcUnitTy

theorem arc_u64_layout : arcU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_bool_layout : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized arcSz1 arcAl1) := rfl
theorem arc_unit_layout : arcUnitTy.layout? X86_64 = some (.Sized arcSz0 arcAl1) := rfl
theorem arc_rawPtr_layout : arcRawPtrTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_tupleU64Bool_layout : arcTupleU64BoolTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := rfl
theorem arc_myCellU64_layout : arcMyCellU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_ucU64_layout : arcUcU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_refShrMyCellU64_layout : arcRefShrMyCellU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_refShrUcU64_layout : arcRefShrUcU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_myArcU64_layout : arcMyArcU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_boxInnerU64_layout : arcBoxInnerU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_innerU64_layout : arcInnerU64Ty.layout? X86_64 = some (.Sized arcSz16 arcAl8) := rfl
theorem arc_atomicUsize_layout : arcAtomicUsizeTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_refShrMyArcU64_layout : arcRefShrMyArcU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_refShrAtomicUsize_layout : arcRefShrAtomicUsizeTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem arc_ordering_layout : arcOrderingTy.layout? X86_64 = some (.Sized arcSz1 arcAl1) := rfl

theorem arc_u64_wf (prog : Program) : arcU64Ty.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog arcU64Ty 128 rfl
theorem arc_bool_wf (prog : Program) : MiniRust.Ty.Bool.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog MiniRust.Ty.Bool 128 rfl
theorem arc_unit_wf (prog : Program) : arcUnitTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog arcUnitTy 128 rfl
theorem arc_rawPtr_wf (prog : Program) : arcRawPtrTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog arcRawPtrTy 128 rfl
theorem arc_tupleU64Bool_wf (prog : Program) : arcTupleU64BoolTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog arcTupleU64BoolTy 128 rfl

theorem arc_myCellU64_wf : arcMyCellU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcMyCellU64Ty 128 rfl
theorem arc_ucU64_wf : arcUcU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcUcU64Ty 128 rfl
theorem arc_refShrMyCellU64_wf : arcRefShrMyCellU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcRefShrMyCellU64Ty 128 rfl
theorem arc_refShrUcU64_wf : arcRefShrUcU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcRefShrUcU64Ty 128 rfl
theorem arc_myArcU64_wf : arcMyArcU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcMyArcU64Ty 128 rfl
theorem arc_boxInnerU64_wf : arcBoxInnerU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcBoxInnerU64Ty 128 rfl
theorem arc_innerU64_wf : arcInnerU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcInnerU64Ty 128 rfl
theorem arc_atomicUsize_wf : arcAtomicUsizeTy.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcAtomicUsizeTy 128 rfl
theorem arc_refShrMyArcU64_wf : arcRefShrMyArcU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcRefShrMyArcU64Ty 128 rfl
theorem arc_refShrAtomicUsize_wf : arcRefShrAtomicUsizeTy.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcRefShrAtomicUsizeTy 128 rfl
theorem arc_refShrU64_wf : arcRefShrU64Ty.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcRefShrU64Ty 128 rfl
theorem arc_ordering_wf : arcOrderingTy.Wf X86_64 arcMonoProg :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 arcMonoProg arcOrderingTy 128 rfl

section NoSafePtrs

def checkNoSafePtrsFuel : Nat → MiniRust.Ty → Bool
  | 0, _ => false
  | n + 1, ty =>
    match ty with
    | .Int _ | .Bool | .Union _ _ _ _ => true
    | .Ptr ptr_ty => ptr_ty.safePointee.isNone
    | .PatternedPrim innerTy _ => checkNoSafePtrsFuel n innerTy
    | .Tuple sized_fields _ none => sized_fields.all fun (_, fty) => checkNoSafePtrsFuel n fty
    | .Tuple _ _ (some _) => false
    | .Array elem _ => checkNoSafePtrsFuel n elem
    | .Enum ⟨entries⟩ _ _ _ _ => entries.all fun (_, ⟨vty, _⟩) => checkNoSafePtrsFuel n vty
    | .Slice _ | .TraitObject _ => false

private theorem hasNoSafePtrsFields_of_all :
    ∀ (fs : List (Offset × MiniRust.Ty)),
      (∀ p ∈ fs, p.2.hasNoSafePtrs = true) → MiniRust.Ty.hasNoSafePtrsFields fs = true
  | [], _ => by rw [MiniRust.Ty.hasNoSafePtrsFields.eq_def]
  | (off, fty) :: rest, h => by
    rw [MiniRust.Ty.hasNoSafePtrsFields.eq_def]
    simp only [Bool.and_eq_true]
    exact ⟨h (off, fty) (.head _), hasNoSafePtrsFields_of_all rest fun p hp => h p (.tail _ hp)⟩

private theorem hasNoSafePtrsVariants_of_all :
    ∀ (vs : List (Int × Variant)),
      (∀ p ∈ vs, p.2.ty.hasNoSafePtrs = true) → MiniRust.Ty.hasNoSafePtrsVariants vs = true
  | [], _ => by rw [MiniRust.Ty.hasNoSafePtrsVariants.eq_def]
  | (disc, ⟨vty, tag⟩) :: rest, h => by
    rw [MiniRust.Ty.hasNoSafePtrsVariants.eq_def]
    simp only [Bool.and_eq_true]
    exact ⟨h (disc, ⟨vty, tag⟩) (.head _), hasNoSafePtrsVariants_of_all rest fun p hp => h p (.tail _ hp)⟩

theorem checkNoSafePtrsFuel_sound :
    ∀ {n : Nat} {ty : MiniRust.Ty}, checkNoSafePtrsFuel n ty = true → ty.hasNoSafePtrs = true
  | 0, _, h => by cases h
  | n + 1, ty, h => by
    cases ty with
    | Int _ | Bool | Union _ _ _ _ =>
      rw [MiniRust.Ty.hasNoSafePtrs.eq_def]
    | Slice _ | TraitObject _ =>
      cases h
    | Ptr ptr_ty =>
      rw [MiniRust.Ty.hasNoSafePtrs.eq_def]; exact h
    | PatternedPrim innerTy _ =>
      rw [MiniRust.Ty.hasNoSafePtrs.eq_def]; exact checkNoSafePtrsFuel_sound h
    | Array elem _ =>
      rw [MiniRust.Ty.hasNoSafePtrs.eq_def]; exact checkNoSafePtrsFuel_sound h
    | Tuple sized_fields _ unsized =>
      cases unsized with
      | some _ => cases h
      | none =>
        rw [MiniRust.Ty.hasNoSafePtrs.eq_def]
        apply hasNoSafePtrsFields_of_all
        intro ⟨off, fty⟩ hp
        exact checkNoSafePtrsFuel_sound (List.all_eq_true.mp h (off, fty) hp)
    | Enum variants _ _ _ _ =>
      rcases variants with ⟨entries⟩
      rw [MiniRust.Ty.hasNoSafePtrs.eq_def]
      apply hasNoSafePtrsVariants_of_all
      intro ⟨disc, ⟨vty, tag⟩⟩ hp
      exact checkNoSafePtrsFuel_sound (List.all_eq_true.mp h (disc, ⟨vty, tag⟩) hp)

theorem arc_u64_noSafePtrs : arcU64Ty.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_bool_noSafePtrs : MiniRust.Ty.Bool.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_unit_noSafePtrs : arcUnitTy.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_rawPtr_noSafePtrs : arcRawPtrTy.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_tupleU64Bool_noSafePtrs : arcTupleU64BoolTy.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_myCellU64_noSafePtrs : arcMyCellU64Ty.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_ucU64_noSafePtrs : arcUcU64Ty.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_myArcU64_noSafePtrs : arcMyArcU64Ty.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_innerU64_noSafePtrs : arcInnerU64Ty.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_atomicUsize_noSafePtrs : arcAtomicUsizeTy.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)
theorem arc_ordering_noSafePtrs : arcOrderingTy.hasNoSafePtrs = true := checkNoSafePtrsFuel_sound (n := 8) (by arc_kernel_rfl)

end NoSafePtrs

theorem arc_u64_bringInBounds_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    arcU64Int.bringInBounds (Int.ofNat n) = Int.ofNat n := by
  simp only [IntType.bringInBounds, SpecInt.bringInBounds, arcU64Int]
  have h0 : ({ raw := 8 } : Size).isZero = false := by decide
  change (if ({ raw := 8 } : Size).isZero = true then 0 else Int.emod (Int.ofNat n) (Int.ofNat (2 ^ (({ raw := 8 } : Size).raw * 8)))) = Int.ofNat n
  rw [h0]; dsimp only
  exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn)

theorem arc_u64_canRepresent_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    arcU64Int.canRepresent (Int.ofNat n) = true := by
  simp only [IntType.canRepresent, SpecInt.inBounds, arcU64Int]
  have h0 : ({ raw := 8 } : Size).isZero = false := by decide
  change (!({ raw := 8 } : Size).isZero && (Int.ofNat n == arcU64Int.bringInBounds (Int.ofNat n))) = true
  rw [h0, arc_u64_bringInBounds_of_lt hn]; simp

theorem arc_u64_canRepresent_uint64 (x : UInt64) :
    arcU64Int.canRepresent (Int.ofNat x.toNat) = true :=
  arc_u64_canRepresent_of_lt x.toFin.isLt

theorem arc_u64_val_valid {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (n : UInt64) :
    ⊢@{IProp GF} val_valid X86_64 env (.Int (Int.ofNat n.toNat)) arcU64Ty := by
  unfold val_valid arcU64Ty; ipureintro; exact arc_u64_canRepresent_uint64 n

/-- Equality helper for `Except String MiniRust.Ty` (`BEq` on `Except` without `LawfulBEq`). -/
theorem except_ty_eq_ok_of_match {x : Except String MiniRust.Ty} {expectedTy : MiniRust.Ty}
    (h : (match x with | .ok t => t == expectedTy | .error _ => false) = true) :
    x = .ok expectedTy := by
  cases x with
  | error _ => cases h
  | ok t => exact congrArg Except.ok (beq_iff_eq.mp h)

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
  exact except_ty_eq_ok_of_match (hchk pt hmem)

/-- Cartesian-product enumerator for lists of candidate IDs. -/
def listProdChoices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => let tails := listProdChoices xss; xs.flatMap fun x => tails.map (x :: ·)

private theorem tyListLowers_choices {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} :
    ∀ {ts : List MiniRust.LLBC.Ty} {pts : List PolyTyId}, checkTyListLowersAux krate 8 bundle ts pts 64 = true →
      pts ∈ listProdChoices (ts.map fun t => (List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle t))
  | [], [], _ => List.mem_singleton.mpr rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | t :: ts, pt :: pts, h => by
    have h' : (checkTyLowersAux krate 8 bundle t pt 64 && checkTyListLowersAux krate 8 bundle ts pts 64) = true := h
    simp only [Bool.and_eq_true] at h'
    have hlt : pt < bundle.polyTypes.size := by
      cases Nat.lt_or_ge pt bundle.polyTypes.size with
      | inl hl => exact hl
      | inr hge => have h1 := h'.1; rw [checkTyLowersAux.eq_def] at h1; simp [Array.getElem?_eq_none hge] at h1
    exact List.mem_flatMap.mpr ⟨pt, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, h'.1⟩,
      List.mem_map.mpr ⟨pts, tyListLowers_choices h'.2, rfl⟩⟩

private theorem traitRefListLowers_choices {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} :
    ∀ {trs : List MiniRust.LLBC.TraitRef} {trIds : List TraitRefId}, checkTraitRefListLowersAux krate 8 bundle trs trIds 64 = true →
      trIds ∈ listProdChoices (trs.map fun tr => (List.range bundle.traitRefs.size).filter (checkTraitRefLowers krate 8 bundle tr))
  | [], [], _ => List.mem_singleton.mpr rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | tr :: trs, trId :: trIds, h => by
    have h' : (checkTraitRefLowersAux krate 8 bundle tr trId 64 && checkTraitRefListLowersAux krate 8 bundle trs trIds 64) = true := h
    simp only [Bool.and_eq_true] at h'
    have hlt : trId < bundle.traitRefs.size := by
      cases Nat.lt_or_ge trId bundle.traitRefs.size with
      | inl hl => exact hl
      | inr hge => have h1 := h'.1; rw [checkTraitRefLowersAux.eq_def] at h1; simp [Array.getElem?_eq_none hge] at h1
    exact List.mem_flatMap.mpr ⟨trId, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, h'.1⟩,
      List.mem_map.mpr ⟨trIds, traitRefListLowers_choices h'.2, rfl⟩⟩

def checkAllMatchingFnPtrsInstTo (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (tbl : MonoTables) (env : MonoEnv) (fp : MiniRust.LLBC.FnPtr) (expectedFnName : FnName) : Bool :=
  if !fp.generics.constGenerics.isEmpty then false
  else
    let tyChoices := listProdChoices (fp.generics.types.map fun t => (List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle t))
    let trChoices := listProdChoices (fp.generics.traitRefs.map fun tr => (List.range bundle.traitRefs.size).filter (checkTraitRefLowers krate 8 bundle tr))
    let callees : List PolyCallee := match fp.kind with
      | .Fun fid => tyChoices.flatMap fun ts => trChoices.map fun trs => .Fun { funId := fid, typeArgs := ts, constArgs := [], traitRefs := trs }
      | .Trait tr mid =>
        let trIds := (List.range bundle.traitRefs.size).filter (checkTraitRefLowers krate 8 bundle tr)
        let selfChoices : List (Option PolyTyId) := match tr.traitGenerics.types[0]? with
          | some st => ((List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle st)).map some
          | none => [none]
        trIds.flatMap fun trId => tyChoices.flatMap fun ts => trChoices.flatMap fun trs => selfChoices.map fun s? => .Trait trId mid ts [] trs s?
      | .Builtin _ => []
    callees.all fun callee => match resolveCalleeFull? X86_64 bundle env callee with
      | .ok (.mono k) => tbl.fnOfKey k == some expectedFnName
      | _ => false

theorem calleeInst_of_fnPtrLowers_check {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv} {fp : MiniRust.LLBC.FnPtr}
    {expectedFnName fnName : FnName} {callee : PolyCallee}
    (hchk : checkAllMatchingFnPtrsInstTo krate bundle tbl env fp expectedFnName = true)
    (hfp : FnPtrLowers krate 8 bundle fp callee)
    (hci : CalleeInst X86_64 bundle prog tbl env callee (some fnName)) :
    fnName = expectedFnName := by
  unfold checkAllMatchingFnPtrsInstTo at hchk
  cases hcg : fp.generics.constGenerics with
  | cons _ _ => simp [hcg] at hchk
  | nil =>
    simp only [hcg, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
    have hmem_callee : (match resolveCalleeFull? X86_64 bundle env callee with
        | .ok (.mono k) => tbl.fnOfKey k == some expectedFnName | _ => false) = true := by
      dsimp only [FnPtrLowers, checkFnPtrLowers] at hfp
      cases hk : fp.kind with
      | Fun fid =>
        rw [hk] at hfp hchk; cases callee with
        | Fun fr =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hfp; rcases hfp with ⟨⟨⟨hfid, hts⟩, hcs⟩, htrs⟩; rw [hcg] at hcs
          have hc_nil : fr.constArgs = [] := by cases hfc : fr.constArgs with | nil => rfl | cons _ _ => rw [hfc] at hcs; cases hcs
          apply hchk; refine List.mem_flatMap.mpr ⟨fr.typeArgs, tyListLowers_choices hts, List.mem_map.mpr ⟨fr.traitRefs, traitRefListLowers_choices htrs, ?_⟩⟩
          cases fr; dsimp only at *; subst hfid hc_nil; rfl
        | _ => cases hfp
      | Trait tr mid =>
        rw [hk] at hfp hchk; cases callee with
        | Trait trId pmid tArgs cArgs trArgs selfTy? =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hfp; rcases hfp with ⟨⟨⟨⟨⟨hmid, htr⟩, hts⟩, hcs⟩, htrs⟩, hself⟩
          have htr_lt : trId < bundle.traitRefs.size := by
            cases Nat.lt_or_ge trId bundle.traitRefs.size with
            | inl hl => exact hl
            | inr hge => have h1 := htr; dsimp only [checkTraitRefLowers] at h1; rw [checkTraitRefLowersAux.eq_def] at h1; simp [Array.getElem?_eq_none hge] at h1
          have hc_nil : cArgs = [] := by rw [hcg] at hcs; cases hfc : cArgs with | nil => rfl | cons _ _ => rw [hfc] at hcs; cases hcs
          subst hc_nil; apply hchk
          refine List.mem_flatMap.mpr ⟨trId, List.mem_filter.mpr ⟨List.mem_range.mpr htr_lt, htr⟩, List.mem_flatMap.mpr ⟨tArgs, tyListLowers_choices hts, List.mem_flatMap.mpr ⟨trArgs, traitRefListLowers_choices htrs, ?_⟩⟩⟩
          cases hst0 : tr.traitGenerics.types[0]? with
          | none => rw [hst0] at hself; cases selfTy? with | none => simp [hmid] | some _ => cases hself
          | some st =>
            rw [hst0] at hself; cases selfTy? with
            | none => cases hself
            | some pst =>
              dsimp only at hself
              have hpst_lt : pst < bundle.polyTypes.size := by
                cases Nat.lt_or_ge pst bundle.polyTypes.size with
                | inl hl => exact hl
                | inr hge => dsimp only [checkTyLowers] at hself; rw [checkTyLowersAux.eq_def] at hself; simp [Array.getElem?_eq_none hge] at hself
              exact List.mem_map.mpr ⟨some pst, List.mem_map.mpr ⟨pst, List.mem_filter.mpr ⟨List.mem_range.mpr hpst_lt, hself⟩, rfl⟩, by simp [hmid]⟩
        | _ => cases hfp
      | Builtin _ => rw [hk] at hfp; cases hfp
    cases hrc_eq : resolveCalleeFull? X86_64 bundle env callee with
    | error _ => rw [hrc_eq] at hmem_callee; cases hmem_callee
    | ok rc =>
      rw [hrc_eq] at hmem_callee; cases rc with
      | mono k => have hk_fn : tbl.fnOfKey k = some expectedFnName := beq_iff_eq.mp hmem_callee; cases hci <;> simp_all
      | _ => cases hmem_callee

theorem arc_placeLowersAux_local {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n fuel : Nat}
    (hpl : checkPlaceLowersAux krate 8 bundle { kind := .Local n, ty := ty } mp (fuel + 1) = true) : mp = .Local n := by
  cases mp with
  | Local _ => unfold checkPlaceLowersAux at hpl; simp only [beq_iff_eq] at hpl; exact congrArg PolyPlaceExpr.Local hpl.symm
  | _ => unfold checkPlaceLowersAux at hpl; cases hpl

theorem arc_placeLowers_local {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n : Nat}
    (hpl : PlaceLowers krate 8 bundle { kind := .Local n, ty := ty } mp) : mp = .Local n := arc_placeLowersAux_local hpl

theorem arc_opLowersAux_copyLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n fuel : Nat}
    (hop : checkOperandLowersAux krate 8 bundle (.Copy { kind := .Local n, ty := ty }) mOp (fuel + 2) = true) : mOp = .Load (.Local n) := by
  have hnone : packedSubsliceInfoAny? krate { kind := .Local n, ty := ty } = none := rfl
  cases mOp with
  | Load mp => unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; exact congrArg PolyValueExpr.Load (arc_placeLowersAux_local hop)
  | _ => unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; cases hop

theorem arc_opLowers_copyLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers krate 8 bundle (.Copy { kind := .Local n, ty := ty }) mOp) : mOp = .Load (.Local n) := arc_opLowersAux_copyLocal hop

theorem arc_opLowersAux_moveLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n fuel : Nat}
    (hop : checkOperandLowersAux krate 8 bundle (.Move { kind := .Local n, ty := ty }) mOp (fuel + 2) = true) : mOp = .Load (.Local n) := by
  have hnone : packedSubsliceInfoAny? krate { kind := .Local n, ty := ty } = none := rfl
  cases mOp with
  | Load mp => unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; exact congrArg PolyValueExpr.Load (arc_placeLowersAux_local hop)
  | _ => unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; cases hop

theorem arc_opLowers_moveLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers krate 8 bundle (.Move { kind := .Local n, ty := ty }) mOp) : mOp = .Load (.Local n) := arc_opLowersAux_moveLocal hop

theorem arc_constLowers_int {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {v : Int} {it : MiniRust.LLBC.IntegerTy} {cty : MiniRust.LLBC.Ty} {pc : PolyConst}
    (h : ConstLowers krate 8 bundle { kind := .Integer { value := v, ty := it }, ty := cty } pc) : pc = .Int v (integerTyToMini 8 it) := by
  dsimp only [ConstLowers, checkConstLowers] at h; rw [checkConstLowersAux.eq_def] at h; dsimp only at h
  cases pc with | Int _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [← h.1, ← h.2] | _ => cases h

theorem arc_opLowers_constInt {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {v : Int} {it : MiniRust.LLBC.IntegerTy} {cty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hop : OperandLowers krate 8 bundle (.Const { kind := .Integer { value := v, ty := it }, ty := cty }) mOp) :
    ∃ pt, mOp = .Constant (.Int v (integerTyToMini 8 it)) pt ∧ TyLowers krate 8 bundle cty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop; rw [checkOperandLowersAux.eq_def] at hop; dsimp only at hop; rw [checkConstOperandLowers.eq_def] at hop
  cases mOp with
  | Constant pc pt => dsimp only at hop; simp only [Bool.and_eq_true] at hop; exact ⟨pt, congrArg (PolyValueExpr.Constant · pt) (arc_constLowers_int hop.1), hop.2⟩
  | _ => dsimp only at hop; cases hop

theorem arc_placeInst_local {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {allowPo : Bool} {n : Nat} {mmP : PlaceExpr}
    (h : PlaceInstCore X86_64 bundle prog tbl monoEnv allowPo (.Local n) mmP) : mmP = .Local ⟨mkName n⟩ := by cases h; rfl

theorem arc_valueInst_loadLocal {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {n : Nat} {mmV : ValueExpr}
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Load (.Local n)) mmV) : mmV = .Load (.Local ⟨mkName n⟩) := by
  cases h; next hp => rw [arc_placeInst_local hp]

theorem arc_valueInst_constInt {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {v : Int} {it : IntType} {pt : PolyTyId} {expectedTy : MiniRust.Ty} {mmV : ValueExpr}
    (hres : resolvePolyTy? X86_64 bundle monoEnv pt = .ok (.Int it)) (hexp : expectedTy = .Int it)
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Constant (.Int v it) pt) mmV) : mmV = .Constant (.Int v) expectedTy := by
  subst hexp; cases h
  · next a => rw [hres] at a; cases a
  · next a => rw [hres] at a; cases a
  · next a hci => rw [hres] at a; cases a; cases hci; rfl

/-! ### `MainLocals` Sorted Frame Tracker -/

@[reducible] def arcLocalEq (a b : LocalName) : Bool := a.raw.raw == b.raw.raw

theorem arcLocalEq_iff (a b : LocalName) : arcLocalEq a b = true ↔ a = b := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩; simp [arcLocalEq, beq_iff_eq]

@[reducible] def arcHasLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) : Bool :=
  match l with | [] => false | (k, _) :: tl => if arcLocalEq k loc then true else arcHasLocal loc tl

@[reducible] def arcRemoveLocal {α : Type} (loc : LocalName) (l : List (LocalName × α)) : List (LocalName × α) :=
  match l with | [] => [] | (k, v) :: tl => if arcLocalEq k loc then arcRemoveLocal loc tl else (k, v) :: arcRemoveLocal loc tl

theorem arcHasLocal_eq_false_iff {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    arcHasLocal loc l = false ↔ loc ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [arcHasLocal]
  | cons hd tl ih =>
    rcases hd with ⟨k, _⟩; simp only [arcHasLocal, List.map_cons, List.mem_cons, not_or]
    cases heq : arcLocalEq k loc
    · have hne : loc ≠ k := fun h => by subst h; exact Bool.noConfusion ((arcLocalEq_iff loc loc).mpr rfl ▸ heq)
      simpa [hne] using ih
    · simp [((arcLocalEq_iff k loc).mp heq).symm]

theorem arcRemoveLocal_eq_filter {α : Type} (loc : LocalName) (l : List (LocalName × α)) :
    arcRemoveLocal loc l = l.filter (fun p => decide (p.1 ≠ loc)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩; simp only [arcRemoveLocal, List.filter_cons]
    cases heq : arcLocalEq k loc
    · have hne : decide (k ≠ loc) = true := decide_eq_true fun h => by subst h; exact Bool.noConfusion ((arcLocalEq_iff k k).mpr rfl ▸ heq)
      simp [hne, ih]
    · have hkl := (arcLocalEq_iff k loc).mp heq; subst hkl; simp [ih]

private theorem arcPerm_cons_filter_ne {α β : Type} [DecidableEq α]
    (l : List (α × β)) (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    List.Perm ((k, v) :: l.filter (fun p => decide (p.1 ≠ k))) l := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hflt : tl.filter (fun p => decide ¬p.1 = k) = tl :=
        List.filter_eq_self.mpr fun q hq => decide_eq_true fun heq : q.1 = k =>
          (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [hflt]
    · have hne : hd.1 ≠ k := fun heq => by subst heq; exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(hd.1, v), hmem', rfl⟩)
      simp only [List.filter_cons, decide_eq_true hne, ↓reduceIte]
      exact (List.Perm.swap hd (k, v) _).trans ((ih (List.nodup_cons.mp hnd).2 hmem').cons hd)

private theorem arcMap_fst_filter_ne {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) :
    (l.filter (fun p => decide (p.1 ≠ k))).map Prod.fst = (l.map Prod.fst).filter (fun x => decide (x ≠ k)) := by
  induction l with
  | nil => rfl
  | cons hd _ ih =>
    by_cases h : hd.1 ≠ k
    · simp only [List.filter_cons, List.map_cons, decide_eq_true h, ↓reduceIte, ih]
    · simp only [List.filter_cons, List.map_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ih]

structure MainLocals (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (live : List (LocalName × ThinPointer (BasicProvenance Unit))) : Prop where
  sorted : specMapSorted m
  perm   : List.Perm m.entries live
  nodup  : (live.map Prod.fst).Nodup
  gets   : ∀ p ∈ live, m.get p.1 = some p.2

theorem MainLocals.of_perm_sorted {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hsorted : specMapSorted m) (hperm : List.Perm m.entries live) : MainLocals m live :=
  ⟨hsorted, hperm, (hperm.map Prod.fst).nodup_iff.mp (specMap_nodup_keys_of_sorted hsorted),
    fun _ hp => specMap_get_of_perm_sorted hsorted hperm hp⟩

theorem MainLocals.get {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) : m.get loc = some ptr := h.gets (loc, ptr) hmem

theorem MainLocals.get_none {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} (hnotin : arcHasLocal loc live = false) : m.get loc = none :=
  specMap_get_none_of_perm_not_mem h.sorted h.perm fun v hv =>
    ((arcHasLocal_eq_false_iff loc live).mp hnotin) (List.mem_map.mpr ⟨(loc, v), hv, rfl⟩)

theorem MainLocals.insert_fresh {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} (ptr : ThinPointer (BasicProvenance Unit))
    (hnotin : arcHasLocal loc live = false) : MainLocals (m.insertOnly loc ptr) ((loc, ptr) :: live) := by
  have hnotin' := (arcHasLocal_eq_false_iff loc live).mp hnotin
  refine ⟨specMapSorted_insertOnly m loc ptr h.sorted,
    (specMap_perm_insertOnly_of_get_none m loc ptr (h.get_none hnotin)).trans (h.perm.cons (loc, ptr)),
    List.nodup_cons.mpr ⟨hnotin', h.nodup⟩, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact IrisExt.specMap_get_insertOnly_self m loc ptr
  · rw [IrisExt.specMap_get_insertOnly_ne m (fun heq : loc = p.1 => hnotin' (heq.symm ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)) ptr]; exact h.gets p hp'

theorem MainLocals.remove {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : MainLocals m live) {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    (hmem : (loc, ptr) ∈ live) : ∃ locals', m.remove loc = (some ptr, locals') ∧ MainLocals locals' (arcRemoveLocal loc live) := by
  rw [arcRemoveLocal_eq_filter]
  obtain ⟨locals', hrem, hs', _, hgets'⟩ := specMap_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem)
  have hperm' : List.Perm m.entries ((loc, ptr) :: locals'.entries) := by
    have hp := specMap_perm_remove_of_sorted_get_some m loc ptr h.sorted (h.get hmem); rwa [hrem] at hp
  refine ⟨locals', hrem, hs', ((hperm'.symm.trans h.perm).trans (arcPerm_cons_filter_ne live h.nodup hmem).symm).cons_inv,
    by rw [arcMap_fst_filter_ne]; exact h.nodup.filter _, fun p hp => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq] at hp; rw [hgets' p.1 hp.2]; exact h.gets p hp.1

theorem arc_stackPlace_widen_eq (id : AllocId) (ba : Address) :
    ({ ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = stackPlace id ba := rfl

theorem arc_sameRuntime_frame {callers : SpecList (StackFrame (BasicMem X86_64))} {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {fr0 : StackFrame (BasicMem X86_64)} {th0 th1 : Thread (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th0 th1) (hth0 : th0 = { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up }) :
    ∃ fr1, th1 = { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } ∧ fr1.func = fr0.func ∧ fr1.locals = fr0.locals := by
  rcases hsr with ⟨c', f1, f2, u', h1, h2, hfn, hloc, _⟩; rw [hth0] at h1
  have hst := congrArg Thread.stack h1; have hup := congrArg Thread.unwind_payloads h1; dsimp only at hst hup
  have hrev := congrArg List.reverse hst
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
  have hc : callers = c' := by simpa using congrArg List.reverse hrev.2
  subst hc hup; have hf1 := hrev.1; subst hf1; exact ⟨f2, h2, hfn, hloc⟩

end DeclsAndHelpers

/-! ### Kernel Proof of `OracleDeclExactNonLegacy` for `arcProgBundle` -/

noncomputable section ProgBundleOracleExact

theorem getPolyTy?_of_toList {b : PolyBundle} {id : PolyTyId} {d : PolyTyDef}
    (h : b.polyTypes.toList[id]? = some d) : getPolyTy? b id = .ok d :=
  getPolyTy?_of_toList_some h

private theorem list_find?_of_take {α : Type} {xs : List α} {p : α → Bool} {n : Nat} {x : α}
    (h : (xs.take n).find? p = some x) : xs.find? p = some x := by
  induction n generalizing xs with
  | zero => simp at h
  | succ _ ih =>
    cases xs with
    | nil => simp at h
    | cons hd _ =>
      simp only [List.take_succ_cons, List.find?_cons] at h ⊢
      cases hp : p hd
      · simp only [hp] at h ⊢; exact ih h
      · simp only [hp] at h ⊢; exact h

theorem findAdt?_of_take {b : PolyBundle} {id n : Nat} {a : PolyAdtDecl}
    (h : (b.adts.toList.take n).find? (·.id == id) = some a) : findAdt? b id = .ok a := by
  unfold findAdt?
  rw [← Array.find?_toList, list_find?_of_take h]; rfl

set_option Elab.async false in
theorem arcProgBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 arcMonoProg arcProgBundle declId :=
  checkOracleDeclExactBool_sound (by arc_kernel_cbv)

end ProgBundleOracleExact

/-! ## Section 3: Foreign Harness (`minirust_print`), `add_with_overflow`, & `LAstWP` Step Combinators -/

noncomputable section ShimSpecsAndSteppers

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem arc_localPlace_of_allocInfo (fr : StackFrame (BasicMem X86_64)) (k : Nat) (id : AllocId) (ba : Address)
    (ty : MiniRust.Ty) (sz : Size) (al : Align) (hfty : fr.func.locals.get ⟨mkName k⟩ = some ty)
    (hloc : fr.locals.get ⟨mkName k⟩ = some ⟨ba, some (id, ())⟩) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF} localPlace X86_64 fr k id ba ty sz al := by
  unfold localPlace; iintro H; isplitr; { ipureintro; exact ⟨hfty, hloc⟩ }; iexact H

noncomputable def printSpec (env : GlobalEnv (BasicMem X86_64)) (x : UInt64) (s : String) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat x.toNat), arcU64Ty)]⌝ ∗ output_is env.stdout s)
  Post := fun _ rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout (s ++ toString x.toNat ++ "\n"))

/-- Verified specification for the synthesized 2-BB foreign harness shim `minirust_print`,
    appending `toString x.toNat ++ "\n"` to `stdout`. -/
theorem printMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (x : UInt64) (s : String) :
    ⊢@{IProp GF} lfn_spec pc TermPost printMfn (printSpec pc.env x s) := by
  have hstart_p : printMfn.start = ⟨mkName 0⟩ := rfl
  have hret_print : printMfn.ret = ⟨mkName 0⟩ := rfl
  have hargs_print : printMfn.args = [⟨mkName 1⟩] := rfl
  have hloc0_p : printMfn.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := rfl
  have hloc1_p : printMfn.locals.get ⟨mkName 1⟩ = some arcU64Ty := rfl
  let bb0 : BasicBlock := {
    statements := [.Validate (.Local ⟨mkName 1⟩) true],
    terminator := .Intrinsic .PrintStdout [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩),
    kind := .Regular }
  let bb1 : BasicBlock := { statements := [], terminator := .Return, kind := .Regular }
  have hbb0_p : printMfn.blocks.get ⟨mkName 0⟩ = some bb0 := rfl
  have hbb1_p : printMfn.blocks.get ⟨mkName 1⟩ = some bb1 := rfl
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec; imodintro; iapply (lfn_wp_of_LCfgWP κ0 TermPost printMfn (printSpec pc.env x s))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold printSpec at Hpre; icases Hpre with ⟨%hargs, Hout⟩
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = MiniRust.unitTy := by rw [hret_print, hloc0_p] at hret_ty; exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr
    icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    change some (LayoutStrategy.Sized arcSz0 arcAl1) = some (LayoutStrategy.Sized sz0 al0) at hlay0; cases hlay0
    rw [hret_print, hargs_print] at hperm; irevert Hargs_fr; rw [hargs_print, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]; iintro ⟨Harg1, _⟩
    iunfold live_frame_arg_pts at Harg1
    icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have haty1 : aty1 = arcU64Ty := by rw [hfn, hloc1_p] at hfty1; exact (Option.some.inj hfty1).symm
    subst haty1; rw [arc_u64_layout] at hlay1; cases hlay1
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some arcU64Ty := by rw [hfn]; exact hloc1_p
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by rw [hfn]; exact hloc0_p
    have Hlp1 := arc_localPlace_of_allocInfo (GF := GF) callee_fr 1 id1 ba1 arcU64Ty arcSz8 arcAl8 hfty1' hget1
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0 := by rw [hfn, hnb, hstart_p]; exact hbb0_p
    have hne0 : (callee_fr.next_stmt == bb0.statements.len) = false := by rw [hns]; rfl
    have hstmt0 : bb0.statements.indexAtM callee_fr.next_stmt = .ret (.Validate (.Local ⟨mkName 1⟩) true) := by rw [hns]; rfl
    let RestPrint : IProp GF := iprop(
      stackSlotTok X86_64 id0 .Stack ba0 arcSz0 arcAl1 ∗ stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (printSpec pc.env x s).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗
        threadWP pc.env TermPost tid caller_th'))
    irevert Hp1; dsimp only; rw [arc_stackPlace_widen_eq]; iintro Hp1
    irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) callee_fr up bb0 (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext
    have Hval_step : iprop(
        live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty ∗
        output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗ RestPrint) ⊢@{IProp GF}
        LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } (.Validate (.Local ⟨mkName 1⟩) true)
          (fun th1 => iprop(∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
            LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } (.Local ⟨mkName 1⟩) true _ _ ?_
      iintro ⟨Hp1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩; ihave #Hlp1_val := Hlp1 $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } callee_fr 1 id1 ba1 arcU64Ty arcSz8 arcAl8
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1_val
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont] Hpl1
      iintro %p_v %ty_v ⟨%hp_v, %hty_v⟩; subst hp_v hty_v; iexists (.Int (Int.ofNat x.toNat))
      isplitr; { ipureintro; exact ⟨hpc ▸ arc_u64_wf _, arc_widePtrWf, arc_u64_noSafePtrs, callers ++ [caller_fr], callee_fr, rfl⟩ }
      isplitl [Hp1]; { dsimp only [stackPlace]; iexact Hp1 }; iintro Hp1; irevert Hp1; dsimp only; iintro Hp1
      iexists callers ++ [caller_fr], callee_fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
      have heq0_1 : (fr1.next_stmt == bb0.statements.len) = true := by dsimp only [fr1]; rw [hns]; rfl
      iapply (lcfg_intrinsic_printStdout arc_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr1 up bb0 [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) ⟨mkName 1⟩ hbb0 heq0_1 rfl (hpc ▸ arc_unit_wf _) s
        iprop(output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
          live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty ∗ RestPrint))
      · iintro ⟨Hout, Hun0, Hp1, Htok0, Htok1, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
        icases stackSlotTok_extract_info id0 .Stack ba0 arcSz0 arcAl1 $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
        ihave #Hlp1_fr1 := arc_localPlace_of_allocInfo fr1 1 id1 ba1 arcU64Ty arcSz8 arcAl8 hfty1' hget1 $$ Hinfo1'
        ihave #Hlp0_fr1 := arc_localPlace_of_allocInfo fr1 0 id0 ba0 MiniRust.unitTy arcSz0 arcAl1 hfty0' hget0 $$ Hinfo0'
        let th1 : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
        ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th1 fr1 0 id0 ba0 MiniRust.unitTy arcSz0 arcAl1
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp0_fr1
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hpl0
        iintro %rp %rt ⟨%hrp, %hrt⟩; subst hrp hrt
        ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th1 fr1 1 id1 ba1 arcU64Ty arcSz8 arcAl8
          (.own 1) (.Int (Int.ofNat x.toNat)) (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) (hpc ▸ arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp1_fr1 Hp1
        iapply (LValTypedListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _
          iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th1 (.Load (.Local ⟨mkName 1⟩))
              (fun mv mty => iprop(⌜mv = .Int (Int.ofNat x.toNat) ∧ mty = arcU64Ty⌝ ∗ live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty)) ∗
            output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗ RestPrint) ?_)
        · iintro ⟨Hlv1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
          iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Htok0 Htok1 HdstU Hcont] Hlv1
          iintro %mv %mty ⟨⟨%hmv, %hmty⟩, Hp1⟩; subst hmv hmty
          ihave Hnil := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th1 $$ []; { itrivial }
          iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hnil
          iintro %evalArgs %heval; subst heval
          isplitr
          · ipureintro; refine ⟨rfl, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; subst hp; exact Or.inl ⟨Int.ofNat x.toNat, rfl⟩
          isplitl [Hout]; { iexact Hout }; isplitl [Hun0]; { iexact Hun0 }
          iintro %th4 %hjmp Hout' Hret_pts
          have hth4_eq : th4 = { stack := (callers ++ [caller_fr]) ++ [fr1.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := up } := by
            have h := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up ⟨mkName 1⟩
            rw [h] at hjmp; exact ITree.ret.inj hjmp.symm
          subst hth4_eq; let fr2 := fr1.jumpToBlock ⟨mkName 1⟩
          have hbb1 : fr2.func.blocks.get fr2.next_block = some bb1 := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hbb1_p
          have hloc0_2 : fr2.locals.get fr2.func.ret = some ⟨ba0, some (id0, ())⟩ := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn, hret_print]; exact hget0
          have hperm2 : fr2.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := hperm
          obtain ⟨pref, suff, hentries2⟩ := List.append_of_mem (hperm2.mem_iff.mpr (List.mem_cons_self ..))
          have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] (pref ++ suff) := ((hperm2.symm.trans (by rw [hentries2])).trans List.perm_middle).cons_inv
          have hDeref : (emp : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @> langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
            iintro _
            have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env unitValue MiniRust.unitTy) := by unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
            iapply IrisITree.wpi_wand
            · iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy arc_unit_noSafePtrs); istop; exact hvu
            · iintro %u _; cases u; itrivial
          have hret_fr2 : fr2.func.ret = ⟨mkName 0⟩ := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hret_print
          rw [← hret_fr2] at hentries2; rw [List.append_assoc]
          rw [show fr1.jumpToBlock ⟨mkName 1⟩ = fr2 from rfl, show ([caller_fr] ++ [fr2] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr2] from rfl]
          iapply (lcfg_return_live arc_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F)
            caller_fr fr2 callers up bb1 nb ub caller_ret_ptr ⟨ba0, some (id0, ())⟩ MiniRust.unitTy unitValue pref suff iprop(emp) hbb1 rfl rfl hpop
            (by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn, hret_print]; exact hloc0_p) hloc0_2 hentries2 (hpc ▸ arc_unit_wf _) hDeref)
          isplitr; { itrivial }
          isplitl [Htok0]; { iexists id0, arcSz0, arcAl1; isplitr; { ipureintro; exact ⟨rfl, arc_unit_layout⟩ }; iexact Htok0 }
          isplitl [Hret_pts]; { irevert Hret_pts; dsimp only [stackPlace]; iintro Hret_pts; iexact Hret_pts }
          isplitl [Htok1 Hp1]
          · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr2.func) hperm_rest).mp
            dsimp only [listSep]; isplitl [Htok1 Hp1]
            · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcU64Ty
              isplitr; { ipureintro; exact ⟨hfty1', arc_u64_layout, rfl⟩ }; isplitl [Htok1]; { iexact Htok1 }
              iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty); dsimp only [stackPlace]; iexact Hp1
            · itrivial
          isplitl [HdstU]; { iexact HdstU }; iintro _ Hpool Hcaller_pts
          iapply Hcont $$ [] [Hout'] Hpool Hcaller_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
          iunfold printSpec; isplitr; { ipureintro; rfl }
          have hout : (output_is pc.env.stdout (s ++ evalPrintOutput [(.Int (Int.ofNat x.toNat), arcU64Ty)]) : IProp GF) =
              output_is pc.env.stdout (s ++ toString x.toNat ++ "\n") := by simp [evalPrintOutput, String.append_assoc, Int.repr]
          rw [← hout]; iexact Hout'
        · dsimp only [RestPrint]; iframe Hlv1 Hout Hun0 Htok0 Htok1 HdstU Hcont
      · inext; dsimp only [RestPrint]; iframe Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont
    iapply Hval_step; dsimp only [RestPrint]; iframe Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont

def addOverflowSpec (x y : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat x.toNat), arcU64Ty), (.Int (Int.ofNat y.toNat), arcU64Ty)]⌝)
  Post := fun _ rv =>
    let raw := Int.ofNat x.toNat + Int.ofNat y.toNat
    iprop(⌜rv = .Tuple [.Int (arcU64Int.bringInBounds raw), .Bool (!arcU64Int.canRepresent raw)]⌝)

private theorem arc_u64_withOverflow : arcU64Int.withOverflow X86_64 = .ret arcTupleU64BoolTy := by
  have h : arcU64Int.withOverflow? X86_64 = some arcTupleU64BoolTy := rfl
  simp only [IntType.withOverflow, h, Option.unwrapM]; rfl

/-- Verified `lfn_spec` for Charon's 1-BB `add_with_overflow<u64>` intrinsic shim (`FD[12]`). -/
theorem addOverflowU64Mfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (x y : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost addOverflowU64Mfn (addOverflowSpec (GF := GF) x y) := by
  have hstart_m : addOverflowU64Mfn.start = ⟨mkName 0⟩ := rfl
  have hret : addOverflowU64Mfn.ret = ⟨mkName 0⟩ := rfl
  have hargs_m : addOverflowU64Mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := rfl
  have hl0 : addOverflowU64Mfn.locals.get ⟨mkName 0⟩ = some arcTupleU64BoolTy := rfl
  have hl1 : addOverflowU64Mfn.locals.get ⟨mkName 1⟩ = some arcU64Ty := rfl
  have hl2 : addOverflowU64Mfn.locals.get ⟨mkName 2⟩ = some arcU64Ty := rfl
  let bb0 : BasicBlock := {
    statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true,
      .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow .Add) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))]
    terminator := .Return, kind := .Regular }
  have hbb0_m : addOverflowU64Mfn.blocks.get ⟨mkName 0⟩ = some bb0 := rfl
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec; imodintro; iapply (lfn_wp_of_LCfgWP κ0 TermPost addOverflowU64Mfn (addOverflowSpec (GF := GF) x y))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold addOverflowSpec at Hpre; icases Hpre with %hargs
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = arcTupleU64BoolTy := by rw [hret, hl0] at hret_ty; exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr
    icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rcases (LayoutStrategy.Sized.inj (Option.some.inj (hlay0.symm.trans arc_tupleU64Bool_layout))) with ⟨rfl, rfl⟩
    rw [hret, hargs_m] at hperm; irevert Hargs_fr; rw [hargs_m, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]; iintro ⟨Harg1, Harg2, _⟩
    iunfold live_frame_arg_pts at Harg1 Harg2
    icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    icases Harg2 with ⟨%id2, %sz2, %al2, %aty2, %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have haty1 : aty1 = arcU64Ty := by rw [hfn, hl1] at hfty1; exact (Option.some.inj hfty1).symm
    have haty2 : aty2 = arcU64Ty := by rw [hfn, hl2] at hfty2; exact (Option.some.inj hfty2).symm
    subst haty1 haty2
    rcases (LayoutStrategy.Sized.inj (Option.some.inj (hlay1.symm.trans arc_u64_layout))) with ⟨rfl, rfl⟩
    rcases (LayoutStrategy.Sized.inj (Option.some.inj (hlay2.symm.trans arc_u64_layout))) with ⟨rfl, rfl⟩
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
    rcases p2 with ⟨ba2, prov2⟩; dsimp only at hprov2; subst hprov2
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0 := by rw [hfn, hnb, hstart_m]; exact hbb0_m
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget2 : callee_fr.locals.get ⟨mkName 2⟩ = some ⟨ba2, some (id2, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some arcTupleU64BoolTy := by rw [hfn]; exact hl0
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some arcU64Ty := by rw [hfn]; exact hl1
    have hfty2' : callee_fr.func.locals.get ⟨mkName 2⟩ = some arcU64Ty := by rw [hfn]; exact hl2
    irevert Hun0 Hp1 Hp2; dsimp only; rw [arc_stackPlace_widen_eq, arc_stackPlace_widen_eq, arc_stackPlace_widen_eq]; iintro Hun0 Hp1 Hp2
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    have hne0 : (callee_fr.next_stmt == bb0.statements.len) = false := by rw [hns]; rfl
    have hstmt0 : bb0.statements.indexAtM callee_fr.next_stmt = .ret (.Validate (.Local ⟨mkName 1⟩) true) := by rw [hns]; rfl
    let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
    let fr2 : StackFrame (BasicMem X86_64) := { fr1 with next_stmt := fr1.next_stmt + 1 }
    have Hlp1_mk := arc_localPlace_of_allocInfo (GF := GF) callee_fr 1 id1 ba1 arcU64Ty arcSz8 arcAl8 hfty1' hget1
    have Hlp2_mk := arc_localPlace_of_allocInfo (GF := GF) fr1 2 id2 ba2 arcU64Ty arcSz8 arcAl8 hfty2' hget2
    have Hlp0'_mk := arc_localPlace_of_allocInfo (GF := GF) fr2 0 id0 ba0 arcTupleU64BoolTy arcSz16 arcAl8 hfty0' hget0
    have Hlp1'_mk : alloc_info (T := X86_64) id1 .Stack ba1 arcSz8 arcAl8 ⊢@{IProp GF} localPlace X86_64 fr2 1 id1 ba1 arcU64Ty arcSz8 arcAl8 := Hlp1_mk
    have Hlp2'_mk : alloc_info (T := X86_64) id2 .Stack ba2 arcSz8 arcAl8 ⊢@{IProp GF} localPlace X86_64 fr2 2 id2 ba2 arcU64Ty arcSz8 arcAl8 := Hlp2_mk
    let P_step : IProp GF := iprop(
      live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty ∗
      live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) arcU64Ty ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) arcTupleU64BoolTy ∗
      stackSlotTok X86_64 id0 .Stack ba0 arcSz16 arcAl8 ∗ stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗ stackSlotTok X86_64 id2 .Stack ba2 arcSz8 arcAl8 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) arcTupleU64BoolTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (addOverflowSpec x y).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val arcTupleU64BoolTy -∗ threadWP pc.env TermPost tid caller_th'))
    have Hstep1 : P_step ⊢@{IProp GF} LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } (.Validate (.Local ⟨mkName 1⟩) true)
        (fun th1 => iprop(∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
          LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ (.Local ⟨mkName 1⟩) true _ P_step ?_
      iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩; ihave #Hlp1 := Hlp1_mk $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ callee_fr 1 id1 ba1 arcU64Ty arcSz8 arcAl8
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl1
      iintro %pv1 %tv1 ⟨%hpv1, %htv1⟩; subst hpv1 htv1; iexists (.Int (Int.ofNat x.toNat))
      isplitr; { ipureintro; exact ⟨hpc ▸ arc_u64_wf _, arc_widePtrWf, arc_u64_noSafePtrs, callers ++ [caller_fr], callee_fr, rfl⟩ }
      isplitl [Hp1]; { iexact Hp1 }; iintro Hp1; iexists callers ++ [caller_fr], callee_fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      have hne1 : (fr1.next_stmt == bb0.statements.len) = false := by dsimp only [fr1]; rw [hns]; rfl
      have hstmt1 : bb0.statements.indexAtM fr1.next_stmt = .ret (.Validate (.Local ⟨mkName 2⟩) true) := by dsimp only [fr1]; rw [hns]; rfl
      have Hstep2 : P_step ⊢@{IProp GF} LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up } (.Validate (.Local ⟨mkName 2⟩) true)
          (fun th2 => iprop(∃ init2 fr2, ⌜th2.stack = init2 ++ [fr2] ∧ th2.state = .Enabled⌝ ∗
            LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th2 with stack := init2 ++ [{ fr2 with next_stmt := fr2.next_stmt + 1 }] })) := by
        refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ (.Local ⟨mkName 2⟩) true _ P_step ?_
        iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id2 .Stack ba2 arcSz8 arcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩; ihave #Hlp2 := Hlp2_mk $$ Hinfo2
        ihave Hpl2 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid _ fr1 2 id2 ba2 arcU64Ty arcSz8 arcAl8
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp2
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl2
        iintro %pv2 %tv2 ⟨%hpv2, %htv2⟩; subst hpv2 htv2; iexists (.Int (Int.ofNat y.toNat))
        isplitr; { ipureintro; exact ⟨hpc ▸ arc_u64_wf _, arc_widePtrWf, arc_u64_noSafePtrs, callers ++ [caller_fr], fr1, rfl⟩ }
        isplitl [Hp2]; { iexact Hp2 }; iintro Hp2; iexists callers ++ [caller_fr], fr1; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
        have hne2 : (fr2.next_stmt == bb0.statements.len) = false := by dsimp only [fr2, fr1]; rw [hns]; rfl
        have hstmt2 : bb0.statements.indexAtM fr2.next_stmt = .ret (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow .Add) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))) := by dsimp only [fr2, fr1]; rw [hns]; rfl
        let th2 : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
        have Hstep3 : P_step ⊢@{IProp GF} LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2
            (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow .Add) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩))))
            (fun th3 => iprop(∃ init3 fr3, ⌜th3.stack = init3 ++ [fr3] ∧ th3.state = .Enabled⌝ ∗
              LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False)) { th3 with stack := init3 ++ [{ fr3 with next_stmt := fr3.next_stmt + 1 }] })) := by
          refine lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) th2 _ _ _ P_step ?_
          iintro ⟨Hp1, Hp2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
          icases stackSlotTok_extract_info id0 .Stack ba0 arcSz16 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
          icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
          icases stackSlotTok_extract_info id2 .Stack ba2 arcSz8 arcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2'⟩
          ihave #Hlp0' := Hlp0'_mk $$ Hinfo0'; ihave #Hlp1' := Hlp1'_mk $$ Hinfo1'; ihave #Hlp2' := Hlp2'_mk $$ Hinfo2'
          ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) th2 fr2 0 id0 ba0
            arcTupleU64BoolTy arcSz16 arcAl8 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) $$ Hlp0'
          iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hpl0
          iintro %rp0 %rt0 ⟨%hrp0, %hrt0⟩; subst hrp0 hrt0
          ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th2 fr2 1 id1 ba1 arcU64Ty arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat x.toNat)) (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) (hpc ▸ arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp1' Hp1
          ihave Hlv2 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th2 fr2 2 id2 ba2 arcU64Ty arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat y.toNat)) (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) (hpc ▸ arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp2' Hp2
          iapply (lval_binOp_intWithOverflow κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) th2 .Add (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)) _
            iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2 (.Load (.Local ⟨mkName 1⟩)) (fun v1 t1 => iprop(⌜v1 = .Int (Int.ofNat x.toNat) ∧ t1 = arcU64Ty⌝ ∗ live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty)) ∗
              LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th2 (.Load (.Local ⟨mkName 2⟩)) (fun v2 t2 => iprop(⌜v2 = .Int (Int.ofNat y.toNat) ∧ t2 = arcU64Ty⌝ ∗ live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) arcU64Ty)) ∗
              live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) arcTupleU64BoolTy ∗ stackSlotTok X86_64 id0 .Stack ba0 arcSz16 arcAl8 ∗ stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗ stackSlotTok X86_64 id2 .Stack ba2 arcSz8 arcAl8 ∗
              live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) arcTupleU64BoolTy ∗
              (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗ (addOverflowSpec x y).Post γt ret_val -∗ NaPool γt F -∗ live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val arcTupleU64BoolTy -∗ threadWP pc.env TermPost tid caller_th')) ?_)
          · iintro ⟨Hlv1, Hlv2, Hun0, Htok0, Htok1, Htok2, HdstU, Hcont⟩
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hlv2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hlv1
            iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp1⟩; subst hv1 ht1
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hun0 Htok0 Htok1 Htok2 HdstU Hcont] Hlv2
            iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp2⟩; subst hv2 ht2
            iexists Int.ofNat x.toNat, Int.ofNat y.toNat, arcU64Int, arcTupleU64BoolTy
            isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, arc_u64_withOverflow⟩ }
            isplitr; { ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ arc_tupleU64Bool_wf _⟩ }
            isplitl [Hun0]; { iexact Hun0 }
            let raw := Int.ofNat x.toNat + Int.ofNat y.toNat
            isplitr
            · unfold val_valid arcTupleU64BoolTy tuple_fields_valid; isplitr; { ipureintro; rfl }
              isplitr; { unfold val_valid arcU64Ty IntType.canRepresent; dsimp only; ipureintro; exact specInt_inBounds_bringInBounds raw .Unsigned { raw := 8 } (by decide) }
              unfold tuple_fields_valid; isplitr; { unfold val_valid; itrivial }; unfold tuple_fields_valid; itrivial
            iintro Hp0; iexists callers ++ [caller_fr], fr2; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
            let fr3 : StackFrame (BasicMem X86_64) := { fr2 with next_stmt := fr2.next_stmt + 1 }
            have heq3 : (fr3.next_stmt == bb0.statements.len) = true := by dsimp only [fr3, fr2, fr1]; rw [hns]; rfl
            have hloc0_3 : fr3.locals.get fr3.func.ret = some ⟨ba0, some (id0, ())⟩ := by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]; exact hget0
            have hperm3 : fr3.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := hperm
            obtain ⟨pref, suff, hentries3⟩ := List.append_of_mem (hperm3.mem_iff.mpr (List.mem_cons_self ..))
            have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] (pref ++ suff) := ((hperm3.symm.trans (by rw [hentries3])).trans List.perm_middle).cons_inv
            have hDeref : (emp : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [.Int (arcU64Int.bringInBounds raw), .Bool (!arcU64Int.canRepresent raw)]) arcTupleU64BoolTy).run) @> langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
              iintro _
              have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env (.Tuple [.Int (arcU64Int.bringInBounds raw), .Bool (!arcU64Int.canRepresent raw)]) arcTupleU64BoolTy) := by
                unfold val_valid arcTupleU64BoolTy tuple_fields_valid; isplitr; { ipureintro; rfl }
                isplitr; { unfold val_valid arcU64Ty IntType.canRepresent; dsimp only; ipureintro; exact specInt_inBounds_bringInBounds raw .Unsigned { raw := 8 } (by decide) }
                unfold tuple_fields_valid; isplitr; { unfold val_valid; itrivial }; unfold tuple_fields_valid; itrivial
              iapply IrisITree.wpi_wand
              · iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env _ arcTupleU64BoolTy arc_tupleU64Bool_noSafePtrs); istop; exact hvu
              · iintro %u _; cases u; itrivial
            have hret_fr3 : fr3.func.ret = ⟨mkName 0⟩ := by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]
            rw [← hret_fr3] at hentries3; rw [List.append_assoc]
            have hstk3 : ([caller_fr] ++ [fr3] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr3] := rfl
            rw [hstk3]
            iapply (lcfg_return_live arc_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F) caller_fr fr3 callers up bb0 nb ub caller_ret_ptr ⟨ba0, some (id0, ())⟩ arcTupleU64BoolTy (.Tuple [.Int (arcU64Int.bringInBounds raw), .Bool (!arcU64Int.canRepresent raw)]) pref suff iprop(emp) hbb0 heq3 rfl hpop
              (by dsimp only [fr3, fr2, fr1]; rw [hfn, hret]; exact hl0) hloc0_3 hentries3 (hpc ▸ arc_tupleU64Bool_wf _) hDeref)
            isplitr; { itrivial }
            isplitl [Htok0]; { iexists id0, arcSz16, arcAl8; isplitr; { ipureintro; exact ⟨rfl, arc_tupleU64Bool_layout⟩ }; iexact Htok0 }
            isplitl [Hp0]; { irevert Hp0; dsimp only [stackPlace, raw]; iintro Hp0; iexact Hp0 }
            isplitl [Htok1 Hp1 Htok2 Hp2]
            · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr3.func) hperm_rest).mp; dsimp only [listSep]
              isplitl [Htok1 Hp1]
              · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcU64Ty; isplitr; { ipureintro; exact ⟨hfty1', arc_u64_layout, rfl⟩ }
                isplitl [Htok1]; { iexact Htok1 }; iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty); dsimp only [stackPlace]; iexact Hp1
              isplitl [Htok2 Hp2]
              · iunfold live_local_slot_res; iexists id2, arcSz8, arcAl8, arcU64Ty; isplitr; { ipureintro; exact ⟨hfty2', arc_u64_layout, rfl⟩ }
                isplitl [Htok2]; { iexact Htok2 }; iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat y.toNat)) arcU64Ty); dsimp only [stackPlace]; iexact Hp2
              · itrivial
            isplitl [HdstU]; { iexact HdstU }; iintro _ Hpool Hcaller_pts
            iapply Hcont $$ [] [] Hpool Hcaller_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
            iunfold addOverflowSpec; ipureintro; rfl
          · iframe Hlv1 Hlv2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
        iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
          (callers ++ [caller_fr]) fr2 up bb0
          (.Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow .Add) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩))))
          hbb0 hne2 hstmt2)
        inext; iapply Hstep3; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr1 up bb0 (.Validate (.Local ⟨mkName 2⟩) true) hbb0 hne1 hstmt1)
      inext; iapply Hstep2; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) callee_fr up bb0 (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext; iapply Hstep1; dsimp only [P_step]; iframe Hp1 Hp2 Hun0 Htok0 Htok1 Htok2 HdstU Hcont

/-! ### Reusable `LAstWP` `StorageLive` / `StorageDead` Combinators over `MainLocals` -/

theorem arc_step_sl {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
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
    (hnotin : arcHasLocal ⟨mkName loc⟩ live = false) :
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
  irevert Hun; rw [arc_stackPlace_widen_eq]; iintro Hun
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok, #Hinfo⟩
  have hlocs' : MainLocals fr'.locals ((⟨mkName loc⟩, ⟨ba, some (id, ())⟩) :: live) := by
    rw [hloc', hfr_eq]; exact hlocs.insert_fresh _ hnotin
  iapply Hk $$ %id %ba %fr' %st' [] Htok Hun Hinfo
  ipureintro; exact ⟨hba, hal, hinb, hfn', hlocs', hst'⟩

theorem arc_step_sd_uninit {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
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
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (arcRemoveLocal ⟨mkName loc⟩ live) ∧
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
  isplitl [Hun]; · (rw [arc_stackPlace_widen_eq]; iexact Hun)
  iintro %locs' %fr' %st' %⟨hrem', _, _, _, hfn', hloc', hst'⟩
  have hlocs' : MainLocals fr'.locals (arcRemoveLocal ⟨mkName loc⟩ live) := by
    rw [hfr_eq, hrem_exp] at hrem'; injection hrem' with _ h_eq; rw [hloc', ← h_eq]; exact hlocs_exp
  iapply Hk $$ %fr' %st' []; · (ipureintro; exact ⟨hfn', hlocs', hst'⟩)

theorem arc_step_sd_live {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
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
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (arcRemoveLocal ⟨mkName loc⟩ live) ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  iintro ⟨Htok, Hp, Hk⟩
  ihave Hun := live_place_pts_to_uninit pc0.env (stackPlace id ba) (.own 1) v ty $$ Hp
  iapply (arc_step_sd_uninit loc ty sz al fr hst hfn hlocs hns hmfn hlay hwf id ba hmem)
  iframe Htok Hun Hk

end ShimSpecsAndSteppers

section ArcCertTactics

open Lean Meta Elab Tactic

theorem arc_body_eq_some_getD {fd : MiniRust.LLBC.FunDecl} (d : MiniRust.LLBC.StructuredBody)
    (h : fd.body.isSome = true) : fd.body = some (fd.body.getD d) := by
  cases hb : fd.body with
  | none => rw [hb] at h; cases h
  | some _ => rfl

private def arcReduceCertInput (e : Expr) : MetaM Expr := do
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

private partial def arcReduceMonoEnv (e : Expr) : MetaM Expr := do
  let e ← arcReduceCertInput e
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
        if a.hasFVar then arcReduceMonoEnv a else pure a
      return mkAppN fn args'
  return e

private partial def arcEvalDataWithKernelCbv (tmpls : Array ArcWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) : Nat → Expr → TacticM Expr
  | 0, e => return e
  | fuel + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "arcEvalDataWithKernelCbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    let args := w.getAppArgs
    if fn.isConstOf ``Bool.rec && args.size ≥ 4 then
      let (b, _) ← arcEvalClosedBool tmpls cache 1024 args[3]!
      let next := mkAppN (if b then args[2]! else args[1]!) (args.extract 4 args.size)
      return ← arcEvalDataWithKernelCbv tmpls cache (fuel + 1) next
    if fn.isConstOf ``Decidable.rec && args.size ≥ 4 then
      let pW ← match Lean.Kernel.whnf env {} args[0]! with | .ok pw => pure pw | .error _ => pure args[0]!
      if pW.isAppOfArity ``Eq 3 && pW.getAppArgs[0]!.isConstOf ``Bool then
        let eqArgs := pW.getAppArgs
        let (bL, pfL) ← arcEvalClosedBool tmpls cache 1024 eqArgs[1]!
        let (bR, _) ← arcEvalClosedBool tmpls cache 1024 eqArgs[2]!
        let isPos := bL == bR
        let pfProp :=
          if bR then
            if bL then pfL else mkApp2 (mkConst ``arc_not_eq_true_of_eq_false) eqArgs[1]! pfL
          else
            if !bL then pfL else mkApp2 (mkConst ``arc_not_eq_false_of_eq_true) eqArgs[1]! pfL
        let next := mkAppN (mkApp2 args[2]! (toExpr isPos) pfProp) (args.extract 4 args.size)
        return ← arcEvalDataWithKernelCbv tmpls cache (fuel + 1) next
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← arcEvalDataWithKernelCbv tmpls cache fuel args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

elab "arc_prove_lowered" : tactic => withMainContext do
  let goalType ← whnfR (← instantiateMVars (← getMainTarget))
  if !goalType.isAppOfArity ``LLBC.AstFunLowered 5 then
    throwError "arc_prove_lowered: expected `AstFunLowered krate ptrSize bundle fd pf`, got:\n{goalType}"
  let args := goalType.getAppArgs
  let krate ← arcReduceCertInput args[0]!
  let ptrSize ← arcReduceCertInput args[1]!
  let bundle ← arcReduceCertInput args[2]!
  let fd ← arcReduceCertInput args[3]!
  let pf ← arcReduceCertInput args[4]!
  let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunCert?)
    #[krate, ptrSize, bundle, fd, pf, mkNatLit 1024]
  let tmpls ← arcBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  let optCertExpr ← arcEvalDataWithKernelCbv tmpls cache 2048 synthExpr
  if !optCertExpr.isAppOfArity ``Option.some 2 then
    throwError "arc_prove_lowered: `buildAstFunCert?` did not reduce to `some cert`:\n{optCertExpr}"
  let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
  evalTactic (← `(tactic| exact LLBC.checkAstFunLowers_sound (cert := $certStx) (by arc_kernel_cbv)))

elab "arc_prove_inst" : tactic => withMainContext do
  let goalType ← whnfR (← instantiateMVars (← getMainTarget))
  let args := goalType.getAppArgs
  let tmpls ← arcBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  if goalType.isAppOfArity ``LLBC.AstFunInst 8 then
    let T ← arcReduceCertInput args[0]!
    let instT ← arcReduceCertInput args[1]!
    let bundle ← arcReduceCertInput args[2]!
    let prog ← arcReduceCertInput args[3]!
    let tbl ← arcReduceCertInput args[4]!
    let pf ← arcReduceCertInput args[5]!
    let env ← arcReduceMonoEnv args[6]!
    let mfn ← arcReduceCertInput args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let optCertExpr ← arcEvalDataWithKernelCbv tmpls cache 2048 synthExpr
    if !optCertExpr.isAppOfArity ``Option.some 2 then
      throwError "arc_prove_inst: `buildAstFunInstCert?` did not reduce to `some cert`:\n{optCertExpr}"
    let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
    evalTactic (← `(tactic| exact LLBC.checkAstFunInst_sound _ (cert := $certStx) (by arc_kernel_cbv)))
  else if goalType.isAppOfArity ``LLBC.Poly.StandardFunInst 8 then
    let T ← arcReduceCertInput args[0]!
    let instT ← arcReduceCertInput args[1]!
    let bundle ← arcReduceCertInput args[2]!
    let prog ← arcReduceCertInput args[3]!
    let tbl ← arcReduceCertInput args[4]!
    let pf ← arcReduceCertInput args[5]!
    let env ← arcReduceMonoEnv args[6]!
    let mfn ← arcReduceCertInput args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildStandardFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let optCertExpr ← arcEvalDataWithKernelCbv tmpls cache 2048 synthExpr
    if !optCertExpr.isAppOfArity ``Option.some 2 then
      throwError "arc_prove_inst: `buildStandardFunInstCert?` did not reduce to `some cert`:\n{optCertExpr}"
    let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
    evalTactic (← `(tactic| exact LLBC.checkStandardFunInst_sound _ (cert := $certStx) (by arc_kernel_cbv)))
  else
    throwError "arc_prove_inst: expected `AstFunInst ...` or `StandardFunInst ...`, got:\n{goalType}"

macro "arc_mk_ctx "
    κ:term:max tbl:term:max krate:term:max ptrSize:term:max fd:term:max pf:term:max mfn:term:max : tactic =>
  `(tactic| (
    refine AstFunCtx.mk $κ $tbl $krate $ptrSize $fd
      (($fd).body.getD { argCount := 0, locals := [], body := { statements := [] } }) $pf $mfn ?_ ?_ ?_ ?_
    · exact arc_widePtrWf
    · exact arc_body_eq_some_getD _ (by arc_kernel_cbv)
    · arc_prove_lowered
    · arc_prove_inst))

macro "arc_let_ctx " id:ident " := "
    κ:term:max tbl:term:max krate:term:max ptrSize:term:max fd:term:max pf:term:max mfn:term:max : tactic =>
  `(tactic| let $id : AstFunCtx _ _ _ _ := by arc_mk_ctx $κ $tbl $krate $ptrSize $fd $pf $mfn)

end ArcCertTactics

end LLBC.Showcases.UnsafeCellAndArcImported
