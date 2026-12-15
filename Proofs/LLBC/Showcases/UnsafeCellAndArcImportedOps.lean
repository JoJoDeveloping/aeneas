/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedShims

/-!
# Showcase #4 (`UnsafeCellAndArcImported`): `MyArc<u64>` Operations Structured LLBC AST Proofs

Companion module to `UnsafeCellAndArcImportedShims.lean` and `UnsafeCellAndArcImported.lean`
verifying **100% on the structured LLBC AST** (`LAstWP` / `AstTactics`, zero raw CFG block-ID
stepping on user Rust functions):
- `myArcNewU64_lfn_spec` (`FD[8]`, `MyArc<u64>::new`)
- `myArcCloneU64_lfn_spec` (`FD[9]`, `MyArc<u64>::clone_arc`)
- `myArcDropU64_lfn_spec` (`FD[11]`, `MyArc<u64>::drop_arc`, including `Loop` + `Switch` + `Drop`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArcImported

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

/-! ## Section 2: Structured LLBC AST Lowering Helpers & Reusable `LAstWP` Steppers -/

attribute [local simp] arcRemoveLocal arcLocalEq mkName

section OpsKernelRfl
open Lean Meta Elab Tactic

elab "ops_kernel_rfl" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if Bool.or (!goal.isAppOfArity ``Eq 3) (Bool.or goal.hasExprMVar goal.hasFVar) then
    throwError "ops_kernel_rfl: not a closed equality"
  let args := goal.getAppArgs
  let env ← getEnv
  match Lean.Kernel.isDefEq env {} args[1]! args[2]! with
  | .ok true =>
    let u := goal.getAppFn.constLevels![0]!
    closeMainGoal `ops_kernel_rfl (mkApp2 (mkConst ``Eq.refl [u]) args[0]! args[1]!)
  | _ => throwError "ops_kernel_rfl: not kernel defEq"

end OpsKernelRfl

noncomputable section MyArcAstHelpers

def arcOpsTbl : MonoTables :=
  { arcProgTbl with
    fnOfKey := fun k =>
      if k.funId == 17 then some atomicNewName else if k.funId == 18 then some boxNewInnerName
      else if k.funId == 19 then some boxIntoRawInnerName else if k.funId == 20 then some fetchAddName
      else if k.funId == 21 then some fetchSubName else if k.funId == 22 then some fenceName
      else if k.funId == 23 then some boxFromRawInnerName else if k.funId == 48 then some boxDropGlueInnerName
      else arcProgTbl.fnOfKey k }

private def opsTraitRefHeadFilter (tr : MiniRust.LLBC.TraitRef) (d : PolyTraitRefDef) : Bool :=
  match tr.kind, d with
  | .TraitImpl iref, .TraitImpl pid ptid _ _ _ => iref.id == pid && tr.traitDeclId == ptid
  | .TraitImpl _, _ => false
  | .Clause v, .Clause d0 i0 ptid => v.depth == d0 && v.id == i0 && tr.traitDeclId == ptid
  | .Clause _, _ => false
  | .BuiltinOrAuto isNoop _ _ _, .BuiltinOrAuto ptid pisNoop _ _ _ _ => tr.traitDeclId == ptid && isNoop == pisNoop
  | .BuiltinOrAuto .., _ => false
  | _, _ => true

private theorem opsTraitRefHeadFilter_of_lowers {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tr : MiniRust.LLBC.TraitRef} {trId : TraitRefId} {d : PolyTraitRefDef}
    (hlow : checkTraitRefLowers krate 8 bundle tr trId = true) (hget : bundle.traitRefs[trId]? = some d) :
    opsTraitRefHeadFilter tr d = true := by
  dsimp only [checkTraitRefLowers] at hlow; rw [checkTraitRefLowersAux.eq_def] at hlow; dsimp only at hlow; rw [hget] at hlow
  cases htk : tr.kind <;> rw [htk] at hlow <;> cases d <;> simp_all [opsTraitRefHeadFilter]

private theorem polyTypesScanLoop_at_local (p : Nat → PolyTyDef → Bool) :
    ∀ (ds : List PolyTyDef) (base i : Nat) (d : PolyTyDef),
      polyTypesScanLoop p base ds = true → ds[i]? = some d → p (base + i) d = true
  | [], _, _, _, _, hg => by simp at hg
  | _ :: _, base, 0, d, hl, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
    rw [Nat.add_zero]; simp only [polyTypesScanLoop, Bool.and_eq_true] at hl; exact hl.1
  | _ :: tl, base, j + 1, d, hl, hg => by
    simp only [polyTypesScanLoop, Bool.and_eq_true] at hl
    have h := polyTypesScanLoop_at_local p tl (base + 1) j d hl.2 (by simpa using hg)
    rwa [show base + 1 + j = base + (j + 1) from by omega] at h

def checkPolyTyUnique (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (ty : MiniRust.LLBC.Ty) (expectedPt : PolyTyId) : Bool :=
  polyTypesScanLoop (fun idx d =>
    if polyTyHeadFilter ty d then if checkTyLowers krate 8 bundle ty idx then idx == expectedPt else true else true)
    0 bundle.polyTypes.toList

theorem polyTy_eq_of_unique {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {expectedPt pt : PolyTyId}
    (hchk : checkPolyTyUnique krate bundle ty expectedPt = true) (hlow : checkTyLowers krate 8 bundle ty pt = true) :
    pt = expectedPt := by
  cases hget : bundle.polyTypes[pt]? with
  | none => have h' := hlow; dsimp only [checkTyLowers] at h'; rw [checkTyLowersAux.eq_def] at h'; simp [hget] at h'
  | some d =>
    have hgetL : bundle.polyTypes.toList[pt]? = some d := by rw [Array.getElem?_toList]; exact hget
    have hp := polyTypesScanLoop_at_local _ bundle.polyTypes.toList 0 pt d hchk hgetL
    rw [Nat.zero_add, polyTyHeadFilter_of_tyLowers hlow hget, hlow] at hp
    simpa [beq_iff_eq] using hp

def traitRefsScanLoop (p : Nat → PolyTraitRefDef → Bool) : Nat → List PolyTraitRefDef → Bool
  | _, [] => true
  | idx, d :: ds => if p idx d then traitRefsScanLoop p (idx + 1) ds else false

theorem traitRefsScanLoop_at (p : Nat → PolyTraitRefDef → Bool) :
    ∀ (ds : List PolyTraitRefDef) (base i : Nat) (d : PolyTraitRefDef),
      traitRefsScanLoop p base ds = true → ds[i]? = some d → p (base + i) d = true
  | [], _, _, _, _, hg => by simp at hg
  | hd :: tl, base, 0, d, hl, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
    rw [Nat.add_zero]; unfold traitRefsScanLoop at hl; split at hl; { assumption }; { cases hl }
  | _ :: tl, base, j + 1, d, hl, hg => by
    unfold traitRefsScanLoop at hl; split at hl
    · have h := traitRefsScanLoop_at p tl (base + 1) j d hl (by simpa using hg)
      rwa [show base + 1 + j = base + (j + 1) from by omega] at h
    · cases hl

def checkTraitRefUnique (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (tr : MiniRust.LLBC.TraitRef) (expectedId : TraitRefId) : Bool :=
  traitRefsScanLoop (fun idx d =>
    if opsTraitRefHeadFilter tr d then if checkTraitRefLowers krate 8 bundle tr idx then idx == expectedId else true else true)
    0 bundle.traitRefs.toList

theorem traitRef_eq_of_unique {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tr : MiniRust.LLBC.TraitRef} {expectedId trId : TraitRefId}
    (hchk : checkTraitRefUnique krate bundle tr expectedId = true) (hlow : checkTraitRefLowers krate 8 bundle tr trId = true) :
    trId = expectedId := by
  cases hget : bundle.traitRefs[trId]? with
  | none => have h' := hlow; dsimp only [checkTraitRefLowers] at h'; rw [checkTraitRefLowersAux.eq_def] at h'; simp [hget] at h'
  | some d =>
    have hgetL : bundle.traitRefs.toList[trId]? = some d := by rw [Array.getElem?_toList]; exact hget
    have hp := traitRefsScanLoop_at _ bundle.traitRefs.toList 0 trId d hchk hgetL
    rw [Nat.zero_add, opsTraitRefHeadFilter_of_lowers hlow hget, hlow] at hp
    simpa [beq_iff_eq] using hp

def checkTyListUnique (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle) :
    List MiniRust.LLBC.Ty → List PolyTyId → Bool
  | [], [] => true
  | t :: ts, pt :: pts => checkPolyTyUnique krate bundle t pt && checkTyListUnique krate bundle ts pts
  | _, _ => false

private theorem tyList_eq_of_unique {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} :
    ∀ {ts : List MiniRust.LLBC.Ty} {expPts pts : List PolyTyId},
      checkTyListUnique krate bundle ts expPts = true → checkTyListLowersAux krate 8 bundle ts pts 64 = true → pts = expPts
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => by cases h
  | [], _ :: _, _, hc, _ => by cases hc
  | _ :: _, [], _, hc, _ => by cases hc
  | _ :: _, _ :: _, [], _, h => by cases h
  | t :: ts, ep :: eps, p :: ps, hc, hl => by
    have hc' : (checkPolyTyUnique krate bundle t ep && checkTyListUnique krate bundle ts eps) = true := hc
    have hl' : (checkTyLowersAux krate 8 bundle t p 64 && checkTyListLowersAux krate 8 bundle ts ps 64) = true := hl
    simp only [Bool.and_eq_true] at hc' hl'
    rw [polyTy_eq_of_unique hc'.1 hl'.1, tyList_eq_of_unique hc'.2 hl'.2]

def checkTraitRefListUnique (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle) :
    List MiniRust.LLBC.TraitRef → List TraitRefId → Bool
  | [], [] => true
  | tr :: trs, id0 :: ids => checkTraitRefUnique krate bundle tr id0 && checkTraitRefListUnique krate bundle trs ids
  | _, _ => false

private theorem traitRefList_eq_of_unique {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} :
    ∀ {trs : List MiniRust.LLBC.TraitRef} {expIds ids : List TraitRefId},
      checkTraitRefListUnique krate bundle trs expIds = true → checkTraitRefListLowersAux krate 8 bundle trs ids 64 = true → ids = expIds
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => by cases h
  | [], _ :: _, _, hc, _ => by cases hc
  | _ :: _, [], _, hc, _ => by cases hc
  | _ :: _, _ :: _, [], _, h => by cases h
  | tr :: trs, eid :: eids, i0 :: is0, hc, hl => by
    have hc' : (checkTraitRefUnique krate bundle tr eid && checkTraitRefListUnique krate bundle trs eids) = true := hc
    have hl' : (checkTraitRefLowersAux krate 8 bundle tr i0 64 && checkTraitRefListLowersAux krate 8 bundle trs is0 64) = true := hl
    simp only [Bool.and_eq_true] at hc' hl'
    rw [traitRef_eq_of_unique hc'.1 hl'.1, traitRefList_eq_of_unique hc'.2 hl'.2]

def checkUniqueFunDropNeedsDrop (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (fp : MiniRust.LLBC.FnPtr) (fref0 : PolyFunRef) (expected : Bool) : Bool :=
  match fp.kind with
  | .Fun fid =>
    (fid == fref0.funId) && fp.generics.constGenerics.isEmpty && fref0.constArgs.isEmpty &&
    checkTyListUnique krate bundle fp.generics.types fref0.typeArgs &&
    checkTraitRefListUnique krate bundle fp.generics.traitRefs fref0.traitRefs &&
    match resolveCalleeFull? X86_64 bundle env (.Fun fref0) with
    | .ok rc => match dropCalleeNeedsDropTotal? X86_64 bundle env (.Fun fref0) rc with | .ok b => b == expected | .error _ => false
    | .error _ => true
  | _ => false

theorem dropCalleeNeedsDrop_of_uniqueFun {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {fp : MiniRust.LLBC.FnPtr} {fref0 : PolyFunRef} {expected : Bool}
    (hchk : checkUniqueFunDropNeedsDrop krate bundle env fp fref0 expected = true) :
    ∀ callee rc, FnPtrLowers krate 8 bundle fp callee → resolveCalleeFull? X86_64 bundle env callee = .ok rc →
      dropCalleeNeedsDropTotal? X86_64 bundle env callee rc = .ok expected := by
  intro callee rc hfp hres
  unfold checkUniqueFunDropNeedsDrop at hchk
  cases hk : fp.kind with
  | Trait _ _ => rw [hk] at hchk; cases hchk
  | Builtin _ => rw [hk] at hchk; cases hchk
  | Fun fid =>
    rw [hk] at hchk; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hfid, hcg⟩, hfc0⟩, htyU⟩, htrU⟩, hnd⟩
    dsimp only [FnPtrLowers, checkFnPtrLowers] at hfp; rw [hk] at hfp
    cases callee with
    | Fun fr =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hfp
      rcases hfp with ⟨⟨⟨hfid', hts⟩, hcs⟩, htrs⟩; rw [hcg] at hcs
      have hc_nil : fr.constArgs = [] := by cases hfc : fr.constArgs with | nil => rfl | cons _ _ => rw [hfc] at hcs; cases hcs
      have hfr_eq : fr = fref0 := by
        rcases fr with ⟨f1, t1, c1, r1⟩; rcases fref0 with ⟨f2, t2, c2, r2⟩
        dsimp only at *
        rw [hfid'.symm.trans hfid, hc_nil.trans hfc0.symm, tyList_eq_of_unique htyU hts, traitRefList_eq_of_unique htrU htrs]
      subst hfr_eq; rw [hres] at hnd; dsimp only at hnd
      cases hd : dropCalleeNeedsDropTotal? X86_64 bundle env (.Fun fr) rc with
      | error _ => rw [hd] at hnd; cases hnd
      | ok b => rw [hd] at hnd; simp only [beq_iff_eq] at hnd; rw [hnd]
    | _ => cases hfp

private theorem resolveCalleeFull_fun {bundle : PolyBundle} {env : MonoEnv}
    {fref : PolyFunRef} {rc : ResolvedCallee} (h : resolveCalleeFull? X86_64 bundle env (.Fun fref) = .ok rc) :
    ∃ key : MonoKey, rc = .mono key ∧ key.funId = fref.funId := by
  unfold resolveCalleeFull? at h; dsimp only [Bind.bind, Except.bind, Functor.map, Except.map] at h
  cases h1 : fref.typeArgs.mapM (resolvePoly? X86_64 bundle env · true) with
  | error _ => rw [h1] at h; cases h
  | ok _ =>
    rw [h1] at h; dsimp only at h
    cases h2 : fref.constArgs.mapM (resolveConstInt? X86_64 bundle env) with
    | error _ => rw [h2] at h; cases h
    | ok _ =>
      rw [h2] at h; dsimp only at h
      cases h3 : resolveTraitRefsWithParents? X86_64 bundle env fref.traitRefs with
      | error _ => rw [h3] at h; cases h
      | ok p => rw [h3] at h; rcases p with ⟨_, _⟩; dsimp only [Pure.pure, Except.pure] at h; exact ⟨_, (Except.ok.inj h).symm, rfl⟩

private theorem fnPtrLowers_fun {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {fp : MiniRust.LLBC.FnPtr} {fid : Nat} {callee : PolyCallee}
    (hk : fp.kind = .Fun fid) (hfp : FnPtrLowers krate 8 bundle fp callee) :
    ∃ fref, callee = .Fun fref ∧ fref.funId = fid := by
  dsimp only [FnPtrLowers, checkFnPtrLowers] at hfp; rw [hk] at hfp
  cases callee with
  | Fun fref => simp only [Bool.and_eq_true, beq_iff_eq] at hfp; exact ⟨fref, rfl, hfp.1.1.1.symm⟩
  | _ => cases hfp

private theorem ops_mkMyArcU64InstCtx_monoEnv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64) :
    (mkMyArcU64InstCtx (GF := GF) pc).monoEnv = myArcU64Env := rfl

macro "ops_fast" : tactic =>
  `(tactic| first
    | done
    | arc_fast_rfl
    | ops_kernel_rfl
    | (try dsimp +zetaDelta only [AstFunCtx.krate, AstFunCtx.ptrSize, AstFunCtx.tbl, AstFunCtx.mfn, AstFunCtx.sb,
         AstFunCtx.pf, AstFunCtx.fd, AstFunCtx.κ, ProgCtx.bundle, ProgCtx.env, GlobalEnv.prog,
         ops_mkMyArcU64InstCtx_monoEnv, InstCtx.monoEnv, InstCtx.tyArgs, InstCtx.constArgs, InstCtx.traitArgs,
         mkMyArcU64InstCtx, semTyInterp_u64_arc, SemTyInterp.resolvedTy, TraitClauseSpec.ofRef,
         TraitClauseSpec.noopDestruct, TraitClauseSpec.resolvedRef, List.map]
       first | done | arc_fast_rfl | ops_kernel_rfl | decide +kernel | arc_kernel_cbv))

theorem arc_callee_eq_of_funId {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv} {fp : MiniRust.LLBC.FnPtr}
    {fid : Nat} {fnName : FnName} {callee : PolyCallee} (expectedFnName : FnName)
    (hfp : FnPtrLowers krate 8 bundle fp callee)
    (hci : CalleeInst X86_64 bundle prog tbl env callee (some fnName))
    (hk : fp.kind = .Fun fid := by rfl)
    (htbl : ∀ k : MonoKey, k.funId = fid → tbl.fnOfKey k = some expectedFnName := by
      intro k hk0; dsimp +zetaDelta only [AstFunCtx.tbl, arcOpsTbl]
      simp only [hk0, beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]) :
    fnName = expectedFnName := by
  obtain ⟨fref, rfl, hfid⟩ := fnPtrLowers_fun hk hfp
  cases hci with
  | mono key _ _ hres hfn _ =>
    obtain ⟨_, hrc, hkid⟩ := resolveCalleeFull_fun hres
    cases ResolvedCallee.mono.inj hrc
    rw [htbl key (hkid.trans hfid)] at hfn; exact (Option.some.inj hfn).symm
  | dynDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres _ _ =>
    obtain ⟨_, hrc, _⟩ := resolveCalleeFull_fun hres; cases hrc
  | builtinCopyClone _ _ _ _ hres _ _ _ =>
    obtain ⟨_, hrc, _⟩ := resolveCalleeFull_fun hres; cases hrc
  | staticGlobalGetter _ _ _ _ _ hres _ _ _ _ =>
    obtain ⟨_, hrc, _⟩ := resolveCalleeFull_fun hres; cases hrc
  | staticInitAddr _ _ _ hres _ _ _ =>
    obtain ⟨_, hrc, _⟩ := resolveCalleeFull_fun hres; cases hrc

theorem arc_boxInnerU64_tyHasSafePtr : tyHasSafePtr arcBoxInnerU64Ty = true := by
  rw [arcBoxInnerU64_eq, tyHasSafePtr.eq_def]

theorem arc_boxInnerU64_hasSafePtrs : arcBoxInnerU64Ty.hasNoSafePtrs = false := by
  rw [arcBoxInnerU64_eq, MiniRust.Ty.hasNoSafePtrs.eq_def]; rfl

theorem arc_constLowers_bool {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {b : Bool} {cty : MiniRust.LLBC.Ty} {pc : PolyConst}
    (h : ConstLowers krate 8 bundle { kind := .Bool b, ty := cty } pc) :
    pc = .Bool b := by
  dsimp only [ConstLowers, checkConstLowers] at h
  rw [checkConstLowersAux.eq_def] at h; dsimp only at h
  cases pc with
  | Bool b2 => simp only [beq_iff_eq] at h; rw [← h]
  | _ => cases h

theorem arc_opLowers_constBool {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {b : Bool} {cty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hop : OperandLowers krate 8 bundle (.Const { kind := .Bool b, ty := cty }) mOp) :
    ∃ pt, mOp = .Constant (.Bool b) pt ∧ TyLowers krate 8 bundle cty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop; dsimp only at hop
  rw [checkConstOperandLowers.eq_def] at hop
  cases mOp with
  | Constant pc pt =>
    dsimp only at hop; simp only [Bool.and_eq_true] at hop
    exact ⟨pt, congrArg (PolyValueExpr.Constant · pt) (arc_constLowers_bool hop.1), hop.2⟩
  | _ => dsimp only at hop; cases hop

theorem arc_valueInst_constBool {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {b : Bool} {pt : PolyTyId} {mmV : ValueExpr}
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Constant (.Bool b) pt) mmV) :
    mmV = .Constant (.Bool b) .Bool := by
  cases h
  next _ _ hci => cases hci; rfl

theorem arc_rvalueLowers_adt2 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ref : MiniRust.LLBC.TypeDeclRef} {op0 op1 : MiniRust.LLBC.Operand}
    {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hnn : isNonNullRef krate ref = false)
    (hbox : (isLoweredBoxTy krate dty || isDynMetadataTy krate dty) = false)
    (hrl : RvalueLowers krate 8 bundle (.Aggregate (.Adt ref none none) [op0, op1]) dty mR) :
    ∃ mop0 mop1 pt, mR = .Tuple [mop0, mop1] pt ∧
      OperandLowers krate 8 bundle op0 mop0 ∧
      OperandLowers krate 8 bundle op1 mop1 ∧
      TyLowers krate 8 bundle dty pt := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | Tuple elems pt =>
    dsimp only at hrl; rw [hnn, hbox] at hrl
    simp only [Bool.false_eq_true, ↓reduceIte] at hrl
    rcases elems with _ | ⟨mop0, _ | ⟨mop1, _ | _⟩⟩ <;> simp [checkOperandListLowers] at hrl
    exact ⟨mop0, mop1, pt, rfl, hrl.2.1, hrl.2.2, hrl.1⟩
  | _ => rw [hnn, hbox] at hrl; simp at hrl

theorem arc_rvalueLowers_enumUnit {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ref : MiniRust.LLBC.TypeDeclRef} {vid : Nat}
    {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle (.Aggregate (.Adt ref (some vid) none) []) dty mR) :
    ∃ pt, mR = .Variant ref.id vid (.Tuple [] pt) pt ∧ TyLowers krate 8 bundle dty pt := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | Variant adtId mvid data tyId2 =>
    cases data with
    | Tuple vals tyId1 =>
      dsimp only at hrl
      simp only [Bool.and_eq_true, beq_iff_eq] at hrl
      rcases hrl with ⟨⟨⟨⟨hadt, hvid⟩, hty12⟩, hlow⟩, hvals⟩
      cases vals <;> simp [checkOperandListLowers] at hvals
      subst hadt hvid hty12
      exact ⟨tyId1, rfl, hlow⟩
    | _ => dsimp only at hrl; cases hrl
  | _ => dsimp only at hrl; cases hrl

theorem arc_placeLowers_fieldAdtLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {sty ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hpl : PlaceLowers krate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } (.Field none idx), ty := ty } mp) :
    mp = .Field (.Local n) idx := by
  obtain ⟨sub, rfl, hsub⟩ := arc_placeLowersAux_fieldNone hspec hpl
  rw [arc_placeLowersAux_local hsub]

theorem arc_opLowers_copyFieldAdtLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {sty ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hnone : packedSubsliceInfoAny? krate
      { kind := .Projection { kind := .Local n, ty := sty } (.Field none idx), ty := ty } = none)
    (hop : OperandLowers krate 8 bundle
      (.Copy { kind := .Projection { kind := .Local n, ty := sty } (.Field none idx), ty := ty }) mOp) :
    mOp = .Load (.Field (.Local n) idx) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop
  dsimp only at hop; rw [hnone] at hop; dsimp only at hop
  cases mOp with
  | Load mp =>
    obtain ⟨sub, rfl, hsub⟩ := arc_placeLowersAux_fieldNone hspec hop
    rw [arc_placeLowersAux_local hsub]
  | _ => cases hop

theorem arc_rvalueLowers_binOpEqMoveConstInt {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src : Nat} {it : MiniRust.LLBC.IntegerTy} {v : Int} {cty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle
      (.BinaryOp .Eq (.Move { kind := .Local src, ty := .Scalar (.Integer it) })
        (.Const { kind := .Integer { value := v, ty := it }, ty := .Scalar (.Integer it) })) dty mR) :
    ∃ pt, mR = .BinOp (.Rel .Eq) (.Load (.Local src)) (.Constant (.Int v (integerTyToMini 8 it)) pt) ∧
      (TyLowers krate 8 bundle cty pt ∨
       TyLowers krate 8 bundle (.Scalar (.Integer it)) pt) := by
  dsimp only [RvalueLowers, checkRvalueLowers, operandTy, unwrapPatternTy] at hrl
  cases mR with
  | BinOp pop l r =>
    dsimp only at hrl
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl
    have hpop : pop = .Rel .Eq := by
      cases pop with
      | Rel rop => cases rop <;> simp [checkBinOpKind] at hrl; rfl
      | _ => simp [checkBinOpKind] at hrl
    subst hpop
    have hl := arc_opLowers_moveLocal hrl.2.1
    obtain ⟨pt, hr, hty⟩ := arc_opLowers_constInt hrl.2.2
    subst hl hr
    exact ⟨pt, rfl, Or.inr hty⟩
  | _ => dsimp only at hrl; cases hrl

private theorem arc_finish_assign_noSafePtrs_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    (cond : Bool) (dst : Nat) (fr : StackFrame (BasicMem X86_64))
    (id_d : AllocId) (ba_d : Address) (dstTy : MiniRust.Ty) (sz : Size) (al : Align)
    (v : MrValue) (rest : List MiniRust.LLBC.Statement) (post : LAstPost X86_64 GF)
    (st_th : Thread (BasicMem X86_64))
    (hst : st_th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d dstTy sz al -∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
      ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    (if cond = true then
      live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
        ((∀ thV mmDestV, ⌜Thread.SameRuntime st_th thV ∧
              PlaceInst X86_64 pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.Local dst) mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask thV mmDestV
              (fun p' ty' => iprop(⌜p' = stackPlace id_d ba_d ∧ ty' = dstTy⌝ ∗
                live_place_pts X86_64 pc.env p' (.own 1) v ty' ∗
                (live_place_pts X86_64 pc.env p' (.own 1) v ty' -∗
                  ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
          ∀ lid lty, ⌜PolyPlaceExpr.Local dst = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')
    else live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
      ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') := by
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte]
    iintro #Hlp Hcont Hp; isplit
    · iintro %thV %mmDestV %⟨hsrV, hpiV⟩
      rw [arc_placeInst_local hpiV]
      obtain ⟨frV, hstV, hfnV, hlocV⟩ := arc_sameRuntime_frame hsrV hst
      have hcurV : thV.curFrame = .ret frV := by rw [hstV]; exact Thread.curFrame_append_singleton ..
      ihave #HlpV := (show localPlace X86_64 fr dst id_d ba_d dstTy sz al ⊢
          localPlace X86_64 frV dst id_d ba_d dstTy sz al from by unfold localPlace; rw [hfnV, hlocV]) $$ Hlp
      ihave HplV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid thV frV
        dst id_d ba_d dstTy sz al hcurV $$ HlpV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp Hcont] HplV
      iintro %p' %ty' ⟨%hp', %hty'⟩; subst hp' hty'
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp]; { iexact Hp }; iexact Hcont
    · iintro %_ %_ %_; iapply Hcont $$ Hp
  · have hcf : cond = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]; iintro _ Hcont; iexact Hcont

private theorem arc_finish_assign_safePtr_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    (cond : Bool) (dst : Nat) (fr : StackFrame (BasicMem X86_64))
    (id_d : AllocId) (ba_d : Address) (dstTy : MiniRust.Ty) (sz : Size) (al : Align)
    (v : MrValue) (D : IProp GF)
    (hderef : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v dstTy).run) @>
      langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun _ => D }})
    (hget_d : ctx.mfn.locals.get { raw := mkName dst } = some dstTy) (hsafe : tyHasSafePtr dstTy = true)
    (rest : List MiniRust.LLBC.Statement) (post : LAstPost X86_64 GF) (st_th : Thread (BasicMem X86_64))
    (hst : st_th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d dstTy sz al -∗ D -∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗ D -∗
      ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    (if cond = true then
      ∃ D', ⌜D' ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v dstTy).run) @>
          langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun _ => D' }}⌝ ∗ D' ∗
        (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗ D' -∗
          ((∀ thV mmDestV, ⌜Thread.SameRuntime st_th thV ∧
                PlaceInst X86_64 pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.Local dst) mmDestV⌝ -∗
              LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask thV mmDestV
                (fun p' ty' => iprop(⌜p' = stackPlace id_d ba_d ∧ ty' = dstTy⌝ ∗
                  live_place_pts X86_64 pc.env p' (.own 1) v ty' ∗ D' ∗
                  (live_place_pts X86_64 pc.env p' (.own 1) v ty' -∗ D' -∗
                    ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
            ∀ lid lty, ⌜PolyPlaceExpr.Local dst = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
                (!tyHasSafePtr lty) = true⌝ -∗
              ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
    else live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
      ∀ st', ⌜Thread.SameRuntime st_th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') := by
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte]; iintro #Hlp HD Hcont; iexists D
    isplitr; { ipureintro; exact hderef }; isplitl [HD]; { iexact HD }; iintro Hp HD; isplit
    · iintro %thV %mmDestV %⟨hsrV, hpiV⟩; rw [arc_placeInst_local hpiV]
      obtain ⟨frV, hstV, hfnV, hlocV⟩ := arc_sameRuntime_frame hsrV hst
      have hcurV : thV.curFrame = .ret frV := by rw [hstV]; exact Thread.curFrame_append_singleton ..
      ihave #HlpV := (show localPlace X86_64 fr dst id_d ba_d dstTy sz al ⊢
          localPlace X86_64 frV dst id_d ba_d dstTy sz al from by unfold localPlace; rw [hfnV, hlocV]) $$ Hlp
      ihave HplV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d dstTy sz al hcurV $$ HlpV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp HD Hcont] HplV
      iintro %p' %ty' ⟨%hp', %hty'⟩; subst hp' hty'
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iexact Hcont
    · iintro %lid %lty %⟨hmd, hml, hns⟩; have hlid := PolyPlaceExpr.Local.inj hmd; subst hlid
      rw [hget_d] at hml; have hlty := Option.some.inj hml; subst hlty; exfalso; rw [hsafe] at hns; cases hns
  · have hcf : cond = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]; iintro _ HD Hcont Hp; iapply Hcont $$ Hp HD

private def tyEnumVariants : MiniRust.Ty → SpecMap Int Variant
  | .Enum vs _ _ _ _ => vs
  | _ => SpecMap.empty

/-- Step `_dst := Ordering::<vid>` (`vid ∈ {0, 1, 2}`) on an uninitialized `arcOrderingTy` local. -/
theorem arc_step_assignOrdering {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst vid : Nat} {dty : MiniRust.LLBC.Ty} {ref : MiniRust.LLBC.TypeDeclRef}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Aggregate (.Adt ref (some vid) none) []) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (href : ref.id = 11)
    (hvid : vid = 0 ∨ vid = 1 ∨ vid = 2)
    (hres : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv dty arcOrderingTy = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcOrderingTy arcSz1 arcAl1 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcOrderingTy -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1)
        (.Variant (Int.ofNat vid) (.Tuple [])) arcOrderingTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d Hun_d Hcont
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  have hmD_eq : mD = .Local dst := by rw [hk, hp, hbdl] at hplD; exact arc_placeLowers_local hplD
  subst hmD_eq
  rw [hk, hp, hbdl] at hrlR; rw [hbdl, hpc] at hpiD hviR
  rw [arc_placeInst_local hpiD]
  obtain ⟨pt, hmR, hty⟩ := arc_rvalueLowers_enumUnit hrlR
  subst hmR; rw [href] at hviR
  have hr_ord := resolvePolyTy_of_tyLowers_fast hres hty
  have hdisc : variantDiscriminant? arcProgBundle 11 vid = .ok (Int.ofNat vid) := by
    rcases hvid with rfl | rfl | rfl <;> rfl
  let ordVarTy : MiniRust.Ty := .Tuple [] { «end» := { raw := 1 }, align := { log2 := 0 }, packed_align := none } none
  obtain ⟨var, hvar_get, hvar_val⟩ : ∃ var,
      arcOrderingVariants.get (Int.ofNat vid) = some var ∧
      (⊢@{IProp GF} val_valid X86_64 pc.env (.Variant (Int.ofNat vid) (.Tuple [])) arcOrderingTy) := by
    have hsome : (arcOrderingVariants.get (Int.ofNat vid)).isSome = true := by
      rcases hvid with rfl | rfl | rfl <;> ops_fast
    let var0 := (arcOrderingVariants.get (Int.ofNat vid)).get hsome
    have hvg : arcOrderingVariants.get (Int.ofNat vid) = some var0 := by
      dsimp only [var0]; rcases hvid with rfl | rfl | rfl <;> ops_fast
    have hvty : var0.ty = ordVarTy := by
      dsimp only [var0]; rcases hvid with rfl | rfl | rfl <;> ops_fast
    refine ⟨var0, hvg, ?_⟩
    rw [arcOrderingTy_eq]; unfold val_valid; dsimp only
    split
    · next hnone => rw [hvg] at hnone; cases hnone
    · next vty tagger hsome' =>
      rw [hvg] at hsome'; have hveq := Option.some.inj hsome'
      have hvty' : vty = ordVarTy := by rw [← hvty, hveq]
      rw [hvty']; unfold ordVarTy val_valid tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
  have hmmR : mmR = .Variant (Int.ofNat vid) (.Tuple [] var.ty) arcOrderingTy := by
    cases hviR with
    | variantTuple _ _ _ _ _ mEnumTy variantTy disc mElems hrE hd hv hlist =>
      change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt = .ok mEnumTy at hrE
      rw [hr_ord] at hrE; have hmE := (Except.ok.inj hrE).symm; subst hmE
      rw [hdisc] at hd; have hdeq := (Except.ok.inj hd).symm; subst hdeq
      cases hlist with
      | nil =>
        rcases hv with ⟨vs, dt, d, sz, al, var', heqE, hget', hvty⟩
        have hvs : vs = arcOrderingVariants := by
          rw [arcOrderingTy_eq] at heqE; exact (congrArg tyEnumVariants heqE).symm
        subst hvs
        rw [hvar_get] at hget'; have hveq := Option.some.inj hget'; subst hveq hvty; rfl
    | variantOther _ _ _ _ _ _ _ hne => exfalso; exact hne [] pt rfl
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d arcOrderingTy arcSz1 arcAl1 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let P_ord : IProp GF := iprop(
    localPlace X86_64 fr dst id_d ba_d arcOrderingTy arcSz1 arcAl1 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcOrderingTy ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1)
        (.Variant (Int.ofNat vid) (.Tuple [])) arcOrderingTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (lval_variant ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th
    (Int.ofNat vid) (.Tuple [] var.ty) arcOrderingTy _ P_ord)
  · iintro ⟨#Hlp_d, Hun_d, Hcont⟩
    iapply (lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th [] var.ty _ P_ord)
    · iintro ⟨#Hlp_d, Hun_d, Hcont⟩
      ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := ci.entryMask) st.th $$ []; · itrivial
      iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hnil
      iintro %vals %hvals; subst hvals
      isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ arc_ordering_wf, arc_ordering_noSafePtrs⟩)
      isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
      isplitr; · iapply hvar_val
      iapply (arc_finish_assign_noSafePtrs_local _ dst fr id_d ba_d arcOrderingTy arcSz1 arcAl1
        (.Variant (Int.ofNat vid) (.Tuple [])) rest post st.th hst) $$ Hlp_d Hcont
    · dsimp only [P_ord]; iframe Hlp_d Hun_d Hcont
  · dsimp only [P_ord]; iframe Hlp_d Hun_d Hcont

/-- Step `_dst := Use(Copy((_src).0), withRetag)` loading `ptr.widen none` from a by-value `MyArc<u64>` local. -/
theorem arc_step_copyPtrFromValMyArc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty fty : MiniRust.LLBC.Ty} {withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Use (.Copy { kind := .Projection { kind := .Local src, ty := sty } (.Field none 0), ty := fty })
          withRetag) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hspec : isSpecialSingleFieldTy arcCrate sty = false)
    (hnone : packedSubsliceInfoAny? arcCrate
      { kind := .Projection { kind := .Local src, ty := sty } (.Field none 0), ty := fty } = none)
    (hno_retag : (withRetag && !tyDefinitelyNoRetag arcCrate dty) = false)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (hpos_s : 0 < ba_s) (hal_s : arcAl8.isAligned ba_s = true)
    (hinb_s8 : SpecInt.inBounds (ba_s + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (ptr : MrThinPtr)
    (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    ⊢@{IProp GF}
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    localPlace X86_64 fr dst id_d ba_d arcRawPtrTy arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcMyArcU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRawPtrTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_s #Hlp_d #Hlp_s Hun_d Hp_s Hcont
  let maHead : TupleHeadLayout := match arcMyArcU64Ty with | .Tuple _ hd none => hd | _ => ⟨arcSz8, arcAl8, none⟩
  have hma_eq : arcMyArcU64Ty = .Tuple [(Size.ZERO, arcRawPtrTy)] maHead none := rfl
  ihave Hp_s_raw := (live_place_pts_tuple1_zero_iff pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none))
    arcRawPtrTy arcMyArcU64Ty maHead arcSz8 arcAl8 hma_eq (hpc ▸ arc_myArcU64_wf)
    arc_rawPtr_layout arc_myArcU64_layout hal_s rfl (by ops_fast)).mp $$ Hp_s
  have hinb_s : alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 ⊢@{IProp GF}
      live_place_inbounds X86_64 (stackPlace id_s ba_s) arcSz8 := by
    iintro #Hinfo
    unfold live_place_inbounds
    simp only [(by decide : ¬ (arcSz8.bytesNat = 0)), ↓reduceIte]
    iexists id_s, .Stack, ba_s, arcSz8, arcAl8
    isplitr
    · ipureintro; refine ⟨rfl, Int.le_of_eq (Int.sub_self ba_s).symm, ?_⟩
      dsimp only [stackPlace, ThinPointer.widen]; rw [Int.sub_self, Int.zero_add]; exact Int.le_refl _
    iexact Hinfo
  ihave #Hinb_s := hinb_s $$ Hinfo_s
  have hinb_s0 : SpecInt.inBounds ba_s .Unsigned (Target.ptrSize X86_64) = true :=
    arc_inBounds_u64_of_plus_pos (by ops_fast) hinb_s8 hpos_s
  have hoff0_s : placeOffset (stackPlace id_s ba_s) Size.ZERO = stackPlace id_s ba_s := by
    simp [placeOffset, stackPlace, ThinPointer.widen, Size.ZERO, Size.bytes]
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbdl] at hplD hrlR; rw [hbdl, hpc] at hpiD hviR
  rw [arc_placeLowers_local hplD] at hpiD; rw [arc_placeInst_local hpiD]
  have hmR := arc_opLowers_copyFieldAdtLocal hspec hnone (arc_rvalueLowers_use hrlR)
  subst hmR
  have hmmR : mmR = .Load (.Field (.Local ⟨mkName src⟩) 0) := by
    cases hviR with
    | load _ mp hpi =>
      cases hpi with
      | field _ _ mRoot hpiR => rw [arc_placeInst_local hpiR]; rfl
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d arcRawPtrTy arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hp_s_raw Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hld : iprop(localPlace X86_64 fr src id_s ba_s arcMyArcU64Ty arcSz8 arcAl8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.Load (.Field (.Local ⟨mkName src⟩) 0))
        (fun vr tyr => iprop(⌜vr = .Ptr (ptr.widen none) ∧ tyr = arcRawPtrTy⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ _ _ ?_
    refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ 0 _ _ ?_
    iintro ⟨#Hlp_s, Hp_sr⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
      src id_s ba_s arcMyArcU64Ty arcSz8 arcAl8 hcur $$ Hlp_s
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_sr] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    iexists [(Size.ZERO, arcRawPtrTy)], maHead, none, Size.ZERO, arcRawPtrTy,
      (.Sized arcSz8 arcAl8), arcSz8, arcSz8, arcAl8, (.own 1)
    isplitr
    · ipureintro
      exact ⟨hma_eq, by decide, by decide, rfl,
        Ty.layout_eq_ret_of_layout? X86_64 arcMyArcU64Ty (.Sized arcSz8 arcAl8) arc_myArcU64_layout,
        rfl, by change (0 : Nat) ≤ 8; decide,
        Ty.layout_eq_ret_of_layout? X86_64 arcRawPtrTy (.Sized arcSz8 arcAl8) arc_rawPtr_layout,
        by decide, by simpa [stackPlace, ThinPointer.widen, Size.ZERO, Size.bytes] using hinb_s0⟩
    isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }
    iintro _; rw [hoff0_s]
    iexists (.own 1), (.Ptr (ptr.widen none))
    isplitr; { ipureintro; exact ⟨arc_rawPtr_wf _, arc_rawPtr_noSafePtrs⟩ }
    isplitl [Hp_sr]; { iexact Hp_sr }
    iintro Hp_sr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_sr
  ihave Hld1 := Hld $$ [Hp_s_raw]; · iframe Hlp_s Hp_s_raw
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hld1
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s_raw⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_rawPtr_wf _⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr; · (unfold arcRawPtrTy val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]; isplitr; { ipureintro; exact hptr_inb0 }; isplitr; { ipureintro; trivial }; itrivial)
  simp only [rvalueNeedsRetag, hk, hno_retag, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d
  ihave Hp_s := (live_place_pts_tuple1_zero_iff pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none))
    arcRawPtrTy arcMyArcU64Ty maHead arcSz8 arcAl8 hma_eq (hpc ▸ arc_myArcU64_wf)
    arc_rawPtr_layout arc_myArcU64_layout hal_s rfl (by ops_fast)).mpr $$ Hp_s_raw
  irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s

/-- Step `_dst := Use(Copy((*_src).0), withRetag)` loading `ptr.widen none` through `&MyArc<u64>`. -/
theorem arc_step_copyPtrFromRefMyArc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty rty sty fty : MiniRust.LLBC.Ty} {withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Use (.Copy { kind := .Projection
                         { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty }
                         (.Field none 0),
                       ty := fty }) withRetag) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hspec : isSpecialSingleFieldTy arcCrate sty = false)
    (hnone : packedSubsliceInfoAny? arcCrate
      { kind := .Projection
          { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty }
          (.Field none 0),
        ty := fty } = none)
    (hres_ma : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv sty arcMyArcU64Ty = true)
    (hno_retag : (withRetag && !tyDefinitelyNoRetag arcCrate dty) = false)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (pl : MrPlace) (dq : DFrac) (hpl_meta : pl.ptr.metadata = none)
    (ptr : MrThinPtr)
    (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcRawPtrTy arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcRefShrMyArcU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRawPtrTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty -∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty -∗
      live_place_pts X86_64 pc.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hpl #Hinb_pl Hcont
  icases live_place_pts_extract_layout pc.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty $$ Hpl with
    ⟨%_, %al_pl0, ⟨%hlay_pl0, _, %hal_pl8, _⟩, Hpl⟩
  rw [arc_myArcU64_layout] at hlay_pl0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay_pl0.symm) with ⟨_, rfl⟩
  icases (live_place_pts_extract_val_valid pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty) $$ Hp_s with ⟨Hp_s, #Hv_s⟩
  ihave %hpl_inb0 := (show val_valid X86_64 pc.env (.Ptr pl.ptr) arcRefShrMyArcU64Ty ⊢
      ⌜SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ by
    rw [arcRefShrMyArcU64_eq]; unfold val_valid ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h) $$ Hv_s
  have hoff0_pl : placeOffset pl Size.ZERO = pl := by
    rcases pl with ⟨⟨tp, md⟩, alg⟩; dsimp only at hpl_meta; subst hpl_meta
    cases tp; simp [placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]
  let maHead : TupleHeadLayout := match arcMyArcU64Ty with | .Tuple _ hd none => hd | _ => ⟨arcSz8, arcAl8, none⟩
  have hma_eq : arcMyArcU64Ty = .Tuple [(Size.ZERO, arcRawPtrTy)] maHead none := rfl
  ihave Hpl_raw_pts := (live_place_pts_tuple1_zero_iff pc.env pl dq (.Ptr (ptr.widen none))
    arcRawPtrTy arcMyArcU64Ty maHead arcSz8 arcAl8 hma_eq (hpc ▸ arc_myArcU64_wf)
    arc_rawPtr_layout arc_myArcU64_layout hal_pl8 hpl_meta (by ops_fast)).mp $$ Hpl
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbdl] at hplD hrlR; rw [hbdl, hpc] at hpiD hviR
  rw [arc_placeLowers_local hplD] at hpiD; rw [arc_placeInst_local hpiD]
  obtain ⟨pt_ma, hmR, hty_ma⟩ := arc_opLowers_copyFieldAdtDerefLocal hspec hnone (arc_rvalueLowers_use hrlR)
  subst hmR
  have hr_ma := resolvePolyTy_of_tyLowers_fast hres_ma hty_ma
  have hmmR : mmR = .Load (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) arcMyArcU64Ty) 0) := by
    cases hviR with
    | load _ mp hpi =>
      cases hpi with
      | field _ _ mRoot hpiR =>
        cases hpiR with
        | deref _ _ mOp mTy hviO hrT =>
          change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt_ma = .ok mTy at hrT
          rw [hr_ma] at hrT; have hmTy := (Except.ok.inj hrT).symm; subst hmTy
          rw [arc_valueInst_loadLocal hviO]; rfl
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d arcRawPtrTy arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hp_s Hpl_raw_pts Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hld_f0 : iprop(
      localPlace X86_64 fr src id_s ba_s arcRefShrMyArcU64Ty arcSz8 arcAl8 ∗
      live_place_inbounds X86_64 pl arcSz8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty ∗
      live_place_pts X86_64 pc.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.Load (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) arcMyArcU64Ty) 0))
        (fun vr tyr => iprop(⌜vr = .Ptr (ptr.widen none) ∧ tyr = arcRawPtrTy⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty ∗
          live_place_pts X86_64 pc.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ _ _ ?_
    refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ 0 _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ arcMyArcU64Ty _ _ ?_
    iintro ⟨#Hlp_s, #Hinb_pl, Hp_s, Hpl_r⟩
    have hd_ma : iprop(live_place_pts X86_64 pc.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy ∗ live_place_inbounds X86_64 pl arcSz8) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyArcU64Ty).run) @>
          langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts X86_64 pc.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy ∗ live_place_inbounds X86_64 pl arcSz8) }} := by
      rw [arcRefShrMyArcU64_eq]
      exact live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy
        (.Ref .Immutable arcMyArcU64Pointee) arcMyArcU64Pointee arcSz8 arcAl8 rfl
        (by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl) arc_rawPtr_layout
    ihave Hld1 := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      arcRefShrMyArcU64Ty arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) _ hcur (hpc ▸ arc_refShrMyArcU64_wf) hd_ma $$ Hlp_s Hp_s [Hpl_r]
    · iframe Hpl_r Hinb_pl
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld1
    iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp_s, Hpl_r, _⟩; subst hv1 ht1
    iexists (.Ref .Immutable arcMyArcU64Pointee), arcMyArcU64Pointee, pl, dq, (.Ptr (ptr.widen none)), arcRawPtrTy,
      arcSz8, arcAl8, (.Sized arcSz8 arcAl8), arcAl8
    isplitr
    · ipureintro
      exact ⟨rfl, arcRefShrMyArcU64_eq, rfl, by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl,
        by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl, arc_rawPtr_layout,
        Ty.layout_eq_ret_of_layout? X86_64 arcMyArcU64Ty (.Sized arcSz8 arcAl8) arc_myArcU64_layout,
        by rw [hpl_meta]; rfl, hal_pl8⟩
    isplitl [Hpl_r]; · iexact Hpl_r
    isplitr; · iexact Hinb_pl
    iintro Hpl_r
    iexists [(Size.ZERO, arcRawPtrTy)], maHead, none, Size.ZERO, arcRawPtrTy,
      (.Sized arcSz8 arcAl8), arcSz8, arcSz8, arcAl8, (.own 1)
    isplitr
    · ipureintro
      exact ⟨hma_eq, by decide, by decide, rfl,
        Ty.layout_eq_ret_of_layout? X86_64 arcMyArcU64Ty (.Sized arcSz8 arcAl8) arc_myArcU64_layout,
        by rw [hpl_meta]; rfl, by change (0 : Nat) ≤ 8; decide,
        Ty.layout_eq_ret_of_layout? X86_64 arcRawPtrTy (.Sized arcSz8 arcAl8) arc_rawPtr_layout,
        by decide, by simpa [Size.ZERO, Size.bytes] using hpl_inb0⟩
    isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }
    iintro _; rw [hoff0_pl]
    iexists dq, (.Ptr (ptr.widen none))
    isplitr; { ipureintro; exact ⟨arc_rawPtr_wf _, arc_rawPtr_noSafePtrs⟩ }
    isplitl [Hpl_r]; { iexact Hpl_r }
    iintro Hpl_r; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    iframe Hp_s Hpl_r
  ihave Hldf := Hld_f0 $$ [Hp_s Hpl_raw_pts]; · iframe Hlp_s Hinb_pl Hp_s Hpl_raw_pts
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hldf
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, Hpl_raw_pts⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_rawPtr_wf _⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr
  · iapply (show ⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr (ptr.widen none)) arcRawPtrTy from by
      unfold arcRawPtrTy val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]
      isplitr; { ipureintro; exact hptr_inb0 }; isplitr; { ipureintro; trivial }; itrivial)
  simp only [rvalueNeedsRetag, hk, hno_retag, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d
  ihave Hpl := (live_place_pts_tuple1_zero_iff pc.env pl dq (.Ptr (ptr.widen none))
    arcRawPtrTy arcMyArcU64Ty maHead arcSz8 arcAl8 hma_eq (hpc ▸ arc_myArcU64_wf)
    arc_rawPtr_layout arc_myArcU64_layout hal_pl8 hpl_meta (by ops_fast)).mpr $$ Hpl_raw_pts
  irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s Hpl

/-- Extract persistent `alloc_info aid .Heap ptr.addr arcSz16 arcAl8`, `ptr.provenance = some (aid, ())`,
    and `live_place_inbounds` for `dataPlace ptr` from `arcHandle`. -/
theorem arcHandle_extract_heap_info {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF) :
    arcHandle N env ptr arcInnerU64Layout id cap γ q v P ⊢@{IProp GF}
      |={⊤}=> arcHandle N env ptr arcInnerU64Layout id cap γ q v P ∗
        ⌜ptr.provenance = some (id, ())⌝ ∗
        alloc_info (T := X86_64) id .Heap ptr.addr arcSz16 arcAl8 ∗
        live_place_inbounds X86_64 (arcInnerU64Layout.dataPlace ptr) arcSz8 := by
  unfold arcHandle arcInv
  iintro ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩
  icases Hinv_full with ⟨%hmeta_inv, #HmaxCap, #Hinv⟩
  imod inv_acc (@CoPset.subseteq_top (↑N)) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold arcInvBody
  icases BI.later_or.mp $$ Hbody with (Hlive | Hzero)
  · have hlat_ex : ∀ {α : Sort _} (Φ : α → IProp GF),
        (▷ ∃ a : α, Φ a) ⊢@{IProp GF} |={⊤ \ ↑N}=> ∃ a : α, ▷ Φ a :=
      fun _ => BI.Entails.trans (BI.Entails.trans BI.later_exists_false fupd_intro) fupd_except0
    imod (hlat_ex _) $$ Hlive with ⟨%n, Hlive1⟩
    imod (hlat_ex _) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (hlat_ex _) $$ Hlive2 with ⟨%q_vault?, Hlive3⟩
    imod (hlat_ex _) $$ Hlive3 with ⟨%v_inv, Hlive4⟩
    icases BI.later_sep.mp $$ Hlive4 with ⟨Hcore_later, HP⟩
    imod Hcore_later with Hcore
    iunfold arcInvLiveCore at Hcore
    icases Hcore with ⟨%hcore_pure, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault⟩
    icases stackSlotTok_extract_info (T := X86_64) id .Heap ptr.addr
      arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign $$ Hslot with ⟨Hslot, #Hinfo_in⟩
    icases stackSlotTok_to_live_place_inbounds (GF := GF) id .Heap ptr.addr
      arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign $$ Hslot with ⟨Hslot, #Hinb_in⟩
    have hprov_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
        arcInnerU64Layout.innerPlace ptr := by
      cases ptr; cases hmeta_inv.1; rfl
    ihave #Hinb_data := (show live_place_inbounds X86_64
        { ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : MrThinPtr).widen none, aligned := true }
        arcInnerU64Layout.innerSize ⊢@{IProp GF}
        live_place_inbounds X86_64 (arcInnerU64Layout.dataPlace ptr) arcSz8 from by
      rw [hprov_eq]
      exact live_place_inbounds_offset (T := X86_64) (GF := GF)
        (arcInnerU64Layout.innerPlace ptr) arcInnerU64Layout.innerSize arcInnerDataOff arcSz8 arcInnerDataFit) $$ Hinb_in
    imod Hclose $$ [Hauth HcredN Hcnt Hslot Hmeta Hpad Hvault HP] with _
    · have hback : iprop(arcInvLiveCore env ptr arcInnerU64Layout id γ n q_live q_vault? v_inv ∗ P v_inv) ⊢@{IProp GF}
          ((∃ n q_live q_vault? v, arcInvLiveCore env ptr arcInnerU64Layout id γ n q_live q_vault? v ∗ P v) ∨ arcAuthZero γ) := by
        iintro H; ileft; iexists n, q_live, q_vault?, v_inv; iexact H
      iapply (BI.later_mono hback); iapply BI.later_sep.mpr; isplitr [HP]
      · iapply BI.later_intro; unfold arcInvLiveCore; isplitr; · (ipureintro; exact hcore_pure)
        iframe Hauth HcredN HvalInv Hcnt Hslot Hmeta Hpad Hvault
      · iexact HP
    imodintro
    isplitl [Hfrag Hdata]
    · isplitr [Hfrag Hdata]; { isplitr; { ipureintro; exact hmeta_inv }; iframe HmaxCap Hinv }
      iframe Hfrag Hval Hdata
    isplitr; · (ipureintro; exact hmeta_inv.1)
    isplitr; { iapply (arc_iprop_eq_entails ?_) $$ Hinfo_in; rfl }; iexact Hinb_data
  · imod Hzero with Hzero; iexfalso; iapply arcAuthZero_frag_false $$ Hzero Hfrag

/-- Step `_dst := &((*_src).0)` projecting `*mut ArcInner<u64>` to `&AtomicUsize` (`countPlace ptr`)
    under `arcHandle`, preserving `arcHandle` intact. -/
theorem arc_step_refCountFieldDerefRaw {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty rty sty fty : MiniRust.LLBC.Ty}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Projection
                  { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty }
                  (.Field none 0),
                ty := fty } .Shared) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hspec : isSpecialSingleFieldTy arcCrate sty = false)
    (hres_in : checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle ctx.κ.monoEnv true sty arcInnerU64Ty = true)
    (hres_at : checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv fty arcRefShrAtomicUsizeTy = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address)
    (id_s : AllocId) (ba_s : Address)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (dataVal : MrValue)
    (hptr_pos : 0 < ptr.addr) (hptr_al8 : arcAl8.isAligned ptr.addr = true)
    (hptr_inb16 : SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcRefShrAtomicUsizeTy arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcRawPtrTy arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRefShrAtomicUsizeTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy -∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q dataVal (fun _ => iprop(emp)) -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1)
        (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)) arcRefShrAtomicUsizeTy -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy -∗
      arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q dataVal (fun _ => iprop(emp)) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hhandle Hcont
  iapply last_fupd
  imod (arcHandle_extract_heap_info arcArcN pc.env ptr aid cap γ q dataVal (fun _ => iprop(emp))) $$ Hhandle with
    ⟨Hhandle, %hprov, #Hi_heap, #Hinb_data⟩
  imodintro
  icases arc_deref_read arcArcN pc.env ptr arcInnerU64Layout aid cap γ q dataVal (fun _ => iprop(emp)) $$ Hhandle with
    ⟨Hdata, Hrestore⟩
  let cPlace := arcInnerU64Layout.countPlace ptr
  let dPlace := arcInnerU64Layout.dataPlace ptr
  have hdPlace_eq : arcInnerU64Layout.dataPlace ptr = dPlace := rfl
  have hdTy_eq : arcInnerU64Layout.dataTy = arcU64Ty := rfl
  irevert Hdata Hrestore; rw [hdPlace_eq, hdTy_eq]; iintro Hdata Hrestore
  have hcPlace_ptr : cPlace.ptr = (arcInnerU64Layout.countPtr ptr).widen none := rfl
  have hoff_c_bounds : 0 ≤ arcInnerCountOff.bytes ∧ arcInnerCountOff.bytes + 8 ≤ 16 := by
    have hr : arcInnerCountOff.raw = 0 ∨ arcInnerCountOff.raw = 8 := by decide
    rcases hr with h | h <;> simp [Size.bytes, h]
  have hcPlace_pos : 0 < cPlace.ptr.thin_pointer.addr := by
    dsimp only [cPlace, arcInnerU64Layout, ArcInnerLayout.countPlace, ArcInnerLayout.innerPlace, placeOffset, ThinPointer.widen]
    have hge : (0 : Int) ≤ arcInnerCountOff.bytes := hoff_c_bounds.1
    exact Int.lt_of_lt_of_le hptr_pos (Int.le_add_of_nonneg_right hge)
  have hcPlace_inb8 : SpecInt.inBounds (cPlace.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true := by
    dsimp only [cPlace, arcInnerU64Layout, ArcInnerLayout.countPlace, ArcInnerLayout.innerPlace, placeOffset, ThinPointer.widen]
    exact specInt_inBounds_unsigned_le (y := ptr.addr + 16)
      (by rw [Int.add_assoc]; exact Int.le_trans (Int.le_of_lt hptr_pos) (Int.le_add_of_nonneg_right (Int.add_nonneg hoff_c_bounds.1 (by decide : (0 : Int) ≤ 8))))
      (by rw [Int.add_assoc]; exact Int.add_le_add_left hoff_c_bounds.2 ptr.addr)
      hptr_inb16
  have hcPlace_inb0 : SpecInt.inBounds cPlace.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true :=
    arc_inBounds_u64_of_plus_pos (by ops_fast) hcPlace_inb8 hcPlace_pos
  have hcPlace_nz : cPlace.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hcPlace_pos
  have hcPlace_al8 : arcAl8.isAligned cPlace.ptr.thin_pointer.addr = true := by
    dsimp only [cPlace, arcInnerU64Layout, ArcInnerLayout.countPlace, ArcInnerLayout.innerPlace, placeOffset, ThinPointer.widen]
    have hr : arcInnerCountOff.raw = 0 ∨ arcInnerCountOff.raw = 8 := by decide
    rcases hr with h0 | h8
    · simpa [Size.bytes, h0] using hptr_al8
    · simp only [Size.bytes, h8]
      exact std_align_isAligned_add arcAl8 arcAl8 ptr.addr 8 hptr_al8 (by ops_fast) (by ops_fast)
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbdl] at hplD hrlR; rw [hbdl, hpc] at hpiD hviR
  rw [arc_placeLowers_local hplD] at hpiD; rw [arc_placeInst_local hpiD]
  obtain ⟨pt_in, pt_at, hmR, hty_in, hty_at⟩ := arc_rvalueLowers_refFieldAdtDerefLocal hspec hrlR
  subst hmR
  have hr_in := resolvePolyTyAllowPo_of_tyLowers_fast hres_in hty_in
  simp only [↓reduceIte] at hr_in
  have hr_at := resolvePolyTy_of_sharedRefLowers_fast hres_at hty_at
  have hmmR : mmR = .AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) arcInnerU64Ty) 0)
      (.Ref .Immutable arcAtomicUsizePointee) := by
    cases hviR with
    | addrOf _ _ mTarget pt hpiT hrP =>
      change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt_at = .ok (.Ptr pt) at hrP
      rw [hr_at, arcRefShrAtomicUsize_eq] at hrP
      have hpt' := (MiniRust.Ty.Ptr.inj (Except.ok.inj hrP)).symm; subst hpt'
      cases hpiT with
      | field _ _ mRoot hpiR =>
        cases hpiR with
        | deref _ _ mOp mTy hviO hrS =>
          change (resolvePoly? X86_64 arcProgBundle ctx.κ.monoEnv pt_in true).map (·.ty) = .ok mTy at hrS
          rw [hr_in] at hrS; have hmTy := (Except.ok.inj hrS).symm; subst hmTy
          rw [arc_valueInst_loadLocal hviO]; rfl
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d arcRefShrAtomicUsizeTy arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hp_s Hdata Hrestore Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Haddr : iprop(
      localPlace X86_64 fr src id_s ba_s arcRawPtrTy arcSz8 arcAl8 ∗
      alloc_info (T := X86_64) aid .Heap ptr.addr arcSz16 arcAl8 ∗
      live_place_inbounds X86_64 dPlace arcSz8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
      live_place_pts X86_64 pc.env dPlace (.own q) dataVal arcU64Ty) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) arcInnerU64Ty) 0) (.Ref .Immutable arcAtomicUsizePointee))
        (fun vr tyr => iprop(⌜vr = .Ptr cPlace.ptr ∧ tyr = arcRefShrAtomicUsizeTy⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
          live_place_pts X86_64 pc.env dPlace (.own q) dataVal arcU64Ty)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _
      (.Ref .Immutable arcAtomicUsizePointee) arcAtomicUsizePointee rfl _ _ ?_
    refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ 0 _ _ ?_
    refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ arcInnerU64Ty _ _ ?_
    iintro ⟨#Hlp_s, #Hi_heap, #Hinb_data, Hp_s, Hdata⟩
    ihave Hld_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th fr src id_s ba_s arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr (ptr.widen none)) hcur (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$ Hlp_s Hp_s
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hdata] Hld_s
    iintro %vs %ts ⟨⟨%hvs, %hts⟩, Hp_s⟩; subst hvs hts
    iexists (ptr.widen none), (.Raw .None), (.Sized arcSz16 arcAl8), arcAl8
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 arcInnerU64Ty (.Sized arcSz16 arcAl8) arc_innerU64_layout, rfl⟩
    simp only [ThinPointer.widen, hptr_al8]
    have hraw_eq : arcInnerU64Ty =
        .Tuple [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none := rfl
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env dPlace (.own q) dataVal
      arcU64Ty arcSz8 arcAl8 arc_u64_layout $$ [Hdata] with ⟨%dq_al, Hpi_d, Hclose_d⟩
    · iframe Hdata Hinb_data
    have hpi_off_and_c :
        iprop(alloc_info (T := X86_64) aid .Heap ptr.addr arcSz16 arcAl8 ∗
          ptr_inbounds_alive X86_64 dPlace.ptr.thin_pointer arcSz8.bytes dq_al) ⊢@{IProp GF}
        ptr_inbounds_alive X86_64 ptr arcInnerCountOff.bytes dq_al ∗
        (ptr_inbounds_alive X86_64 ptr arcInnerCountOff.bytes dq_al -∗
          ptr_inbounds_alive X86_64 cPlace.ptr.thin_pointer arcSz8.bytes dq_al ∗
          (ptr_inbounds_alive X86_64 cPlace.ptr.thin_pointer arcSz8.bytes dq_al -∗
            ptr_inbounds_alive X86_64 dPlace.ptr.thin_pointer arcSz8.bytes dq_al)) := by
      unfold ptr_inbounds_alive
      dsimp only [dPlace, cPlace, arcInnerU64Layout, ArcInnerLayout.dataPlace, ArcInnerLayout.countPlace,
        ArcInnerLayout.innerPlace, placeOffset, ThinPointer.widen]
      simp only [arcSz8, Size.bytes, (by decide : ¬ (Int.ofNat 8 = 0)), (by decide : Int.ofNat 8 > 0), ↓reduceIte]
      iintro ⟨#Hi_heap, %id_a, %k_a, %ba_a, %sz_a, %al_a, %⟨hp1, hp2, hp3⟩, #Hi_a, Hal_a⟩
      have hid_eq : aid = id_a := by rw [hprov] at hp1; exact (Prod.mk.inj (Option.some.inj hp1)).1
      subst hid_eq
      ihave %hag := alloc_info_agree $$ Hi_a Hi_heap
      rcases hag with ⟨rfl, rfl, rfl, rfl⟩
      by_cases hcz : Int.ofNat arcInnerCountOff.raw = 0
      · simp only [hcz, ↓reduceIte, Int.add_zero]
        isplitr; · itrivial
        iintro _
        isplitl [Hal_a]
        · iexists aid, .Heap, ptr.addr, arcSz16, arcAl8
          isplitr; { ipureintro; exact ⟨hprov, by dsimp [Address]; omega, by dsimp [Address, arcSz16, Size.bytes]; omega⟩ }
          iframe Hi_heap Hal_a
        · iintro ⟨%id_b, %k_b, %ba_b, %sz_b, %al_b, %⟨hq1, _, _⟩, #Hi_b, Hal_b⟩
          have hid_b : aid = id_b := by rw [hprov] at hq1; exact (Prod.mk.inj (Option.some.inj hq1)).1
          subst hid_b
          ihave %hagb := alloc_info_agree $$ Hi_b Hi_heap
          rcases hagb with ⟨rfl, rfl, rfl, rfl⟩
          iexists aid, .Heap, ptr.addr, arcSz16, arcAl8
          isplitr; { ipureintro; exact ⟨hprov, hp2, hp3⟩ }; iframe Hi_heap Hal_b
      · have hc8 : Int.ofNat arcInnerCountOff.raw = 8 := by
          have hr : arcInnerCountOff.raw = 0 ∨ arcInnerCountOff.raw = 8 := by decide
          rcases hr with h0 | h8
          · exfalso; exact hcz (by simp [h0])
          · simp [h8]
        simp only [hc8, (by decide : ¬ ((8 : Int) = 0)), (by decide : (8 : Int) > 0), ↓reduceIte]
        isplitl [Hal_a]
        · iexists aid, .Heap, ptr.addr, arcSz16, arcAl8
          isplitr; { ipureintro; exact ⟨hprov, by dsimp [Address]; omega, by dsimp [Address, arcSz16, Size.bytes]; omega⟩ }
          iframe Hi_heap Hal_a
        · iintro ⟨%id_b, %k_b, %ba_b, %sz_b, %al_b, %⟨hq1, _, _⟩, #Hi_b, Hal_b⟩
          have hid_b : aid = id_b := by rw [hprov] at hq1; exact (Prod.mk.inj (Option.some.inj hq1)).1
          subst hid_b
          ihave %hagb := alloc_info_agree $$ Hi_b Hi_heap
          rcases hagb with ⟨rfl, rfl, rfl, rfl⟩
          isplitl [Hal_b]
          · iexists aid, .Heap, ptr.addr, arcSz16, arcAl8
            isplitr; { ipureintro; exact ⟨hprov, by dsimp [Address]; omega, by dsimp [Address, arcSz16, Size.bytes]; omega⟩ }
            iframe Hi_heap Hal_b
          · iintro ⟨%id_c, %k_c, %ba_c, %sz_c, %al_c, %⟨hr1, _, _⟩, #Hi_c, Hal_c⟩
            have hid_c : aid = id_c := by rw [hprov] at hr1; exact (Prod.mk.inj (Option.some.inj hr1)).1
            subst hid_c
            ihave %hagc := alloc_info_agree $$ Hi_c Hi_heap
            rcases hagc with ⟨rfl, rfl, rfl, rfl⟩
            iexists aid, .Heap, ptr.addr, arcSz16, arcAl8
            isplitr; { ipureintro; exact ⟨hprov, hp2, hp3⟩ }; iframe Hi_heap Hal_c
    icases hpi_off_and_c $$ [Hpi_d] with ⟨Hpi_off, Hto_c⟩; · iframe Hi_heap Hpi_d
    iexists [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)], arcInnerHeadLay, none,
      arcInnerCountOff, arcAtomicUsizeTy, (.Sized arcSz16 arcAl8), arcSz16, arcSz8, arcAl8, dq_al
    isplitr
    · ipureintro
      have hoff_inb_s : SpecInt.inBounds arcInnerCountOff.bytes .Signed (Target.ptrSize X86_64) = true := by decide
      refine ⟨hraw_eq, by decide, by decide, rfl,
        Ty.layout_eq_ret_of_layout? X86_64 arcInnerU64Ty (.Sized arcSz16 arcAl8) arc_innerU64_layout,
        rfl, by change arcInnerCountOff.raw ≤ 16; decide,
        Ty.layout_eq_ret_of_layout? X86_64 arcAtomicUsizeTy (.Sized arcSz8 arcAl8) arc_atomicUsize_layout,
        hoff_inb_s, hcPlace_inb0⟩
    isplitl [Hpi_off]; · iexact Hpi_off
    iintro Hpi_off'
    icases Hto_c $$ Hpi_off' with ⟨Hpi_c, Hback_d⟩
    iexists arcSz8, arcAl8, dq_al
    isplitr
    · ipureintro
      have hne_stk : st.th.stack ≠ [] := by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hmk_at : (PtrType.Ref .Immutable arcAtomicUsizePointee).metaKind = .None := by
        simp [PtrType.metaKind, arcAtomicUsizePointee_layout, LayoutStrategy.metaKind]
      exact ⟨hne_stk, hcPlace_inb0, by rw [hmk_at]; trivial,
        by rw [arcAtomicUsizePointee_layout]; rfl, by rw [arcAtomicUsizePointee_layout]; rfl,
        by decide, hcPlace_nz, hcPlace_al8, arcAtomicUsizePointee_inhabited⟩
    isplitl [Hpi_c]; · (iapply (arc_iprop_eq_entails ?_) $$ Hpi_c; rfl)
    iintro Hpi_c'
    ihave Hpi_d := Hback_d $$ [Hpi_c']; · (iapply (arc_iprop_eq_entails ?_) $$ Hpi_c'; rfl)
    ihave Hdata := Hclose_d $$ Hpi_d
    isplitr; · (ipureintro; exact ⟨rfl, arcRefShrAtomicUsize_eq.symm⟩)
    iframe Hp_s Hdata
  ihave Ha := Haddr $$ [Hp_s Hdata]
  · isplitr [Hp_s Hdata]; { iexact Hlp_s }; isplitr [Hp_s Hdata]; { iexact Hi_heap }
    isplitr [Hp_s Hdata]; { iapply (arc_iprop_eq_entails ?_) $$ Hinb_data; rfl }; iframe Hp_s Hdata
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hrestore Hcont] Ha
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, Hdata⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ arc_refShrAtomicUsize_wf⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr
  · rw [arcRefShrAtomicUsize_eq]; unfold val_valid ptr_valid
    have hmk_at : (PtrType.Ref .Immutable arcAtomicUsizePointee).metaKind = .None := by
      simp [PtrType.metaKind, arcAtomicUsizePointee_layout, LayoutStrategy.metaKind]
    isplitr; · (ipureintro; exact hcPlace_inb0)
    isplitr; · (ipureintro; rw [hmk_at]; trivial)
    dsimp only [PtrType.safePointee]
    iexists arcSz8, arcAl8; ipureintro
    exact ⟨by rw [arcAtomicUsizePointee_layout]; rfl, by rw [arcAtomicUsizePointee_layout]; rfl,
      by decide, hcPlace_nz, hcPlace_al8, arcAtomicUsizePointee_inhabited⟩
  simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d
  ihave Hhandle := Hrestore $$ Hdata
  irevert Hp_d; rw [hcPlace_ptr]; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s Hhandle

end MyArcAstHelpers


/-! ## Section 3: Structured LLBC AST Proofs of `MyArc::{new, clone_arc, drop_arc}<u64>` -/

noncomputable section MyArcAstProofs

/-- Reusable step for `_dst := Const(Bool b)` on an uninitialized `.Bool` local (`retag = false`). -/
private theorem arc_step_assignBool_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty cty : MiniRust.LLBC.Ty} {b withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Use (.Const { kind := .Bool b, ty := cty }) withRetag) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hno_retag : (withRetag && !tyDefinitelyNoRetag arcCrate dty) = false)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) :
    localPlace X86_64 fr dst id_d ba_d .Bool arcSz1 arcAl1 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) .Bool -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Bool b) .Bool -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp Hun Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbdl] at hpl hrl; rw [hbdl, hpc] at hpi hvi
  rw [arc_placeLowers_local hpl] at hpi; rw [arc_placeInst_local hpi]
  obtain ⟨_, hmR, _⟩ := arc_opLowers_constBool (arc_rvalueLowers_use hrl)
  subst hmR; rw [arc_valueInst_constBool hvi]
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d .Bool arcSz1 arcAl1 hcur $$ Hlp
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun Hcont] Hpl
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hcb := lval_const_bool ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := ci.entryMask) st.th b .Bool $$ []; · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun Hcont] Hcb
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_bool_wf _⟩)
  isplitl [Hun]; · (dsimp only [stackPlace]; iexact Hun)
  isplitr; · (unfold val_valid; itrivial)
  simp only [rvalueNeedsRetag, hk, hno_retag, Bool.false_eq_true, ↓reduceIte]
  iintro Hp; irevert Hp; dsimp only [stackPlace]; iintro Hp; iapply Hcont $$ Hp

/-- Reusable step for `_dst := Const(Bool b)` overwriting an initialized `.Bool` local (`retag = false`). -/
private theorem arc_step_assignBool_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {dst : Nat} {dty cty : MiniRust.LLBC.Ty} {b b_old withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := dty } (.Use (.Const { kind := .Bool b, ty := cty }) withRetag) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle) (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hbox_f : isLoweredBoxTy arcCrate dty = false) (hno_retag : (withRetag && !tyDefinitelyNoRetag arcCrate dty) = false)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) :
    localPlace X86_64 fr dst id_d ba_d .Bool arcSz1 arcAl1 -∗
    live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Bool b_old) .Bool -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Bool b) .Bool -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp Hp_old Hcont
  iapply (last_assign_noSafePtrs_live' ⟨(fun _ h => by cases h), Or.inl (by dsimp only; rw [hk]; exact hbox_f)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbdl] at hpl hrl; rw [hbdl, hpc] at hpi hvi
  rw [arc_placeLowers_local hpl] at hpi; rw [arc_placeInst_local hpi]
  obtain ⟨_, hmR, _⟩ := arc_opLowers_constBool (arc_rvalueLowers_use hrl); subst hmR; rw [arc_valueInst_constBool hvi]
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d .Bool arcSz1 arcAl1 hcur $$ Hlp
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_old Hcont] Hpl
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hcb := lval_const_bool ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th b .Bool $$ []; · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_old Hcont] Hcb
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr; iexists (.Bool b_old)
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_bool_wf _, arc_bool_noSafePtrs⟩)
  isplitl [Hp_old]; · (dsimp only [stackPlace]; iexact Hp_old)
  isplitr; · (unfold val_valid; itrivial)
  simp only [rvalueNeedsRetag, hk, hno_retag, Bool.false_eq_true, ↓reduceIte]
  iintro Hp; irevert Hp; dsimp only [stackPlace]; iintro Hp; iapply Hcont $$ Hp

/-- Reusable step for `_dst := ()` (`Aggregate(Adt 0, [])`) on an uninitialized `arcUnitTy` local. -/
private theorem arc_step_assignUnit_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {dst : Nat} {dty : MiniRust.LLBC.Ty} {ref : MiniRust.LLBC.TypeDeclRef}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := dty } (.Aggregate (.Adt ref none none) []) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle) (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hnn : isNonNullRef arcCrate ref = false) (hbox : (isLoweredBoxTy arcCrate dty || isDynMetadataTy arcCrate dty) = false)
    (hres : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv dty arcUnitTy = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) :
    localPlace X86_64 fr dst id_d ba_d arcUnitTy arcSz0 arcAl1 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp Hun Hcont
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (by dsimp only; rw [hk]; exact (Bool.or_eq_false_iff.mp hbox).1)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD_eq : mD = .Local dst := by rw [hk, hp, hbdl] at hpl; exact arc_placeLowers_local hpl
  subst hmD_eq; rw [hk, hp, hbdl] at hrl; rw [hbdl, hpc] at hpi hvi; rw [arc_placeInst_local hpi]
  obtain ⟨pt, hmR, hty⟩ := arc_rvalueLowers_unitTuple hnn hbox hrl; subst hmR
  have hr_u := resolvePolyTy_of_tyLowers_fast hres hty
  have hmmR : mmR = .Tuple [] arcUnitTy := by
    cases hvi with
    | tuple _ _ mElems mTy hrT hlist =>
      change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt = .ok mTy at hrT
      rw [hr_u] at hrT; have hmT := (Except.ok.inj hrT).symm; subst hmT; cases hlist with | nil => rfl
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d arcUnitTy arcSz0 arcAl1 hcur $$ Hlp
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun Hcont] Hpl
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let P_u : IProp GF := iprop(
    localPlace X86_64 fr dst id_d ba_d arcUnitTy arcSz0 arcAl1 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th [] arcUnitTy _ P_u)
  · iintro ⟨#Hlp, Hun, Hcont⟩
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F := ci.entryMask) st.th $$ []; · itrivial
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun Hcont] Hnil
    iintro %vals %hvals; subst hvals
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_unit_wf _, arc_unit_noSafePtrs⟩)
    isplitl [Hun]; · (dsimp only [stackPlace]; iexact Hun)
    isplitr; · (unfold val_valid arcUnitTy MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩)
    iapply (arc_finish_assign_noSafePtrs_local _ dst fr id_d ba_d arcUnitTy arcSz0 arcAl1
      (.Tuple []) rest post st.th hst) $$ Hlp [Hcont]
    · iintro Hp; iapply Hcont; unfold unitValue; iexact Hp
  · dsimp only [P_u]; iframe Hlp Hun Hcont

/-- Reusable step for `_dst := MyArc { ptr: Move(_src) }` (`Aggregate(Adt 3, [Move _src])`). -/
private theorem arc_step_assignMyArcAdt {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {ref : MiniRust.LLBC.TypeDeclRef}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Aggregate (.Adt ref none none) [.Move { kind := .Local src, ty := sty }]) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hnn : isNonNullRef arcCrate ref = false)
    (hbox : (isLoweredBoxTy arcCrate dty || isDynMetadataTy arcCrate dty) = false)
    (hres : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv dty arcMyArcU64Ty = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (ptr : MrThinPtr) (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr dst id_d ba_d arcMyArcU64Ty arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcRawPtrTy arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcMyArcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hcont
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (by dsimp only; rw [hk]; exact (Bool.or_eq_false_iff.mp hbox).1)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD_eq : mD = .Local dst := by rw [hk, hp, hbdl] at hpl; exact arc_placeLowers_local hpl
  subst hmD_eq
  rw [hk, hp, hbdl] at hrl; rw [hbdl, hpc] at hpi hvi
  rw [arc_placeInst_local hpi]
  obtain ⟨mop0, pt, hmR, hop0, hty⟩ := arc_rvalueLowers_adt1 hnn hbox hrl
  subst hmR; rw [arc_opLowers_moveLocal hop0] at hvi
  have hr_ma := resolvePolyTy_of_tyLowers_fast hres hty
  have hmmR : mmR = .Tuple [.Load (.Local ⟨mkName src⟩)] arcMyArcU64Ty := by
    cases hvi with
    | tuple _ _ mElems mTy hrT hlist =>
      change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt = .ok mTy at hrT
      rw [hr_ma] at hrT; have hmT := (Except.ok.inj hrT).symm; subst hmT
      cases hlist; next hv0 hnil => cases hnil; rw [arc_valueInst_loadLocal hv0]
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d arcMyArcU64Ty arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hcont] Hpl
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let P_ma : IProp GF := iprop(localPlace X86_64 fr dst id_d ba_d arcMyArcU64Ty arcSz8 arcAl8 ∗
    localPlace X86_64 fr src id_s ba_s arcRawPtrTy arcSz8 arcAl8 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcMyArcU64Ty ∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th [.Load (.Local ⟨mkName src⟩)] arcMyArcU64Ty _ P_ma)
  · iintro ⟨#Hlp_d, #Hlp_s, Hun_d, Hp_s, Hcont⟩
    let P_ld : IProp GF := iprop(localPlace X86_64 fr src id_s ba_s arcRawPtrTy arcSz8 arcAl8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy)
    let Φ_ld : List MrValue → IProp GF := fun vals => iprop(⌜vals = [.Ptr (ptr.widen none)]⌝ ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy)
    have Hlist0 : P_ld ⊢@{IProp GF}
        LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
          [.Load (.Local ⟨mkName src⟩)] Φ_ld :=
      LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask) st.th _ [] Φ_ld P_ld (by
        iintro ⟨#Hlp_s, Hp_s⟩
        ihave Hld := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          st.th fr src id_s ba_s arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr (ptr.widen none))
          hcur (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$ Hlp_s Hp_s
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld
        iintro %vs %ts ⟨⟨%hvs, %hts⟩, Hp_s⟩; subst hvs hts
        ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (E := ⊤) (F := ci.entryMask) st.th $$ []; · itrivial
        iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_s] Hnil
        iintro %tl %htl; subst htl; dsimp only [Φ_ld]; isplitr; { ipureintro; rfl }; iexact Hp_s)
    ihave Hlist := Hlist0 $$ [Hp_s]; · (dsimp only [P_ld]; iframe Hlp_s Hp_s)
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlist
    iintro %vals ⟨%hvals, Hp_s⟩; subst hvals
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ arc_myArcU64_wf, arc_myArcU64_noSafePtrs⟩)
    isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
    isplitr
    · iapply (show ⊢@{IProp GF} val_valid X86_64 pc.env (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty from by
        have hma_eq : arcMyArcU64Ty = .Tuple [(Size.ZERO, arcRawPtrTy)]
            (match arcMyArcU64Ty with | .Tuple _ hd none => hd | _ => ⟨arcSz8, arcAl8, none⟩) none := by ops_fast
        rw [hma_eq]; unfold val_valid tuple_fields_valid
        isplitr; { ipureintro; rfl }
        isplitr; { unfold arcRawPtrTy val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]; isplitr; { ipureintro; exact hptr_inb0 }; isplitr; { ipureintro; trivial }; itrivial }
        unfold tuple_fields_valid; itrivial)
    iapply (arc_finish_assign_noSafePtrs_local _ dst fr id_d ba_d arcMyArcU64Ty arcSz8 arcAl8
      (.Tuple [.Ptr (ptr.widen none)]) rest post st.th hst) $$ Hlp_d [Hp_s Hcont]
    · iintro Hp_d; iapply Hcont $$ Hp_d Hp_s
  · dsimp only [P_ma]; iframe Hlp_d Hlp_s Hun_d Hp_s Hcont

private theorem live_frame_args_pts_1 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] {func_args : List LocalName}
    (hargs : func_args = [⟨mkName 1⟩]) (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (p1 : MrThinPtr) (v1 : MrValue) (ty1 : MiniRust.Ty) :
    live_frame_args_pts X86_64 env fr func_args [p1] [(v1, ty1)] ⊢@{IProp GF}
      live_frame_arg_pts X86_64 env fr (⟨mkName 1⟩, p1, (v1, ty1)) := by
  rw [hargs]; unfold live_frame_args_pts; dsimp only [List.zip, List.zipWith, listSep]
  iintro ⟨Ha, _⟩; iexact Ha

private theorem arc_LArgListWP_cons {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem X86_64)) (arg : ArgumentExpr) (rest : SpecList ArgumentExpr)
    {Φ : SpecList (MrValue × MiniRust.Ty) → IProp GF}
    (Q : SpecList (MrValue × MiniRust.Ty) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self arg
        (fun mv mty => LArgListWP κ γt γf SpawnOblig tid F₂ F₃ self rest (fun mvs => Q ((mv, mty) :: mvs)))) :
    iprop(P ∗ (∀ vs, Q vs -∗ Φ vs)) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₃ self (arg :: rest) Φ := by
  iintro ⟨HP, Hwand⟩
  ihave H1 := LArgListWP_cons κ γt γf SpawnOblig tid self arg rest Q P hstep $$ HP
  iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ Hwand H1

private theorem arc_LValListWP_cons {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem X86_64)) (e : ValueExpr) (rest : List ValueExpr)
    {Φ : List MrValue → IProp GF}
    (Q : List MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self e
        (fun mv _ => LValListWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self rest (fun mvs => Q (mv :: mvs)))) :
    iprop(P ∗ (∀ vs, Q vs -∗ Φ vs)) ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (e :: rest) Φ := by
  iintro ⟨HP, Hwand⟩
  ihave H1 := LValListWP_cons κ γt γf SpawnOblig TermPost tid (E := E) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) self e rest Q P hstep $$ HP
  iapply (LValListWP_wand κ γt γf SpawnOblig TermPost tid) $$ Hwand H1

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `MyArc<u64>::new(data: u64) -> MyArc<u64>` (`FD[8]`),
    allocating `Box<ArcInner<u64>>`, sharing `arcInv` (`cap = 2`) via `CellAndArc.arc_new_alloc`, and
    returning `arcHandle ... 2 γ 1 ... ∗ arcCredit γ 1`. -/
theorem myArcNewU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (data : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost myArcNewU64Mfn
        (myArcNewU64Spec (GF := GF) pc data) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc
  subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost myArcNewU64Mfn (myArcNewU64Spec (GF := GF) pc0 data)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := mkMyArcU64InstCtx pc0
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcOpsTbl arcCrate 8 myArcNewFd
      (myArcNewFd.body.getD { argCount := 0, locals := [], body := { statements := [] } }) myArcNewPf myArcNewU64Mfn
      arc_widePtrWf (arc_body_eq_some_getD _ (by arc_kernel_cbv)) (by arc_prove_lowered)
      (checkAstFunInst_sound X86_64 (cert := {}) (by arc_kernel_cbv))
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (myArcNewU64Spec pc0 data) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myArcNewU64Spec]
  iintro ⟨%ha_eq, #Hcache⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 1 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_ap
  iexists iprop(emp)
  isplitr
  · ipureintro
    exact ⟨arcU64Ty, by ops_fast, arc_u64_wf _, rfl, Or.inl arc_u64_noSafePtrs, trivial⟩
  isplitr; · itrivial
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok _
  have hret_ty_eq : ci.callee_ret_ty = arcMyArcU64Ty := by
    have h := ci.hret_ty
    change myArcNewU64Mfn.locals.get myArcNewU64Mfn.ret = some ci.callee_ret_ty at h
    rw [show myArcNewU64Mfn.locals.get myArcNewU64Mfn.ret = some arcMyArcU64Ty from by ops_fast] at h
    exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_myArcU64_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  ihave Hun0 := arc_iprop_cast _ (live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ba0) (.own 1) arcMyArcU64Ty) $$ Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz8 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  let vData : MrValue := .Int (Int.ofNat data.toNat)
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := by ops_fast
  ihave Ha₁ := live_frame_args_pts_1 hmfn_args pc0.env fr0 p1 (.Int (Int.ofNat data.toNat)) arcU64Ty $$ Hargs
  iunfold live_frame_arg_pts at Ha₁
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  have hcty1 : cty1 = arcU64Ty := by
    rw [hfn0, show ctx.mfn.locals.get ⟨mkName 1⟩ = some arcU64Ty from by ops_fast] at hfty1
    exact (Option.some.inj hfty1).symm
  subst hcty1; rw [arc_u64_layout] at hlay1; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
  ihave Hp1 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) vData arcU64Ty) $$ Hp1
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by ops_fast, hmfn_args] at hperm0
    exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by ops_fast)); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1] StorageLive 8 (`Bool` drop flag)
  iapply (arc_step_sl 8 .Bool arcSz1 arcAl1 fr0 hst1_th hfn0 hlocs0 (by ops_fast) (by ops_fast)
    arc_bool_layout (arc_bool_wf _) (by ops_fast))
  iintro %id8 %ba8 %fr1 %st2 %⟨_, _, _, hfn1, hlocs1, hst2⟩ Htok8 Hun8 #Hinfo8
  -- [2] _8 := false
  ihave #Hlp8_2 := arc_localPlace_of_allocInfo fr1 8 id8 ba8 .Bool arcSz1 arcAl1 (by rw [hfn1]; ops_fast) (hlocs1.get (by simp)) $$ Hinfo8
  iapply (arc_step_assignBool_uninit (ctx := ctx) (ci := ci) (st := st2) rfl rfl rfl rfl (by ops_fast) fr1 hst2 id8 ba8) $$ Hlp8_2 Hun8
  iintro Hp8 %st3 %hsr3
  obtain ⟨fr3, hst3, hfn3, hloc3⟩ := arc_sameRuntime_frame hsr3 hst2
  have hlocs3 : MainLocals fr3.locals _ := hloc3 ▸ hlocs1
  -- [3] _8 := true
  ihave #Hlp8_3 := arc_localPlace_of_allocInfo fr3 8 id8 ba8 .Bool arcSz1 arcAl1 (by rw [hfn3, hfn1]; ops_fast) (hlocs3.get (by simp)) $$ Hinfo8
  iapply (arc_step_assignBool_live (ctx := ctx) (ci := ci) (st := st3) rfl rfl rfl rfl (by ops_fast) (by ops_fast) fr3 hst3 id8 ba8) $$ Hlp8_3 Hp8
  iintro Hp8 %st4 %hsr4
  obtain ⟨fr4, hst4, hfn4, hloc4⟩ := arc_sameRuntime_frame hsr4 hst3
  have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs3
  -- [4..6] StorageLive 2, 3, 4
  iapply (arc_step_sl 2 arcBoxInnerU64Ty arcSz8 arcAl8 fr4 hst4 (hfn4.trans (hfn3.trans hfn1)) hlocs4 (by ops_fast) (by ops_fast)
    arc_boxInnerU64_layout arc_boxInnerU64_wf (by ops_fast))
  iintro %id2 %ba2 %fr5 %st5 %⟨_, _, _, hfn5, hlocs5, hst5⟩ Htok2 Hun2 #Hinfo2
  iapply (arc_step_sl 3 arcInnerU64Ty arcSz16 arcAl8 fr5 hst5 hfn5 hlocs5 (by ops_fast) (by ops_fast)
    arc_innerU64_layout arc_innerU64_wf (by ops_fast))
  iintro %id3 %ba3 %fr6 %st6 %⟨_, _, _, hfn6, hlocs6, hst6⟩ Htok3 Hun3 #Hinfo3
  iapply (arc_step_sl 4 arcAtomicUsizeTy arcSz8 arcAl8 fr6 hst6 hfn6 hlocs6 (by ops_fast) (by ops_fast)
    arc_atomicUsize_layout arc_atomicUsize_wf (by ops_fast))
  iintro %id4 %ba4 %fr7 %st7 %⟨_, _, _, hfn7, hlocs7, hst7⟩ Htok4 Hun4 #Hinfo4
  -- [7] Call _4 := AtomicUsize::new(1) (`FD[17]`)
  have hatom_get : pc0.env.prog.functions.get atomicNewName = some atomicNewMfn := by ops_fast
  have hatom_wf := function_wf_of_initOk arcMonoProg_initOk hatom_get
  iapply (Iris.BI.later_intro.trans (last_call_live_local_uninit (lid := 4) rfl ?_
    arcAtomicUsizeTy ⟨ba4, some (id4, ())⟩ (by ops_fast) arc_atomicUsize_wf arc_atomicUsize_noSafePtrs
    ⟨fr7, by rw [hst7]; simp, hlocs7.get (by simp)⟩
    _ rfl (regularDirectCall_of_funId ctx) ?_
    (fun args => iprop(⌜args = [(.Int 1, arcUsizeTy)]⌝))
    (fun rv => iprop(⌜rv = arcAtomicUsizeVal 1⌝)) _ (BIBase.Entails.refl _)))
  { ops_fast }
  { intro callee fnName hfp hci
    rw [arc_callee_eq_of_funId (fid := 17) atomicNewName hfp hci]
    exact hfn_dom atomicNewName atomicNewMfn hatom_get }
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
  have hfn_eq : fnName = atomicNewName := arc_callee_eq_of_funId (fid := 17) atomicNewName hfp hci
  subst hfn_eq; rw [hatom_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
  have hcc : cc = .Rust := by cases cc with | Rust => rfl | C => exact absurd habi (by ops_fast)
  subst hcc
  rcases cargs with _ | ⟨ca0, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  cases ca0 with
  | InPlace _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; cases hcargs
  | ByValue pv0 =>
    dsimp only [checkCallArgLowers] at hcargs
    obtain ⟨pt_u, hpv0, hty_u⟩ := arc_opLowers_constInt hcargs; subst hpv0
    have hr_u := resolvePolyTy_of_tyLowers_fast (env := ctx.κ.monoEnv) (hlow := hty_u) (expectedTy := arcUsizeTy) (by ops_fast)
    cases hargs_i with
    | cons ha0 hnil =>
      cases hnil with | nil =>
      cases ha0 with | byValue _ mv0 hvi0 =>
      rw [arc_valueInst_constInt hr_u rfl hvi0]
      isplitr; { iapply (atomicNewMfn_live_fn_spec pc0.env rfl TermPost) }; isplitl [Hun4]; { dsimp only [stackPlace]; iexact Hun4 }
      iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st7.th _ []
        (fun vs => iprop(⌜vs = [(.Int 1, .Int arcUsizeInt)]⌝)) iprop(emp) ?_)
      · iintro _; iapply larg_byValue
        ihave Hc1 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st7.th 1 (.Int arcUsizeInt) $$ []; · itrivial
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hc1
        iintro %v0 %t0 ⟨%hv0, %ht0⟩; subst hv0 ht0
        ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st7.th $$ []; · itrivial
        iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [] Hnil
        iintro %vs %hvs; subst hvs; ipureintro; rfl
      · isplitr; { itrivial }; iintro %vs %hvs; subst hvs
        isplitr
        · ipureintro; refine ⟨hatom_wf.1, hatom_wf.2, by ops_fast, by ops_fast, by ops_fast, by ops_fast, fun loc cval cty hm => ?_⟩
          change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Int 1, arcUsizeTy)] at hm
          simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
          exact ⟨arcUsizeTy, by ops_fast, by ops_fast, arc_u64_wf _⟩
        isplitr; { dsimp only [listSep]; isplitr; { iapply (show ⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 1) (.Int arcUsizeInt) from by unfold val_valid; ipureintro; decide) }; itrivial }
        isplitr; { ipureintro; rfl }; iintro %rv %hrv Hp4 %st8 %hsr8; subst hrv
        irevert Hp4; dsimp only [stackPlace]; iintro Hp4
        obtain ⟨fr8, hst8, hfn8, hloc8⟩ := arc_sameRuntime_frame hsr8 hst7
        have hlocs8 : MainLocals fr8.locals _ := hloc8 ▸ hlocs7
        -- [8] StorageLive 5 (`arcU64Ty`)
        iapply (arc_step_sl 5 arcU64Ty arcSz8 arcAl8 fr8 hst8 (hfn8.trans hfn7) hlocs8 (by ops_fast) (by ops_fast) arc_u64_layout (arc_u64_wf _) (by ops_fast))
        iintro %id5 %ba5 %fr9 %st9 %⟨_, _, _, hfn9, hlocs9, hst9⟩ Htok5 Hun5 #Hinfo5
        -- [9] _8 := false
        ihave #Hlp8_9 := arc_localPlace_of_allocInfo fr9 8 id8 ba8 .Bool arcSz1 arcAl1 (by rw [hfn9]; ops_fast) (hlocs9.get (by simp)) $$ Hinfo8
        iapply (arc_step_assignBool_live (ctx := ctx) (ci := ci) (st := st9) rfl rfl rfl rfl (by ops_fast) (by ops_fast) fr9 hst9 id8 ba8) $$ Hlp8_9 [Hp8]; { dsimp only [stackPlace]; iexact Hp8 }
        iintro Hp8 %st10 %hsr10
        obtain ⟨fr10, hst10, hfn10, hloc10⟩ := arc_sameRuntime_frame hsr10 hst9
        have hlocs10 : MainLocals fr10.locals _ := hloc10 ▸ hlocs9
        -- [10] _5 := Use(Move(_1), Yes) (`TypeVar 0` retag, `hasNoSafePtrs = true`)
        iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
        iintro %mD5 %mR5 %mmD5 %mmR5 %⟨hpl5, hrl5, hpi5, hvi5⟩
        have hmD5_eq : mD5 = .Local 5 := arc_placeLowers_local hpl5
        subst hmD5_eq; rw [arc_placeInst_local hpi5]
        rw [arc_opLowers_moveLocal (arc_rvalueLowers_use hrl5)] at hvi5
        rw [arc_valueInst_loadLocal hvi5]
        have hcur10 : st10.th.curFrame = .ret fr10 := by rw [hst10]; exact Thread.curFrame_append_singleton ..
        ihave #Hlp5_10 := arc_localPlace_of_allocInfo fr10 5 id5 ba5 arcU64Ty arcSz8 arcAl8 (by rw [hfn10, hfn9]; ops_fast) (hlocs10.get (by simp)) $$ Hinfo5
        ihave #Hlp1_10 := arc_localPlace_of_allocInfo fr10 1 id1 ba1 arcU64Ty arcSz8 arcAl8 (by rw [hfn10, hfn9]; ops_fast) (hlocs10.get (by simp)) $$ Hinfo1
        ihave Hpl5_10 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st10.th fr10 5 id5 ba5 arcU64Ty arcSz8 arcAl8 hcur10 $$ Hlp5_10
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
          [Hun5 Hp1 Hp4 Hp8 Hun3 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok8 Htok] Hpl5_10
        iintro %pd5 %tyd5 ⟨%hpd5, %htyd5⟩; subst hpd5 htyd5
        ihave Hld1_10 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          st10.th fr10 1 id1 ba1 arcU64Ty arcSz8 arcAl8 (.own 1) vData hcur10 (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp1_10 [Hp1]
        · dsimp only [stackPlace]; iexact Hp1
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
          [Hun5 Hp4 Hp8 Hun3 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok8 Htok] Hld1_10
        iintro %vr5 %tyr5 ⟨⟨%hvr5, %htyr5⟩, Hp1⟩; subst hvr5 htyr5
        isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _, arc_u64_noSafePtrs⟩)
        isplitl [Hun5]; · (dsimp only [stackPlace]; iexact Hun5)
        isplitr; · (iapply arc_u64_val_valid)
        iapply (arc_finish_assign_noSafePtrs_local _ 5 fr10 id5 ba5 arcU64Ty arcSz8 arcAl8 vData _ _ st10.th hst10) $$ Hlp5_10
        · iintro Hp5 %st11 %hsr11
          obtain ⟨fr11, hst11, hfn11, hloc11⟩ := arc_sameRuntime_frame hsr11 hst10
          have hlocs11 : MainLocals fr11.locals _ := hloc11 ▸ hlocs10
          -- [11] _3 := ArcInner { count: Move _4, data: Move _5 }
          iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (by ops_fast)⟩)
          iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
          have hmD3_eq : mD3 = .Local 3 := arc_placeLowers_local hpl3
          subst hmD3_eq
          rw [arc_placeInst_local hpi3]
          obtain ⟨mop0, mop1, pt_in, hmR3, hop0, hop1, hty_in⟩ := arc_rvalueLowers_adt2 (by ops_fast) (by ops_fast) hrl3
          subst hmR3; rw [arc_opLowers_moveLocal hop0, arc_opLowers_moveLocal hop1] at hvi3
          have hr_in := resolvePolyTy_of_tyLowers_fast (env := ctx.κ.monoEnv) (hlow := hty_in) (expectedTy := arcInnerU64Ty) (by ops_fast)
          have hmmR3 : mmR3 = .Tuple [.Load (.Local ⟨mkName 4⟩), .Load (.Local ⟨mkName 5⟩)] arcInnerU64Ty := by
            cases hvi3 with
            | tuple _ _ _ mTy hrT hlist =>
              change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt_in = .ok mTy at hrT
              rw [hr_in] at hrT; have hmT := (Except.ok.inj hrT).symm; subst hmT
              cases hlist
              next hv0 h1 =>
                cases h1
                next hv1 hnil =>
                  cases hnil
                  rw [arc_valueInst_loadLocal hv0, arc_valueInst_loadLocal hv1]
          subst hmmR3
          have hcur11 : st11.th.curFrame = .ret fr11 := by rw [hst11]; exact Thread.curFrame_append_singleton ..
          ihave #Hlp3_11 := arc_localPlace_of_allocInfo fr11 3 id3 ba3 arcInnerU64Ty arcSz16 arcAl8 (by rw [hfn11, hfn10, hfn9]; ops_fast) (hlocs11.get (by simp)) $$ Hinfo3
          ihave #Hlp4_11 := arc_localPlace_of_allocInfo fr11 4 id4 ba4 arcAtomicUsizeTy arcSz8 arcAl8 (by rw [hfn11, hfn10, hfn9]; ops_fast) (hlocs11.get (by simp)) $$ Hinfo4
          ihave #Hlp5_11 := arc_localPlace_of_allocInfo fr11 5 id5 ba5 arcU64Ty arcSz8 arcAl8 (by rw [hfn11, hfn10, hfn9]; ops_fast) (hlocs11.get (by simp)) $$ Hinfo5
          ihave Hpl3_11 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st11.th fr11 3 id3 ba3 arcInnerU64Ty arcSz16 arcAl8 hcur11 $$ Hlp3_11
          iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
            [Hun3 Hp4 Hp5 Hp1 Hp8 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok8 Htok] Hpl3_11
          iintro %pd3 %tyd3 ⟨%hpd3, %htyd3⟩; subst hpd3 htyd3
          let vInner : MrValue := .Tuple [arcAtomicUsizeVal 1, vData]
          let P_t3 : IProp GF := iprop(
            localPlace X86_64 fr11 4 id4 ba4 arcAtomicUsizeTy arcSz8 arcAl8 ∗
            localPlace X86_64 fr11 5 id5 ba5 arcU64Ty arcSz8 arcAl8 ∗
            live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (arcAtomicUsizeVal 1) arcAtomicUsizeTy ∗
            live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) vData arcU64Ty)
          let P_t5 : IProp GF := iprop(
            localPlace X86_64 fr11 5 id5 ba5 arcU64Ty arcSz8 arcAl8 ∗
            live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) vData arcU64Ty)
          have Htup3 : P_t3 ⊢@{IProp GF}
              LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st11.th
                (.Tuple [.Load (.Local ⟨mkName 4⟩), .Load (.Local ⟨mkName 5⟩)] arcInnerU64Ty)
                (fun vr tyr => iprop(⌜vr = vInner ∧ tyr = arcInnerU64Ty⌝ ∗
                  live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (arcAtomicUsizeVal 1) arcAtomicUsizeTy ∗
                  live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) vData arcU64Ty)) := by
            refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st11.th _ arcInnerU64Ty _ P_t3 ?_
            iintro ⟨#Hlp4_11, #Hlp5_11, Hp4, Hp5⟩
            iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
              (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask) st11.th _ _ _ P_t3 ?_)
            · iintro ⟨#Hlp4_11, #Hlp5_11, Hp4, Hp5⟩
              ihave Hld4 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                st11.th fr11 4 id4 ba4 arcAtomicUsizeTy arcSz8 arcAl8 (.own 1) (arcAtomicUsizeVal 1)
                hcur11 arc_atomicUsize_wf arc_atomicUsize_noSafePtrs $$ Hlp4_11 Hp4
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp5] Hld4
              iintro %v4 %t4 ⟨⟨%hv4, %ht4⟩, Hp4⟩; subst hv4 ht4
              iapply (arc_LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask) st11.th _ _
                (fun tl => iprop(⌜tl = [vData]⌝ ∗ live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) vData arcU64Ty)) P_t5 ?_)
              · iintro ⟨#Hlp5_11, Hp5⟩
                ihave Hld5 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  st11.th fr11 5 id5 ba5 arcU64Ty arcSz8 arcAl8 (.own 1) vData
                  hcur11 (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp5_11 [Hp5]; · (dsimp only [stackPlace]; iexact Hp5)
                iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld5
                iintro %v5 %t5 ⟨⟨%hv5, %ht5⟩, Hp5⟩; subst hv5 ht5
                ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  (E := ⊤) (F := ci.entryMask) st11.th $$ []; · itrivial
                iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp5] Hnil
                iintro %tl %htl; subst htl; isplitr; { ipureintro; rfl }; iexact Hp5
              · isplitl [Hp5]; { dsimp only [P_t5, stackPlace]; iframe Hlp5_11 Hp5 }
                iintro %tl ⟨%htl, Hp5⟩; subst htl; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp4 Hp5
            · dsimp only [P_t3]; iframe Hlp4_11 Hlp5_11 Hp4 Hp5
          ihave Ht3 := Htup3 $$ [Hp4 Hp5]; · (dsimp only [P_t3, stackPlace]; iframe Hlp4_11 Hlp5_11 Hp4 Hp5)
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
            [Hun3 Hp1 Hp8 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok8 Htok] Ht3
          iintro %vr3 %tyr3 ⟨⟨%hvr3, %htyr3⟩, Hp4, Hp5⟩; subst hvr3 htyr3
          have Hvv_in : ⊢@{IProp GF} val_valid X86_64 pc0.env vInner arcInnerU64Ty := by
            have hraw_eq : arcInnerU64Ty =
                .Tuple [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none := rfl
            rw [hraw_eq]; unfold val_valid tuple_fields_valid
            isplitr; · (ipureintro; rfl)
            isplitr; · iapply (arc_atomicUsize_val_valid pc0.env 1 (by ops_fast))
            unfold tuple_fields_valid; isplitr; · (iapply arc_u64_val_valid)
            unfold tuple_fields_valid; itrivial
          isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_innerU64_wf, arc_innerU64_noSafePtrs⟩)
          isplitl [Hun3]; · (dsimp only [stackPlace]; iexact Hun3)
          isplitr; · iapply Hvv_in
          iapply (arc_finish_assign_noSafePtrs_local _ 3 fr11 id3 ba3 arcInnerU64Ty arcSz16 arcAl8
            vInner _ _ st11.th hst11) $$ Hlp3_11 [Hp4 Hp5 Hp1 Hp8 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok8 Htok]
          iintro Hp3 %st12 %hsr12
          obtain ⟨fr12, hst12, hfn12, hloc12⟩ := arc_sameRuntime_frame hsr12 hst11
          have hlocs12 : MainLocals fr12.locals _ := hloc12 ▸ hlocs11
          -- [12..13] StorageDead 5, 4 (`live`)
          iapply (arc_step_sd_live 5 arcU64Ty arcSz8 arcAl8 fr12 hst12 (hfn12.trans (hfn11.trans (hfn10.trans hfn9))) hlocs12
            (by ops_fast) (by ops_fast) arc_u64_layout (arc_u64_wf _) id5 ba5 vData (by simp))
          isplitl [Htok5]; · iexact Htok5
          isplitl [Hp5]; · iexact Hp5
          iintro %fr13 %st13 %⟨hfn13, hlocs13, hst13⟩
          iapply (arc_step_sd_live 4 arcAtomicUsizeTy arcSz8 arcAl8 fr13 hst13 hfn13 hlocs13
            (by ops_fast) (by ops_fast) arc_atomicUsize_layout arc_atomicUsize_wf id4 ba4 (arcAtomicUsizeVal 1) (by simp))
          isplitl [Htok4]; · iexact Htok4
          isplitl [Hp4]; · iexact Hp4
          iintro %fr14 %st14 %⟨hfn14, hlocs14, hst14⟩
          -- [14] Call _2 := Box::new(Move _3) (`FD[18]`, safe-pointer destination `arcBoxInnerU64Ty`!)
          have hbn_get : pc0.env.prog.functions.get boxNewInnerName = some boxNewInnerMfn := by ops_fast
          have hbn_wf := function_wf_of_initOk arcMonoProg_initOk hbn_get
          ihave #Hbn_spec := arc_boxNewInner_live_fn_spec_of_cache pc0.env rfl TermPost hfn_dom vInner $$ Hcache
          iapply (Iris.BI.later_intro.trans (last_call_live_uninit ?_ _ rfl (regularDirectCall_of_funId ctx) ?_
            (fun args => iprop(⌜args = [(vInner, arcInnerU64Ty)]⌝))
            (fun ret_val => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
              ⌜ret_val = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ arcAl8.isAligned ptr.addr = true ∧
                SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
                ptr.provenance = some (aid, ())⌝ ∗
              stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
              live_place_pts X86_64 pc0.env { ptr := ptr.widen none, aligned := true } (.own 1) vInner arcInnerU64Ty))
            _ (BIBase.Entails.refl _)))
          { ops_fast }
          { intro callee fnName hfp hci
            rw [arc_callee_eq_of_funId (fid := 18) boxNewInnerName hfp hci]
            exact hfn_dom boxNewInnerName boxNewInnerMfn hbn_get }
          iintro %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest %⟨hfp, habi, hcargs, hplD, hci, hfn_p, hargs_i, hpiD⟩
          have hfn_eq : fnName = boxNewInnerName := arc_callee_eq_of_funId (fid := 18) boxNewInnerName hfp hci
          subst hfn_eq; rw [hbn_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
          rw [arc_placeLowers_local hplD] at hpiD; rw [arc_placeInst_local hpiD]
          have hcc : cc = .Rust := by cases cc with | Rust => rfl | C => exact absurd habi (by ops_fast)
          subst hcc
          rcases cargs with _ | ⟨ca0, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
          cases ca0 with
          | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; revert hcargs; simp [packedSubsliceInfoAny?]
          | InPlace pp0 =>
            dsimp only [checkCallArgLowers] at hcargs; simp only [Bool.and_eq_true] at hcargs
            rw [arc_placeLowers_local hcargs.2] at hargs_i
            cases hargs_i with
            | cons ha0 hnil =>
              cases hnil with | nil =>
              cases ha0 with | inPlace _ mp0 hpi0 =>
              rw [arc_placeInst_local hpi0]
              isplitr; · iexact Hbn_spec
              have hcur14 : st14.th.curFrame = .ret fr14 := by rw [hst14]; exact Thread.curFrame_append_singleton ..
              ihave #Hlp2_14 := arc_localPlace_of_allocInfo fr14 2 id2 ba2 arcBoxInnerU64Ty arcSz8 arcAl8 (by rw [hfn14]; ops_fast) (hlocs14.get (by simp)) $$ Hinfo2
              ihave #Hlp3_14 := arc_localPlace_of_allocInfo fr14 3 id3 ba3 arcInnerU64Ty arcSz16 arcAl8 (by rw [hfn14]; ops_fast) (hlocs14.get (by simp)) $$ Hinfo3
              ihave Hpl2_14 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st14.th fr14 2 id2 ba2 arcBoxInnerU64Ty arcSz8 arcAl8 hcur14 $$ Hlp2_14
              iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                [Hun2 Hp3 Hp1 Hp8 Hun0 Htok0 Htok1 Htok2 Htok3 Htok8 Htok] Hpl2_14
              iintro %pd2 %tyd2 ⟨%hpd2, %htyd2⟩; subst hpd2 htyd2
              isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
              isplitl [Hun2]; · (dsimp only [stackPlace]; iexact Hun2)
              let P_bn3 : IProp GF := iprop(localPlace X86_64 fr14 3 id3 ba3 arcInnerU64Ty arcSz16 arcAl8 ∗
                live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) vInner arcInnerU64Ty)
              iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st14.th _ []
                (fun vs => iprop(⌜vs = [(vInner, arcInnerU64Ty)]⌝ ∗
                  live_place_pts_uninit X86_64 pc0.env (stackPlace id3 ba3) (.own 1) arcInnerU64Ty ∗
                  val_valid X86_64 pc0.env vInner arcInnerU64Ty)) P_bn3 ?_)
              · iintro ⟨#Hlp3_14, Hp3⟩
                iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  (F₁ := ci.entryMask) (F₂ := ci.entryMask) st14.th (.Local ⟨mkName 3⟩) _ P_bn3 ?_)
                · iintro ⟨#Hlp3_14, Hp3⟩
                  ihave Hpl3 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st14.th fr14 3 id3 ba3 arcInnerU64Ty arcSz16 arcAl8 hcur14 $$ Hlp3_14
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp3] Hpl3
                  iintro %p3 %t3 ⟨%hp3, %ht3⟩; subst hp3 ht3
                  iexists vInner
                  isplitr; · (ipureintro; exact ⟨arc_innerU64_wf, arc_innerU64_noSafePtrs⟩)
                  isplitl [Hp3]; · (dsimp only [stackPlace]; iexact Hp3)
                  iintro ⟨Hun3, #Hv3⟩
                  ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st14.th $$ []; · itrivial
                  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun3] Hnil
                  iintro %vs %hvs; subst hvs
                  isplitr; { ipureintro; rfl }; iframe Hun3 Hv3
                · dsimp only [P_bn3]; iframe Hlp3_14 Hp3
              · isplitl [Hp3]; { dsimp only [P_bn3, stackPlace]; iframe Hlp3_14 Hp3 }
                iintro %vs ⟨%hvs, Hun3, #Hv3⟩; subst hvs
                iexists arcBoxInnerU64Ty
                isplitr
                · ipureintro
                  refine ⟨hbn_wf.1, hbn_wf.2, by ops_fast, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, by ops_fast, fun loc cval cty hm => ?_⟩
                  change (loc, cval, cty) ∈ [(⟨mkName 1⟩, vInner, arcInnerU64Ty)] at hm
                  simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                  exact ⟨arcInnerU64Ty, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, arc_innerU64_wf⟩
                isplitr; { dsimp only [listSep]; isplitr; { iexact Hv3 }; itrivial }
                isplitr; · (ipureintro; rfl)
                iintro %rv ⟨%aid, %ptr, %⟨hrv, hptr_pos, hptr_al, hptr_inb16, hptr_inb0, hptr_prov⟩, Htok_heap, Hinner_pts⟩ Hp2
                subst hrv
                icases stackSlotTok_to_live_place_inbounds (GF := GF) aid .Heap ptr.addr arcSz16 arcAl8 $$ Htok_heap with ⟨Htok_heap, #Hinb_heap⟩
                have hptr_pl_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (aid, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
                    arcInnerU64Layout.innerPlace ptr := by cases ptr; cases hptr_prov; rfl
                irevert Hinb_heap; rw [hptr_pl_eq]; iintro #Hinb_heap
                have hd_box : ∀ tid,
                    iprop(live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty ∗
                      live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16) ⊢@{IProp GF}
                    WPi (embedLangStep tid (pc0.env.checkValueDerefLang (.Ptr (ptr.widen none)) arcBoxInnerU64Ty).run) @>
                      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤
                      {{ fun () => iprop(live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty ∗
                        live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16) }} := by
                  intro tid; rw [arcBoxInnerU64_eq]
                  exact live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost tid pc0.env
                    (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty
                    (.Box arcBoxInnerPointee) arcBoxInnerPointee arcSz16 arcAl8 rfl
                    (by rw [arcBoxInnerPointee_layout]; rfl) arc_innerU64_layout
                have hpl_in_eq : ({ ptr := ptr.widen none, aligned := true } : MrPlace) = arcInnerU64Layout.innerPlace ptr := rfl
                irevert Hinner_pts; rw [hpl_in_eq]; iintro Hinner_pts
                have hplD2 : mDest = .Local 2 := arc_placeLowers_local hplD
                isplit
                · iintro %thV2 %mmDV2 %⟨hsrV2, hpiV2⟩
                  rw [hplD2] at hpiV2; rw [arc_placeInst_local hpiV2]
                  obtain ⟨frV2, hthV2, hfnV2, hlocV2⟩ := arc_sameRuntime_frame hsrV2 hst14
                  ihave #Hlp2_V := arc_localPlace_of_allocInfo frV2 2 id2 ba2 arcBoxInnerU64Ty arcSz8 arcAl8
                    (by rw [hfnV2, hfn14]; ops_fast) (by rw [hlocV2]; exact hlocs14.get (by simp)) $$ Hinfo2
                  iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV2 (.Local ⟨mkName 2⟩) false _ _ (BIBase.Entails.refl _))
                  ihave HplV2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV2 frV2 2 id2 ba2
                    arcBoxInnerU64Ty arcSz8 arcAl8 (by rw [hthV2]; exact Thread.curFrame_append_singleton ..) $$ Hlp2_V
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hp2 Hun3 Htok_heap Hinner_pts Hp1 Hp8 Hun0 Htok0 Htok1 Htok2 Htok3 Htok8 Htok] HplV2
                  iintro %pv2 %tv2 ⟨%hpv2, %htv2⟩; subst hpv2 htv2
                  iexists (.Ptr (ptr.widen none)), iprop(live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty ∗
                    live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16)
                  isplitr; · (ipureintro; exact ⟨arc_boxInnerU64_wf, arc_widePtrWf, ⟨ci.callers ++ [ci.caller_fr], frV2, congrArg Thread.stack hthV2⟩, hd_box ci.tid⟩)
                  isplitl [Hp2]; · (dsimp only [stackPlace]; iexact Hp2)
                  isplitl [Hinner_pts]; · (iframe Hinner_pts Hinb_heap)
                  iintro ⟨Hp2, Hinner_pts, _⟩; isplitr; · (ipureintro; rfl)
                  iintro %st15 %hsr15
                  obtain ⟨fr15, hst15, hfn15, hloc15⟩ := arc_sameRuntime_frame hsr15 hst14
                  have hlocs15 : MainLocals fr15.locals _ := hloc15 ▸ hlocs14
                  -- [15] StorageDead 3 (`uninit`)
                  iapply (arc_step_sd_uninit 3 arcInnerU64Ty arcSz16 arcAl8 fr15 hst15 (hfn15.trans hfn14) hlocs15
                    (by ops_fast) (by ops_fast) arc_innerU64_layout arc_innerU64_wf id3 ba3 (by simp))
                  isplitl [Htok3]; · iexact Htok3
                  isplitl [Hun3]; · (dsimp only [stackPlace]; iexact Hun3)
                  iintro %fr16 %st16 %⟨hfn16, hlocs16, hst16⟩
                  -- [16..17] StorageLive 6 (`arcRawPtrTy`), StorageLive 7 (`arcBoxInnerU64Ty`)
                  iapply (arc_step_sl 6 arcRawPtrTy arcSz8 arcAl8 fr16 hst16 hfn16 hlocs16 (by ops_fast) (by ops_fast)
                    arc_rawPtr_layout (arc_rawPtr_wf _) (by ops_fast))
                  iintro %id6 %ba6 %fr17 %st17 %⟨_, _, _, hfn17, hlocs17, hst17⟩ Htok6 Hun6 #Hinfo6
                  iapply (arc_step_sl 7 arcBoxInnerU64Ty arcSz8 arcAl8 fr17 hst17 hfn17 hlocs17 (by ops_fast) (by ops_fast)
                    arc_boxInnerU64_layout arc_boxInnerU64_wf (by ops_fast))
                  iintro %id7 %ba7 %fr18 %st18 %⟨_, _, _, hfn18, hlocs18, hst18⟩ Htok7 Hun7 #Hinfo7
                  -- [18] _7 := Use(Move(_2), Yes)
                  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
                  iintro %mD7 %mR7 %mmD7 %mmR7 %⟨hpl7, hrl7, hpi7, hvi7⟩
                  have hmD7_eq : mD7 = .Local 7 := arc_placeLowers_local hpl7
                  subst hmD7_eq; rw [arc_placeInst_local hpi7]
                  rw [arc_opLowers_moveLocal (arc_rvalueLowers_use hrl7)] at hvi7
                  rw [arc_valueInst_loadLocal hvi7]
                  have hcur18 : st18.th.curFrame = .ret fr18 := by rw [hst18]; exact Thread.curFrame_append_singleton ..
                  ihave #Hlp7_18 := arc_localPlace_of_allocInfo fr18 7 id7 ba7 arcBoxInnerU64Ty arcSz8 arcAl8 (by rw [hfn18]; ops_fast) (hlocs18.get (by simp)) $$ Hinfo7
                  ihave #Hlp2_18 := arc_localPlace_of_allocInfo fr18 2 id2 ba2 arcBoxInnerU64Ty arcSz8 arcAl8 (by rw [hfn18]; ops_fast) (hlocs18.get (by simp)) $$ Hinfo2
                  ihave Hpl7_18 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st18.th fr18 7 id7 ba7 arcBoxInnerU64Ty arcSz8 arcAl8 hcur18 $$ Hlp7_18
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hun7 Hp2 Hun6 Htok_heap Hinner_pts Hp1 Hp8 Hun0 Htok0 Htok1 Htok2 Htok6 Htok7 Htok8 Htok] Hpl7_18
                  iintro %pd7 %tyd7 ⟨%hpd7, %htyd7⟩; subst hpd7 htyd7
                  ihave Hld2_18 := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                    st18.th fr18 2 id2 ba2 arcBoxInnerU64Ty arcSz8 arcAl8 (.own 1) (.Ptr (ptr.widen none)) _
                    hcur18 arc_boxInnerU64_wf (hd_box ci.tid) $$ Hlp2_18 [Hp2] [Hinner_pts]
                  · dsimp only [stackPlace]; iexact Hp2
                  · iframe Hinner_pts Hinb_heap
                  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hun7 Hun6 Htok_heap Hp1 Hp8 Hun0 Htok0 Htok1 Htok2 Htok6 Htok7 Htok8 Htok] Hld2_18
                  iintro %vr7 %tyr7 ⟨⟨%hvr7, %htyr7⟩, Hp2, Hinner_pts, _⟩; subst hvr7 htyr7
                  have Hvv_box : ⊢@{IProp GF} val_valid X86_64 pc0.env (.Ptr (ptr.widen none)) arcBoxInnerU64Ty := by
                    rw [arcBoxInnerU64_eq]; unfold stdBoxTy val_valid ptr_valid
                    isplitr; · (ipureintro; exact hptr_inb0)
                    isplitr; · (ipureintro; simp [PtrType.metaKind, arcBoxInnerPointee_layout, LayoutStrategy.metaKind, ThinPointer.widen])
                    dsimp only [PtrType.safePointee]; iexists arcSz16, arcAl8; ipureintro
                    exact ⟨by rw [arcBoxInnerPointee_layout]; rfl, by rw [arcBoxInnerPointee_layout]; rfl,
                      by decide, Int.ne_of_gt hptr_pos, hptr_al, arcBoxInnerPointee_inhabited⟩
                  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_boxInnerU64_wf⟩)
                  isplitl [Hun7]; · (dsimp only [stackPlace]; iexact Hun7)
                  isplitr; · iapply Hvv_box
                  iapply (arc_finish_assign_safePtr_local _ 7 fr18 id7 ba7 arcBoxInnerU64Ty arcSz8 arcAl8
                    (.Ptr (ptr.widen none)) _ (hd_box ci.tid) (by ops_fast) arc_boxInnerU64_tyHasSafePtr _ _ st18.th hst18) $$
                    Hlp7_18 [Hinner_pts]; { iframe Hinner_pts Hinb_heap }
                  · iintro Hp7 ⟨Hinner_pts, _⟩ %st19 %hsr19
                    obtain ⟨fr19, hst19, hfn19, hloc19⟩ := arc_sameRuntime_frame hsr19 hst18
                    have hlocs19 : MainLocals fr19.locals _ := hloc19 ▸ hlocs18
                    -- [19] Call _6 := Box::into_raw(Move _7) (`FD[19]`)
                    have hbir_get : pc0.env.prog.functions.get boxIntoRawInnerName = some boxIntoRawInnerMfn := by ops_fast
                    have hbir_wf := function_wf_of_initOk arcMonoProg_initOk hbir_get
                    iapply (Iris.BI.later_intro.trans (last_call_live_local_uninit (lid := 6) rfl ?_
                      arcRawPtrTy ⟨ba6, some (id6, ())⟩ (by ops_fast) (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs
                      ⟨fr19, by rw [hst19]; simp, hlocs19.get (by simp)⟩
                      _ rfl (regularDirectCall_of_funId ctx) ?_
                      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), arcBoxInnerU64Ty)]⌝ ∗
                        live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty ∗
                        live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16))
                      (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗
                        live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty ∗
                        live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16))
                      _ (BIBase.Entails.refl _)))
                    { ops_fast }
                    { intro callee fnName hfp hci
                      rw [arc_callee_eq_of_funId (fid := 19) boxIntoRawInnerName hfp hci]
                      exact hfn_dom boxIntoRawInnerName boxIntoRawInnerMfn hbir_get }
                    iintro %callee19 %cc19 %cargs19 %fnName19 %callee_fn19 %mArgs19 %⟨hfp19, habi19, hcargs19, hci19, hfn_p19, hargs_i19⟩
                    have hfn_eq19 : fnName19 = boxIntoRawInnerName := arc_callee_eq_of_funId (fid := 19) boxIntoRawInnerName hfp19 hci19
                    subst hfn_eq19; rw [hbir_get] at hfn_p19; have hcf19 := Option.some.inj hfn_p19; subst hcf19
                    have hcc19 : cc19 = .Rust := by cases cc19 with | Rust => rfl | C => exact absurd habi19 (by ops_fast)
                    subst hcc19
                    rcases cargs19 with _ | ⟨ca19, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs19
                    cases ca19 with
                    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs19; revert hcargs19; simp [packedSubsliceInfoAny?]
                    | InPlace pp19 =>
                      dsimp only [checkCallArgLowers] at hcargs19; simp only [Bool.and_eq_true] at hcargs19
                      rw [arc_placeLowers_local hcargs19.2] at hargs_i19
                      cases hargs_i19 with
                      | cons ha19 hnil19 =>
                        cases hnil19 with | nil =>
                        cases ha19 with | inPlace _ mp19 hpi19 =>
                        rw [arc_placeInst_local hpi19]
                        isplitr; · iapply (boxIntoRawInnerMfn_live_fn_spec pc0.env rfl TermPost hfn_dom ptr vInner hptr_al)
                        isplitl [Hun6]; · (dsimp only [stackPlace]; iexact Hun6)
                        have hcur19 : st19.th.curFrame = .ret fr19 := by rw [hst19]; exact Thread.curFrame_append_singleton ..
                        ihave #Hlp7_19 := arc_localPlace_of_allocInfo fr19 7 id7 ba7 arcBoxInnerU64Ty arcSz8 arcAl8 (by rw [hfn19, hfn18]; ops_fast) (hlocs19.get (by simp)) $$ Hinfo7
                        let P_bir7 : IProp GF := iprop(
                          localPlace X86_64 fr19 7 id7 ba7 arcBoxInnerU64Ty arcSz8 arcAl8 ∗
                          live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16 ∗
                          live_place_pts X86_64 pc0.env (stackPlace id7 ba7) (.own 1) (.Ptr (ptr.widen none)) arcBoxInnerU64Ty ∗
                          live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty)
                        iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st19.th _ []
                          (fun vs => iprop(⌜vs = [(.Ptr (ptr.widen none), arcBoxInnerU64Ty)]⌝ ∗
                            live_place_pts_uninit X86_64 pc0.env (stackPlace id7 ba7) (.own 1) arcBoxInnerU64Ty ∗
                            val_valid X86_64 pc0.env (.Ptr (ptr.widen none)) arcBoxInnerU64Ty ∗
                            live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty)) P_bir7 ?_)
                        · iintro ⟨#Hlp7_19, #Hinb_heap, Hp7, Hinner_pts⟩
                          iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                            (F₁ := ci.entryMask) (F₂ := ci.entryMask) st19.th (.Local ⟨mkName 7⟩) _ P_bir7 ?_)
                          · iintro ⟨#Hlp7_19, #Hinb_heap, Hp7, Hinner_pts⟩
                            ihave Hpl7 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st19.th fr19 7 id7 ba7 arcBoxInnerU64Ty arcSz8 arcAl8 hcur19 $$ Hlp7_19
                            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp7 Hinner_pts] Hpl7
                            iintro %p7 %t7 ⟨%hp7, %ht7⟩; subst hp7 ht7
                            iexists (.Ptr (ptr.widen none)), iprop(live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner arcInnerU64Ty ∗
                              live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16)
                            isplitr; · (ipureintro; exact ⟨arc_boxInnerU64_wf, hd_box ci.tid⟩)
                            isplitl [Hp7]; · (dsimp only [stackPlace]; iexact Hp7)
                            isplitl [Hinner_pts]; · (iframe Hinner_pts Hinb_heap)
                            iintro ⟨Hun7, #Hv7, Hinner_pts, _⟩
                            ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st19.th $$ []; · itrivial
                            iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun7 Hinner_pts] Hnil
                            iintro %vs %hvs; subst hvs
                            isplitr; { ipureintro; rfl }; iframe Hun7 Hv7 Hinner_pts
                          · dsimp only [P_bir7]; iframe Hlp7_19 Hinb_heap Hp7 Hinner_pts
                        · isplitl [Hp7 Hinner_pts]; { dsimp only [P_bir7, stackPlace]; iframe Hlp7_19 Hinb_heap Hp7 Hinner_pts }
                          iintro %vs ⟨%hvs, Hun7, #Hv7, Hinner_pts⟩; subst hvs
                          isplitr
                          · ipureintro
                            refine ⟨hbir_wf.1, hbir_wf.2, by ops_fast, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, by ops_fast, fun loc cval cty hm => ?_⟩
                            change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr (ptr.widen none), arcBoxInnerU64Ty)] at hm
                            simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                            exact ⟨arcBoxInnerU64Ty, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, arc_boxInnerU64_wf⟩
                          isplitr; { dsimp only [listSep]; isplitr; { iexact Hv7 }; itrivial }
                          isplitl [Hinner_pts]; { isplitr; { ipureintro; rfl }; iframe Hinner_pts Hinb_heap }
                          iintro %rv19 ⟨%hrv19, Hinner_pts, _⟩ Hp6 %st20 %hsr20; subst hrv19
                          -- Allocate `arcHandle` (`cap = 2, q = 1`) + `arcCredit γ 1` via `CellAndArc.arc_new_alloc`!
                          ihave Hinner_lay := (live_place_pts_arcInner_iff pc0.env rfl ptr (.own 1) 1 vData hptr_al).mp $$ Hinner_pts
                          have hal_lay : ∀ f ∈ arcInnerU64Layout.sizedFields, ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
                              fal.isAligned (ptr.addr + f.1.bytes) = true := by
                            have hsf : arcInnerU64Layout.sizedFields = [(arcInnerCountOff, arcUsizeTy), (arcInnerDataOff, arcU64Ty)] := by ops_fast
                            rw [hsf]; intro f hf fsz fal hfl
                            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
                            rcases hf with rfl | rfl
                            · have hu : arcUsizeTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by decide
                              rw [hu] at hfl; cases hfl
                              have hc0 : arcInnerCountOff.bytes = 0 := by ops_fast
                              simpa [hc0] using hptr_al
                            · rw [arc_u64_layout] at hfl; cases hfl
                              have hd8 : arcInnerDataOff.bytes = 8 := by ops_fast
                              rw [hd8]; exact std_align_isAligned_add arcAl8 arcAl8 ptr.addr 8 hptr_al (by ops_fast) (by ops_fast)
                          ihave Htok_heap := arc_iprop_cast _ (stackSlotTok X86_64 aid .Heap ptr.addr arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign) $$ Htok_heap
                          iapply last_fupd
                          imod (arc_new_alloc arcArcN ⊤ pc0.env ptr arcInnerU64Layout aid 2 [.Int 1, vData] vData
                            (fun _ => iprop(emp)) (by ops_fast) (by ops_fast) hptr_prov (arcInnerU64Layout_wf _) hal_lay
                            (by rw [show arcInnerU64Layout.countIdx = 0 from arcInnerCountIdx_eq]; rfl)
                            (by rw [show arcInnerU64Layout.dataIdx = 1 from arcInnerDataIdx_eq]; rfl)) $$
                            Htok_heap Hinner_lay [] with ⟨%γ, Hhandle, Hcred⟩
                          · itrivial
                          imodintro
                          obtain ⟨fr20, hst20, hfn20, hloc20⟩ := arc_sameRuntime_frame hsr20 hst19
                          have hlocs20 : MainLocals fr20.locals _ := hloc20 ▸ hlocs19
                          -- [20] StorageDead 7 (`uninit`)
                          iapply (arc_step_sd_uninit 7 arcBoxInnerU64Ty arcSz8 arcAl8 fr20 hst20 (hfn20.trans (hfn19.trans hfn18)) hlocs20
                            (by ops_fast) (by ops_fast) arc_boxInnerU64_layout arc_boxInnerU64_wf id7 ba7 (by simp))
                          isplitl [Htok7]; · iexact Htok7
                          isplitl [Hun7]; · (dsimp only [stackPlace]; iexact Hun7)
                          iintro %fr21 %st21 %⟨hfn21, hlocs21, hst21⟩
                          -- [21] _0 := MyArc { ptr: Move _6 }
                          ihave #Hlp0_21 := arc_localPlace_of_allocInfo fr21 0 id0 ba0 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn21]; ops_fast) (hlocs21.get (by simp)) $$ Hinfo0
                          ihave #Hlp6_21 := arc_localPlace_of_allocInfo fr21 6 id6 ba6 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn21]; ops_fast) (hlocs21.get (by simp)) $$ Hinfo6
                          iapply (arc_step_assignMyArcAdt (ctx := ctx) (ci := ci) (st := st21) rfl rfl rfl rfl (by ops_fast) (by ops_fast) (by ops_fast)
                            fr21 hst21 id0 ba0 id6 ba6 ptr hptr_inb0) $$ Hlp0_21 Hlp6_21 [Hun0] [Hp6]
                          · dsimp only [stackPlace]; iexact Hun0
                          · dsimp only [stackPlace]; iexact Hp6
                          iintro Hp0 Hp6 %st22 %hsr22
                          obtain ⟨fr22, hst22, hfn22, hloc22⟩ := arc_sameRuntime_frame hsr22 hst21
                          have hlocs22 : MainLocals fr22.locals _ := hloc22 ▸ hlocs21
                          -- [22..23] StorageDead 6, 2 (`live`)
                          iapply (arc_step_sd_live 6 arcRawPtrTy arcSz8 arcAl8 fr22 hst22 (hfn22.trans hfn21) hlocs22
                            (by ops_fast) (by ops_fast) arc_rawPtr_layout (arc_rawPtr_wf _) id6 ba6 (.Ptr (ptr.widen none)) (by simp))
                          isplitl [Htok6]; · iexact Htok6
                          isplitl [Hp6]; · iexact Hp6
                          iintro %fr23 %st23 %⟨hfn23, hlocs23, hst23⟩
                          iapply (arc_step_sd_live 2 arcBoxInnerU64Ty arcSz8 arcAl8 fr23 hst23 hfn23 hlocs23
                            (by ops_fast) (by ops_fast) arc_boxInnerU64_layout arc_boxInnerU64_wf id2 ba2 (.Ptr (ptr.widen none)) (by simp))
                          isplitl [Htok2]; · iexact Htok2
                          isplitl [Hp2]; · (dsimp only [stackPlace]; iexact Hp2)
                          iintro %fr24 %st24 %⟨hfn24, hlocs24, hst24⟩
                          -- [24] Return
                          have hperm24 : List.Perm fr24.locals.entries
                              ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) ::
                                [(⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) := by
                            rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by ops_fast]
                            exact hlocs24.perm.trans (List.Perm.swap ..)
                          iapply (last_return_entry fr24 (by rw [hst24]; simp)
                            ⟨ba0, some (id0, ())⟩ (.Tuple [.Ptr (ptr.widen none)]) id0 arcSz8 arcAl8
                            [(⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]
                            hperm24 rfl (by rw [hret_ty_eq]; exact arc_myArcU64_layout)
                            (by rw [hret_ty_eq]; exact arc_myArcU64_wf) (by rw [hret_ty_eq]; exact arc_myArcU64_noSafePtrs))
                          isplitl [Htok0]; · iexact Htok0
                          isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
                          isplitl [Htok8 Hp8 Htok1 Hp1]
                          · dsimp only [listSep]
                            isplitl [Htok8 Hp8]
                            · iunfold live_local_slot_res; iexists id8, arcSz1, arcAl1, .Bool
                              isplitr; · (ipureintro; exact ⟨by ops_fast, arc_bool_layout, rfl⟩)
                              isplitl [Htok8]; · iexact Htok8
                              iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Bool false) .Bool); dsimp only [stackPlace]; iexact Hp8
                            isplitl [Htok1 Hp1]
                            · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcU64Ty
                              isplitr; · (ipureintro; exact ⟨by ops_fast, arc_u64_layout, rfl⟩)
                              isplitl [Htok1]; · iexact Htok1
                              iapply (live_place_pts_to_uninit pc0.env _ (.own 1) vData arcU64Ty); dsimp only [stackPlace]; iexact Hp1
                            · itrivial
                          isplitl [Htok]; · iexact Htok
                          iexists aid, ptr, γ
                          isplitr; · (ipureintro; exact ⟨rfl, hptr_pos, hptr_al, hptr_inb16, hptr_inb0, hptr_prov⟩)
                          iframe Hhandle Hcred
                · iintro %lid %lty %⟨hmd, hml, hns⟩
                  rw [hplD2] at hmd; have hlid := PolyPlaceExpr.Local.inj hmd; subst hlid
                  rw [show ctx.mfn.locals.get ⟨mkName 2⟩ = some arcBoxInnerU64Ty from by ops_fast] at hml
                  have hlty := Option.some.inj hml; subst hlty
                  exfalso; rw [arc_boxInnerU64_tyHasSafePtr] at hns; cases hns

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `MyArc<u64>::clone_arc(&self) -> MyArc<u64>` (`FD[9]`),
    calling `fetch_add(1, Ordering::Relaxed)` against `arcInv` + `arcCredit γ 1` and splitting `arcHandle` `q → q.half + q.half`. -/
theorem myArcCloneU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (pl : MrPlace) (aid : AllocId) (ptr : MrThinPtr)
    (cap : Nat) (γ : GName) (q : Qp) (data : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost myArcCloneU64Mfn
        (myArcCloneU64Spec (GF := GF) pc dq pl aid ptr cap γ q data) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc
  subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost myArcCloneU64Mfn
    (myArcCloneU64Spec (GF := GF) pc0 dq pl aid ptr cap γ q data)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := mkMyArcU64InstCtx pc0
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcOpsTbl arcCrate 8 myArcCloneFd
      (myArcCloneFd.body.getD { argCount := 0, locals := [], body := { statements := [] } }) myArcClonePf myArcCloneU64Mfn
      arc_widePtrWf (arc_body_eq_some_getD _ (by arc_kernel_cbv)) (by arc_prove_lowered)
      (checkAstFunInst_sound X86_64 (cert := {}) (by arc_kernel_cbv))
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (myArcCloneU64Spec pc0 dq pl aid ptr cap γ q data) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myArcCloneU64Spec]
  iintro ⟨%⟨ha_eq, _, hpl_meta, hptr_pos, hptr_al8, hptr_inb16, hptr_inb0, _⟩, Hpl, #Hinb_pl, Hhandle, Hcred⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 1 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_ap
  let vData : MrValue := .Int (Int.ofNat data.toNat)
  let D_entry : IProp GF := iprop(live_place_pts X86_64 pc0.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) ∗
    arcCredit γ 1)
  have hd_entry : D_entry ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyArcU64Ty).run) @>
        langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_entry }} := by
    iintro ⟨Hpl, #Hinb, Hh, Hc⟩; rw [arcRefShrMyArcU64_eq]
    ihave Hw := live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
      pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty (.Ref .Immutable arcMyArcU64Pointee)
      arcMyArcU64Pointee arcSz8 arcAl8 rfl (by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl) arc_myArcU64_layout $$ [Hpl]
    · iframe Hpl Hinb
    iapply wpi_wand $$ Hw; iintro %_ ⟨Hpl, _⟩; dsimp only [D_entry]; iframe Hpl Hinb Hh Hc
  iexists D_entry
  isplitr; · (ipureintro; exact ⟨arcRefShrMyArcU64Ty, by ops_fast, arc_refShrMyArcU64_wf, rfl, Or.inr hd_entry, trivial⟩)
  isplitl [Hpl Hhandle Hcred]; · (dsimp only [D_entry]; iframe Hpl Hinb_pl Hhandle Hcred)
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hpl, _, Hhandle, Hcred⟩
  have hret_ty_eq : ci.callee_ret_ty = arcMyArcU64Ty := by
    have h := ci.hret_ty
    change myArcCloneU64Mfn.locals.get myArcCloneU64Mfn.ret = some ci.callee_ret_ty at h
    rw [show myArcCloneU64Mfn.locals.get myArcCloneU64Mfn.ret = some arcMyArcU64Ty from by ops_fast] at h
    exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_myArcU64_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  ihave Hun0 := arc_iprop_cast _ (live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ba0) (.own 1) arcMyArcU64Ty) $$ Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz8 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := by ops_fast
  ihave Ha₁ := live_frame_args_pts_1 hmfn_args pc0.env fr0 p1 (.Ptr pl.ptr) arcRefShrMyArcU64Ty $$ Hargs
  iunfold live_frame_arg_pts at Ha₁
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  have hcty1 : cty1 = arcRefShrMyArcU64Ty := by
    rw [hfn0, show ctx.mfn.locals.get ⟨mkName 1⟩ = some arcRefShrMyArcU64Ty from by ops_fast] at hfty1
    exact (Option.some.inj hfty1).symm
  subst hcty1; rw [arc_refShrMyArcU64_layout] at hlay1; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
  ihave Hp1 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty) $$ Hp1
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by ops_fast, hmfn_args] at hperm0
    exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by ops_fast)); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1..3] StorageLive 6, 2, 3
  iapply (arc_step_sl 6 arcRawPtrTy arcSz8 arcAl8 fr0 hst1_th hfn0 hlocs0 (by ops_fast) (by ops_fast)
    arc_rawPtr_layout (arc_rawPtr_wf _) (by ops_fast))
  iintro %id6 %ba6 %fr1 %st2 %⟨_, _, _, hfn1, hlocs1, hst2⟩ Htok6 Hun6 #Hinfo6
  iapply (arc_step_sl 2 arcUsizeTy arcSz8 arcAl8 fr1 hst2 hfn1 hlocs1 (by ops_fast) (by ops_fast)
    (by ops_fast) (arc_u64_wf _) (by ops_fast))
  iintro %id2 %ba2 %fr2 %st3 %⟨_, _, _, hfn2, hlocs2, hst3⟩ Htok2 Hun2 #Hinfo2
  iapply (arc_step_sl 3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 fr2 hst3 hfn2 hlocs2 (by ops_fast) (by ops_fast)
    arc_refShrAtomicUsize_layout arc_refShrAtomicUsize_wf (by ops_fast))
  iintro %id3 %ba3 %fr3 %st4 %⟨_, _, _, hfn3, hlocs3, hst4⟩ Htok3 Hun3 #Hinfo3
  -- [4] _6 := Copy((*_1).0)
  ihave #Hlp6_4 := arc_localPlace_of_allocInfo fr3 6 id6 ba6 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn3]; ops_fast) (hlocs3.get (by simp)) $$ Hinfo6
  ihave #Hlp1_4 := arc_localPlace_of_allocInfo fr3 1 id1 ba1 arcRefShrMyArcU64Ty arcSz8 arcAl8 (by rw [hfn3]; ops_fast) (hlocs3.get (by simp)) $$ Hinfo1
  iapply (arc_step_copyPtrFromRefMyArc (ctx := ctx) (ci := ci) (st := st4) rfl rfl rfl rfl (by ops_fast) rfl (by ops_fast) (by ops_fast)
    fr3 hst4 id6 ba6 id1 ba1 pl dq hpl_meta ptr hptr_inb0) $$ Hlp6_4 Hlp1_4 Hun6 Hp1 Hpl Hinb_pl
  iintro Hp6 Hp1 Hpl %st5 %hsr5
  obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4
  have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs3
  -- [5] _3 := &((*_6).0)
  ihave #Hlp3_5 := arc_localPlace_of_allocInfo fr5 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 (by rw [hfn5, hfn3]; ops_fast) (hlocs5.get (by simp)) $$ Hinfo3
  ihave #Hlp6_5 := arc_localPlace_of_allocInfo fr5 6 id6 ba6 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn5, hfn3]; ops_fast) (hlocs5.get (by simp)) $$ Hinfo6
  iapply (arc_step_refCountFieldDerefRaw (ctx := ctx) (ci := ci) (st := st5) rfl rfl rfl rfl (by ops_fast) (by ops_fast) (by ops_fast)
    fr5 hst5 id3 ba3 id6 ba6 aid ptr cap γ q vData hptr_pos hptr_al8 hptr_inb16) $$
    Hlp3_5 Hlp6_5 Hun3 Hp6 Hhandle
  iintro Hp3 Hp6 Hhandle %st6 %hsr6
  obtain ⟨fr6, hst6, hfn6, hloc6⟩ := arc_sameRuntime_frame hsr6 hst5
  have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
  -- [6..7] StorageLive 4 (`arcOrderingTy`), _4 := Ordering::Relaxed (`vid = 0`)
  iapply (arc_step_sl 4 arcOrderingTy arcSz1 arcAl1 fr6 hst6 (hfn6.trans (hfn5.trans hfn3)) hlocs6 (by ops_fast) (by ops_fast)
    arc_ordering_layout arc_ordering_wf (by ops_fast))
  iintro %id4 %ba4 %fr7 %st7 %⟨_, _, _, hfn7, hlocs7, hst7⟩ Htok4 Hun4 #Hinfo4
  ihave #Hlp4_7 := arc_localPlace_of_allocInfo fr7 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 (by rw [hfn7]; ops_fast) (hlocs7.get (by simp)) $$ Hinfo4
  iapply (arc_step_assignOrdering (ctx := ctx) (ci := ci) (st := st7) rfl rfl rfl rfl rfl (Or.inl rfl) (by ops_fast)
    fr7 hst7 id4 ba4) $$ Hlp4_7 Hun4
  iintro Hp4 %st8 %hsr8
  ihave Hp4 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Variant 0 (.Tuple [])) arcOrderingTy) $$ Hp4
  obtain ⟨fr8, hst8, hfn8, hloc8⟩ := arc_sameRuntime_frame hsr8 hst7
  have hlocs8 : MainLocals fr8.locals _ := hloc8 ▸ hlocs7
  -- [8] Call _2 := AtomicUsize::fetch_add(Move _3, Const 1, Move _4) (`FD[20]`)
  have hfa_get : pc0.env.prog.functions.get fetchAddName = some fetchAddMfn := by ops_fast
  have hfa_wf := function_wf_of_initOk arcMonoProg_initOk hfa_get
  iapply (Iris.BI.later_intro.trans (last_call_live_local_uninit (lid := 2) rfl ?_
    arcUsizeTy ⟨ba2, some (id2, ())⟩ (by ops_fast) (arc_u64_wf _) arc_u64_noSafePtrs
    ⟨fr8, by rw [hst8]; simp, hlocs8.get (by simp)⟩
    _ rfl (regularDirectCall_of_funId ctx) ?_
    (fun args => iprop(
      ⌜args = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
        (.Int 1, arcUsizeTy), (.Variant 0 (.Tuple []), arcOrderingTy)]⌝ ∗
      arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) ∗ arcCredit γ 1))
    (fun rv => iprop(∃ oldCount : Nat,
      ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧
        arcUsizeInt.canRepresent (Int.ofNat oldCount) = true⌝ ∗
      arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q.half vData (fun _ => iprop(emp)) ∗
      arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q.half vData (fun _ => iprop(emp))))
    _ (BIBase.Entails.refl _)))
  { ops_fast }
  { intro callee fnName hfp hci
    rw [arc_callee_eq_of_funId (fid := 20) fetchAddName hfp hci]
    exact hfn_dom fetchAddName fetchAddMfn hfa_get }
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
  have hfn_eq : fnName = fetchAddName := arc_callee_eq_of_funId (fid := 20) fetchAddName hfp hci
  subst hfn_eq; rw [hfa_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
  have hcc : cc = .Rust := by cases cc with | Rust => rfl | C => exact absurd habi (by ops_fast)
  subst hcc
  rcases cargs with _ | ⟨ca0, _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca0, hca1, hca2⟩
  cases ca0 with
  | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca0; revert hca0; simp [packedSubsliceInfoAny?]
  | InPlace pp0 =>
    cases ca1 with
    | InPlace _ => exfalso; dsimp only [checkCallArgLowers] at hca1; cases hca1
    | ByValue pv1 =>
      cases ca2 with
      | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca2; revert hca2; simp [packedSubsliceInfoAny?]
      | InPlace pp2 =>
        dsimp only [checkCallArgLowers] at hca0 hca1 hca2; simp only [Bool.and_eq_true] at hca0 hca2
        obtain ⟨pt_u, hpv1, hty_u⟩ := arc_opLowers_constInt hca1; subst hpv1
        have hr_u := resolvePolyTy_of_tyLowers_fast (env := ctx.κ.monoEnv) (hlow := hty_u) (expectedTy := arcUsizeTy) (by ops_fast)
        rw [arc_placeLowers_local hca0.2, arc_placeLowers_local hca2.2] at hargs_i
        cases hargs_i with
        | cons ha0 h1 =>
          cases h1 with
          | cons ha1 h2 =>
            cases h2 with
            | cons ha2 hnil =>
              cases hnil with | nil =>
              cases ha0 with | inPlace _ mp0 hpi0 =>
              cases ha1 with | byValue _ mv1 hvi1 =>
              cases ha2 with | inPlace _ mp2 hpi2 =>
              rw [arc_placeInst_local hpi0, arc_valueInst_constInt hr_u rfl hvi1, arc_placeInst_local hpi2]
              isplitr; · iapply (fetchAddMfn_live_fn_spec pc0.env rfl TermPost hfn_dom aid ptr cap γ q vData (fun _ => iprop(emp)) hptr_al8)
              isplitl [Hun2]; · (dsimp only [stackPlace]; iexact Hun2)
              have hcur8 : st8.th.curFrame = .ret fr8 := by rw [hst8]; exact Thread.curFrame_append_singleton ..
              ihave #Hlp3_8 := arc_localPlace_of_allocInfo fr8 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 (by rw [hfn8, hfn7]; ops_fast) (hlocs8.get (by simp)) $$ Hinfo3
              ihave #Hlp4_8 := arc_localPlace_of_allocInfo fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 (by rw [hfn8, hfn7]; ops_fast) (hlocs8.get (by simp)) $$ Hinfo4
              have hd_atom : arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) ⊢@{IProp GF}
                  WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)) arcRefShrAtomicUsizeTy).run) @>
                    langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤
                    {{ fun () => arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) }} := by
                rw [arcRefShrAtomicUsize_eq]
                exact iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
                  ((arcInnerU64Layout.countPtr ptr).widen none) (.Ref .Immutable arcAtomicUsizePointee)
                  arcAtomicUsizePointee arcSz8 _ _ rfl (by rw [arcAtomicUsizePointee_layout]; rfl)
                  (arcHandle_count_inbounds_vs arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData
                    (fun _ => iprop(emp)) arcSz8 arcAl8 (by ops_fast) arcInnerCountFit)
              let P_fa0 : IProp GF := iprop(localPlace X86_64 fr8 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 ∗
                localPlace X86_64 fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 ∗
                live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)) arcRefShrAtomicUsizeTy ∗
                live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Variant 0 (.Tuple [])) arcOrderingTy ∗
                arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)))
              let P_fa1 : IProp GF := iprop(localPlace X86_64 fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 ∗
                live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Variant 0 (.Tuple [])) arcOrderingTy)
              let Q_fa2 : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun vs => iprop(⌜vs = [(.Variant 0 (.Tuple []), arcOrderingTy)]⌝ ∗
                live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) arcOrderingTy ∗ val_valid X86_64 pc0.env (.Variant 0 (.Tuple [])) arcOrderingTy)
              let Q_fa1 : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun vs => iprop(⌜vs = [(.Int 1, .Int arcUsizeInt), (.Variant 0 (.Tuple []), arcOrderingTy)]⌝ ∗
                live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) arcOrderingTy ∗ val_valid X86_64 pc0.env (.Variant 0 (.Tuple [])) arcOrderingTy)
              let Q_fa0 : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun vs =>
                iprop(⌜vs = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy), (.Int 1, .Int arcUsizeInt), (.Variant 0 (.Tuple []), arcOrderingTy)]⌝ ∗
                  live_place_pts_uninit X86_64 pc0.env (stackPlace id3 ba3) (.own 1) arcRefShrAtomicUsizeTy ∗
                  live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) arcOrderingTy ∗
                  arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) ∗
                  val_valid X86_64 pc0.env (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)) arcRefShrAtomicUsizeTy ∗
                  val_valid X86_64 pc0.env (.Variant 0 (.Tuple [])) arcOrderingTy)
              iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st8.th _ _ Q_fa0 P_fa0 ?_)
              · iintro ⟨#Hlp3_8, #Hlp4_8, Hp3, Hp4, Hhandle⟩
                iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  (F₁ := ci.entryMask) (F₂ := ci.entryMask) st8.th (.Local ⟨mkName 3⟩) _ P_fa0 ?_)
                · iintro ⟨#Hlp3_8, #Hlp4_8, Hp3, Hp4, Hhandle⟩
                  ihave Hpl3 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st8.th fr8 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 hcur8 $$ Hlp3_8
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp3 Hp4 Hhandle] Hpl3
                  iintro %p3 %t3 ⟨%hp3, %ht3⟩; subst hp3 ht3
                  iexists (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)),
                    (arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)))
                  isplitr; · (ipureintro; exact ⟨arc_refShrAtomicUsize_wf, hd_atom⟩)
                  isplitl [Hp3]; · (dsimp only [stackPlace]; iexact Hp3)
                  isplitl [Hhandle]; · iexact Hhandle
                  iintro ⟨Hun3, #Hv3, Hhandle⟩
                  iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st8.th _ _ Q_fa1 P_fa1 ?_)
                  · iintro ⟨#Hlp4_8, Hp4⟩; iapply larg_byValue
                    ihave Hc1 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                      (E := ⊤) (F := ci.entryMask) st8.th 1 (.Int arcUsizeInt) $$ []; · itrivial
                    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp4] Hc1
                    iintro %v1 %t1 ⟨%hv1, %ht1⟩; subst hv1 ht1
                    iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st8.th _ [] Q_fa2 P_fa1 ?_)
                    · iintro ⟨#Hlp4_8, Hp4⟩
                      iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                        (F₁ := ci.entryMask) (F₂ := ci.entryMask) st8.th (.Local ⟨mkName 4⟩) _ P_fa1 ?_)
                      · iintro ⟨#Hlp4_8, Hp4⟩
                        ihave Hpl4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st8.th fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 hcur8 $$ Hlp4_8
                        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp4] Hpl4
                        iintro %p4 %t4 ⟨%hp4, %ht4⟩; subst hp4 ht4
                        iexists (.Variant 0 (.Tuple []))
                        isplitr; · (ipureintro; exact ⟨arc_ordering_wf, arc_ordering_noSafePtrs⟩)
                        isplitl [Hp4]; · (dsimp only [stackPlace]; iexact Hp4)
                        iintro ⟨Hun4, #Hv4⟩
                        ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st8.th $$ []; · itrivial
                        iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun4] Hnil
                        iintro %vs %hvs; subst hvs; isplitr; { ipureintro; rfl }; iframe Hun4 Hv4
                      · dsimp only [P_fa1]; iframe Hlp4_8 Hp4
                    · isplitl [Hp4]; { dsimp only [P_fa1]; iframe Hlp4_8 Hp4 }
                      iintro %vs ⟨%hvs, Hun4, #Hv4⟩; subst hvs; isplitr; { ipureintro; rfl }; iframe Hun4 Hv4
                  · isplitl [Hp4]; { dsimp only [P_fa1]; iframe Hlp4_8 Hp4 }
                    iintro %vs ⟨%hvs, Hun4, #Hv4⟩; subst hvs; isplitr; { ipureintro; rfl }
                    iframe Hun3 Hun4 Hhandle Hv3 Hv4
                · dsimp only [P_fa0]; iframe Hlp3_8 Hlp4_8 Hp3 Hp4 Hhandle
              · isplitl [Hp3 Hp4 Hhandle]; { dsimp only [P_fa0]; iframe Hlp3_8 Hlp4_8 Hp3 Hp4 Hhandle }
                iintro %vs ⟨%hvs, Hun3, Hun4, Hhandle, #Hv3, #Hv4⟩; subst hvs
                isplitr
                · ipureintro
                  refine ⟨hfa_wf.1, hfa_wf.2, by ops_fast, by ops_fast, by ops_fast, by ops_fast, fun loc cval cty hm => ?_⟩
                  change (loc, cval, cty) ∈
                    [(⟨mkName 1⟩, .Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
                     (⟨mkName 2⟩, .Int 1, arcUsizeTy),
                     (⟨mkName 3⟩, .Variant 0 (.Tuple []), arcOrderingTy)] at hm
                  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                  · exact ⟨arcRefShrAtomicUsizeTy, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, arc_refShrAtomicUsize_wf⟩
                  · exact ⟨arcUsizeTy, by ops_fast, by ops_fast, arc_u64_wf _⟩
                  · exact ⟨arcOrderingTy, by ops_fast, checkAbiCompat_arcOrdering, arc_ordering_wf⟩
                isplitr
                · dsimp only [listSep]
                  isplitr; · iexact Hv3
                  isplitr; { iapply (show ⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 1) (.Int arcUsizeInt) from by unfold val_valid; ipureintro; decide) }
                  isplitr; · iexact Hv4
                  itrivial
                isplitl [Hhandle Hcred]; { isplitr; { ipureintro; rfl }; iframe Hhandle Hcred }
                iintro %rv ⟨%oldCount, %⟨hrv, _, _, _⟩, Hh1, Hh2⟩ Hp2 %st9 %hsr9; subst hrv
                obtain ⟨fr9, hst9, hfn9, hloc9⟩ := arc_sameRuntime_frame hsr9 hst8
                have hlocs9 : MainLocals fr9.locals _ := hloc9 ▸ hlocs8
                -- [9..11] StorageDead 4 (`uninit`), 3 (`uninit`), 2 (`live`)
                iapply (arc_step_sd_uninit 4 arcOrderingTy arcSz1 arcAl1 fr9 hst9 (hfn9.trans (hfn8.trans hfn7)) hlocs9
                  (by ops_fast) (by ops_fast) arc_ordering_layout arc_ordering_wf id4 ba4 (by simp))
                isplitl [Htok4]; · iexact Htok4
                isplitl [Hun4]; · (dsimp only [stackPlace]; iexact Hun4)
                iintro %fr10 %st10 %⟨hfn10, hlocs10, hst10⟩
                iapply (arc_step_sd_uninit 3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 fr10 hst10 hfn10 hlocs10
                  (by ops_fast) (by ops_fast) arc_refShrAtomicUsize_layout arc_refShrAtomicUsize_wf id3 ba3 (by simp))
                isplitl [Htok3]; · iexact Htok3
                isplitl [Hun3]; · (dsimp only [stackPlace]; iexact Hun3)
                iintro %fr11 %st11 %⟨hfn11, hlocs11, hst11⟩
                iapply (arc_step_sd_live 2 arcUsizeTy arcSz8 arcAl8 fr11 hst11 hfn11 hlocs11
                  (by ops_fast) (by ops_fast) (by ops_fast) (arc_u64_wf _) id2 ba2 (.Int (Int.ofNat oldCount)) (by simp))
                isplitl [Htok2]; · iexact Htok2
                isplitl [Hp2]; · (dsimp only [stackPlace]; iexact Hp2)
                iintro %fr12 %st12 %⟨hfn12, hlocs12, hst12⟩
                -- [12] StorageLive 5 (`arcRawPtrTy`)
                iapply (arc_step_sl 5 arcRawPtrTy arcSz8 arcAl8 fr12 hst12 hfn12 hlocs12 (by ops_fast) (by ops_fast)
                  arc_rawPtr_layout (arc_rawPtr_wf _) (by ops_fast))
                iintro %id5 %ba5 %fr13 %st13 %⟨_, _, _, hfn13, hlocs13, hst13⟩ Htok5 Hun5 #Hinfo5
                -- [13] _5 := Copy((*_1).0)
                ihave #Hlp5_13 := arc_localPlace_of_allocInfo fr13 5 id5 ba5 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn13]; ops_fast) (hlocs13.get (by simp)) $$ Hinfo5
                ihave #Hlp1_13 := arc_localPlace_of_allocInfo fr13 1 id1 ba1 arcRefShrMyArcU64Ty arcSz8 arcAl8 (by rw [hfn13]; ops_fast) (hlocs13.get (by simp)) $$ Hinfo1
                iapply (arc_step_copyPtrFromRefMyArc (ctx := ctx) (ci := ci) (st := st13) rfl rfl rfl rfl (by ops_fast) rfl (by ops_fast) (by ops_fast)
                  fr13 hst13 id5 ba5 id1 ba1 pl dq hpl_meta ptr hptr_inb0) $$ Hlp5_13 Hlp1_13 Hun5 Hp1 Hpl Hinb_pl
                iintro Hp5 Hp1 Hpl %st14 %hsr14
                obtain ⟨fr14, hst14, hfn14, hloc14⟩ := arc_sameRuntime_frame hsr14 hst13
                have hlocs14 : MainLocals fr14.locals _ := hloc14 ▸ hlocs13
                -- [14] _0 := MyArc { ptr: Move _5 }
                ihave #Hlp0_14 := arc_localPlace_of_allocInfo fr14 0 id0 ba0 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn14, hfn13]; ops_fast) (hlocs14.get (by simp)) $$ Hinfo0
                ihave #Hlp5_14 := arc_localPlace_of_allocInfo fr14 5 id5 ba5 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn14, hfn13]; ops_fast) (hlocs14.get (by simp)) $$ Hinfo5
                iapply (arc_step_assignMyArcAdt (ctx := ctx) (ci := ci) (st := st14) rfl rfl rfl rfl (by ops_fast) (by ops_fast) (by ops_fast)
                  fr14 hst14 id0 ba0 id5 ba5 ptr hptr_inb0) $$ Hlp0_14 Hlp5_14 Hun0 Hp5
                iintro Hp0 Hp5 %st15 %hsr15
                obtain ⟨fr15, hst15, hfn15, hloc15⟩ := arc_sameRuntime_frame hsr15 hst14
                have hlocs15 : MainLocals fr15.locals _ := hloc15 ▸ hlocs14
                -- [15] StorageDead 5 (`live`)
                iapply (arc_step_sd_live 5 arcRawPtrTy arcSz8 arcAl8 fr15 hst15 (hfn15.trans (hfn14.trans hfn13)) hlocs15
                  (by ops_fast) (by ops_fast) arc_rawPtr_layout (arc_rawPtr_wf _) id5 ba5 (.Ptr (ptr.widen none)) (by simp))
                isplitl [Htok5]; · iexact Htok5
                isplitl [Hp5]; · iexact Hp5
                iintro %fr16 %st16 %⟨hfn16, hlocs16, hst16⟩
                -- [16] Return
                have hperm16 : List.Perm fr16.locals.entries
                    ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) ::
                      [(⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) := by
                  rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by ops_fast]
                  exact hlocs16.perm.trans (List.Perm.swap ..)
                iapply (last_return_entry fr16 (by rw [hst16]; simp)
                  ⟨ba0, some (id0, ())⟩ (.Tuple [.Ptr (ptr.widen none)]) id0 arcSz8 arcAl8
                  [(⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]
                  hperm16 rfl (by rw [hret_ty_eq]; exact arc_myArcU64_layout)
                  (by rw [hret_ty_eq]; exact arc_myArcU64_wf) (by rw [hret_ty_eq]; exact arc_myArcU64_noSafePtrs))
                isplitl [Htok0]; · iexact Htok0
                isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
                isplitl [Htok6 Hp6 Htok1 Hp1]
                · dsimp only [listSep]
                  isplitl [Htok6 Hp6]
                  · iunfold live_local_slot_res; iexists id6, arcSz8, arcAl8, arcRawPtrTy
                    isplitr; · (ipureintro; exact ⟨by ops_fast, arc_rawPtr_layout, rfl⟩)
                    isplitl [Htok6]; · iexact Htok6
                    iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy); dsimp only [stackPlace]; iexact Hp6
                  isplitl [Htok1 Hp1]
                  · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcRefShrMyArcU64Ty
                    isplitr; · (ipureintro; exact ⟨by ops_fast, arc_refShrMyArcU64_layout, rfl⟩)
                    isplitl [Htok1]; · iexact Htok1
                    iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty); dsimp only [stackPlace]; iexact Hp1
                  · itrivial
                isplitl [Htok]; · iexact Htok
                isplitr; · (ipureintro; rfl)
                iframe Hpl Hinb_pl Hh1 Hh2

arc_def_sb myArcDropSb myArcDrop_hsb := myArcDropFd

private theorem myArcDrop_lowered : AstFunLowered arcCrate 8 arcProgBundle myArcDropFd myArcDropPf := by
  arc_prove_lowered

private theorem myArcDrop_inst : AstFunInst X86_64 arcProgBundle arcMonoProg arcOpsTbl myArcDropPf myArcU64Env myArcDropU64Mfn :=
  checkAstFunInst_sound X86_64 (cert := {}) (by arc_kernel_cbv)

@[reducible] private noncomputable def myArcDropLoopBlk : MiniRust.LLBC.Block :=
  match (myArcDropSb.body.statements[9]? : Option MiniRust.LLBC.Statement) with
  | some (.Loop blk) => blk
  | _ => { statements := [] }

@[reducible] private noncomputable def myArcDropFallthroughStmts : List MiniRust.LLBC.Statement :=
  myArcDropLoopBlk.statements.drop 7

@[reducible] private noncomputable def myArcDropBox9Fp : MiniRust.LLBC.FnPtr :=
  match (myArcDropLoopBlk.statements[20]? : Option MiniRust.LLBC.Statement) with
  | some (.Drop _ fp _ _) => fp
  | _ => { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := [] } }

private def myArcDropBox9Fref : PolyFunRef :=
  match findDropCalleeInFun myArcDropPf with
  | some (.Fun fr) => fr
  | _ => { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }

private theorem myArcDrop_box9_needsDrop :
    ∀ callee rc, FnPtrLowers arcCrate 8 arcProgBundle myArcDropBox9Fp callee →
      resolveCalleeFull? X86_64 arcProgBundle myArcU64Env callee = .ok rc →
      dropCalleeNeedsDropTotal? X86_64 arcProgBundle myArcU64Env callee rc = .ok true :=
  dropCalleeNeedsDrop_of_uniqueFun (fref0 := myArcDropBox9Fref) (by arc_kernel_cbv)

private theorem myArcDrop_box9_metaKind_none {ptD : PolyTyId} {mkD : PointerMetaKind}
    (htyD20 : TyLowers arcCrate 8 arcProgBundle
      (((myArcDropSb.locals[9]?).map (·.ty)).getD myArcDropFd.signature.output) ptD)
    (hmkD20 : resolveMetaKind? X86_64 arcProgBundle myArcU64Env ptD = .ok mkD) :
    mkD = .None := by
  cases mkD with
  | None => rfl
  | _ =>
    exfalso
    let ty9 : MiniRust.LLBC.Ty :=
      ((myArcDropSb.locals[9]?).map (·.ty)).getD myArcDropFd.signature.output
    have hlow9 : TyLowers arcCrate 8 arcProgBundle ty9 ptD := htyD20
    have hloop : polyTypesScanLoop (fun idx d =>
        if polyTyHeadFilter ty9 d then
          if checkTyLowers arcCrate 8 arcProgBundle ty9 idx then
            resolveMetaKind? X86_64 arcProgBundle myArcU64Env idx == .ok .None
          else true
        else true) 0 arcProgBundle.polyTypes.toList = true := by
      arc_kernel_cbv
    have hscan : ∀ (ds : List PolyTyDef) (base i : Nat) (d : PolyTyDef),
        polyTypesScanLoop (fun idx d =>
          if polyTyHeadFilter ty9 d then
            if checkTyLowers arcCrate 8 arcProgBundle ty9 idx then
              resolveMetaKind? X86_64 arcProgBundle myArcU64Env idx == .ok .None
            else true
          else true) base ds = true →
        ds[i]? = some d →
        (if polyTyHeadFilter ty9 d then
          if checkTyLowers arcCrate 8 arcProgBundle ty9 (base + i) then
            resolveMetaKind? X86_64 arcProgBundle myArcU64Env (base + i) == .ok .None
          else true
        else true) = true := by
      intro ds
      induction ds with
      | nil => intro _ _ _ _ hg; simp at hg
      | cons hd tl ih =>
        intro base i d hl hg
        simp only [polyTypesScanLoop, Bool.and_eq_true] at hl
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst hg; simpa using hl.1
        | succ j =>
          simp only [List.getElem?_cons_succ] at hg
          have h := ih (base + 1) j d hl.2 hg
          rwa [show base + 1 + j = base + (j + 1) by omega] at h
    cases hget : arcProgBundle.polyTypes[ptD]? with
    | none =>
      dsimp only [TyLowers, checkTyLowers] at hlow9
      rw [checkTyLowersAux.eq_def] at hlow9; simp [hget] at hlow9
    | some d =>
      have hgetL : arcProgBundle.polyTypes.toList[ptD]? = some d := by
        rw [Array.getElem?_toList]; exact hget
      have hp := hscan arcProgBundle.polyTypes.toList 0 ptD d hloop hgetL
      rw [Nat.zero_add, polyTyHeadFilter_of_tyLowers hlow9 hget,
        show checkTyLowers arcCrate 8 arcProgBundle ty9 ptD = true from hlow9] at hp
      simp only [↓reduceIte] at hp
      rw [hmkD20] at hp; cases hp

private theorem myArcDropU64_fallthrough {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (g_ptrs : SpecMap GlobalName MrThinPtr) (f_ptrs : SpecMap FnName MrThinPtr)
    (v_ptrs : SpecMap VTableName MrThinPtr) (out err : DynWrite)
    (ov : OracleValid X86_64 arcMonoProg arcProgBundle)
    (ptw : BundlePolyTysWf X86_64 arcMonoProg arcProgBundle)
    (oe : ∀ declId, OracleDeclExactNonLegacy X86_64 arcMonoProg arcProgBundle declId)
    (ncs : OracleNoCycleStubs arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, arcMonoProg.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid
        ({ prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err } : GlobalEnv (BasicMem X86_64))
        fnName fnPtr)
    (aid : AllocId) (ptr : MrThinPtr) (_cap : Nat) (γ : GName) (data : UInt64)
    (hptr_pos : 0 < ptr.addr) (hptr_al8 : arcAl8.isAligned ptr.addr = true)
    (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_prov : ptr.provenance = some (aid, ()))
    (ci : AstCallerInfo X86_64
      (let pc0 : ProgCtx X86_64 :=
        { bundle := arcProgBundle
          env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
          oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
       AstFunCtx.mk (mkMyArcU64InstCtx pc0) arcOpsTbl arcCrate 8 myArcDropFd myArcDropSb myArcDropPf myArcDropU64Mfn
         arc_widePtrWf myArcDrop_hsb myArcDrop_lowered myArcDrop_inst))
    (post : LAstPost X86_64 GF) (cont : Thread (BasicMem X86_64) → IProp GF)
    (id0 : AllocId) (ba0 : Address) (id1 : AllocId) (ba1 : Address)
    (hpos1 : 0 < ba1) (hal1 : arcAl8.isAligned ba1 = true)
    (hinb1_8 : SpecInt.inBounds (ba1 + arcSz8.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (id11 : AllocId) (ba11 : Address) (id2 : AllocId) (ba2 : Address)
    (id5 : AllocId) (ba5 : Address) (id6 : AllocId) (ba6 : Address)
    (prev : Nat) (frL6 : StackFrame (BasicMem X86_64)) (thL6 : Thread (BasicMem X86_64))
    (hstL6 : thL6 = { stack := (ci.callers ++ [ci.caller_fr]) ++ [frL6], state := .Enabled, unwind_payloads := ci.up })
    (hfnL6_mfn : frL6.func = myArcDropU64Mfn)
    (hlocsL6 : MainLocals frL6.locals
      [(⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩), (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩),
       (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩), (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩),
       (⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) :
    let pc0 : ProgCtx X86_64 :=
      { bundle := arcProgBundle
        env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
        oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
    let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
      AstFunCtx.mk (mkMyArcU64InstCtx pc0) arcOpsTbl arcCrate 8 myArcDropFd myArcDropSb myArcDropPf myArcDropU64Mfn
        arc_widePtrWf myArcDrop_hsb myArcDrop_lowered myArcDrop_inst
    let vData : MrValue := .Int (Int.ofNat data.toNat)
    let DropRes : IProp GF := iprop(
      if prev = 1 then
        stackSlotTok X86_64 aid .Heap ptr.addr arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign ∗
        live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1)
          (.Tuple (if arcInnerU64Layout.countIdx = 0 then [.Int 0, vData] else [vData, .Int 0]))
          arcInnerU64Layout.innerTy ∗
        ▷ emp
      else arcCredit γ 1)
    let Q_after : Thread (BasicMem X86_64) → IProp GF := fun th_b => iprop(
      ∃ (fr_b : StackFrame (BasicMem X86_64)) (id5' : AllocId) (ba5' : Address),
        ⌜th_b = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_b], state := .Enabled, unwind_payloads := ci.up } ∧ fr_b.func = ctx.mfn ∧
          MainLocals fr_b.locals [(⟨mkName 5⟩, ⟨ba5', some (id5', ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩),
            (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩), (⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]⌝ ∗
        stackSlotTok X86_64 id5' .Stack ba5' arcSz1 arcAl1 ∗ live_place_pts X86_64 pc0.env (stackPlace id5' ba5') (.own 1) (.Bool (decide (prev = 1))) .Bool ∗
        stackSlotTok X86_64 id2 .Stack ba2 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy ∗
        stackSlotTok X86_64 id11 .Stack ba11 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id11 ba11) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
        stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
        stackSlotTok X86_64 id0 .Stack ba0 arcSz0 arcAl1 ∗ live_place_pts X86_64 pc0.env (stackPlace id0 ba0) (.own 1) unitValue arcUnitTy)
    let Q_join : Thread (BasicMem X86_64) → IProp GF := fun th_j => iprop(⌜prev = 1 ∧ Thread.SameRuntime thL6 th_j⌝ ∗
      stackSlotTok X86_64 id6 .Stack ba6 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id6 ba6) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy ∗
      stackSlotTok X86_64 id5 .Stack ba5 arcSz1 arcAl1 ∗ live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (.Bool (decide (prev = 1))) .Bool ∗
      stackSlotTok X86_64 id2 .Stack ba2 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy ∗
      stackSlotTok X86_64 id11 .Stack ba11 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id11 ba11) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
      stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
      stackSlotTok X86_64 id0 .Stack ba0 arcSz0 arcAl1 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ba0) (.own 1) arcUnitTy ∗ DropRes);
    iprop(alloc_info (T := X86_64) id0 .Stack ba0 arcSz0 arcAl1 ∗
      alloc_info (T := X86_64) id1 .Stack ba1 arcSz8 arcAl8 ∗
      arcStaticCacheInv pc0.env) ⊢@{IProp GF}
      □ (∀ th_br (stL7 : AstState X86_64 ctx ci myArcDropFallthroughStmts),
        ⌜Thread.SameRuntime th_br stL7.th⌝ -∗ Q_join th_br -∗
        LAstWP ctx ci TermPost ci.entryMask myArcDropFallthroughStmts (astLoopPost ci post cont Q_after) stL7) := by
  intro pc0 ctx vData DropRes Q_after Q_join
  iintro ⟨#Hinfo0, #Hinfo1, #Hcache⟩; imodintro
  iintro %th_br %stL7 %hsr_j ⟨%⟨hp_eq1, hsr_6j⟩, Htok6, Hp6, Htok5, Hp5, Htok2, Hp2, Htok11, Hp11, Htok1, Hp1, Htok0, Hun0, HdropRes⟩
  obtain ⟨frL7, hstL7, hfnL7, hlocL7⟩ := arc_sameRuntime_frame (hsr_6j.trans hsr_j) hstL6
  have hlocsL7 : MainLocals frL7.locals _ := hlocL7 ▸ hlocsL6
  icases (show DropRes ⊢@{IProp GF}
      stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
      live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) (.Tuple [.Int 0, vData]) arcInnerU64Layout.innerTy from by
    dsimp only [DropRes]; simp only [hp_eq1, ↓reduceIte, arcInnerU64Layout_size, arcInnerU64Layout_align,
      show arcInnerU64Layout.countIdx = 0 from arcInnerCountIdx_eq]
    iintro ⟨Ht, Hl, _⟩; iframe Ht Hl) $$ HdropRes with ⟨Htok_heap, Hinner_lay⟩
  ihave Hinner_raw := (live_place_pts_arcInner_iff pc0.env rfl ptr (.own 1) 0 vData hptr_al8).mpr $$ Hinner_lay
  icases stackSlotTok_to_live_place_inbounds (GF := GF) aid .Heap ptr.addr arcSz16 arcAl8 $$ Htok_heap with ⟨Htok_heap, #Hinb_heap⟩
  have hptr_pl_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (aid, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
      arcInnerU64Layout.innerPlace ptr := by cases ptr; cases hptr_prov; rfl
  ihave #Hinb_heap := (show live_place_inbounds X86_64 _ arcSz16 ⊢ live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16 from by
    rw [hptr_pl_eq]) $$ Hinb_heap
  dsimp only [myArcDropFallthroughStmts, myArcDropLoopBlk, myArcDropSb, List.getElem?_cons_succ, List.getElem?_cons_zero, List.drop]
  -- Loop [7]: StorageDead 6 (`live`)
  iapply (arc_step_sd_live 6 arcUsizeTy arcSz8 arcAl8 frL7 hstL7 (hfnL7.trans hfnL6_mfn) hlocsL7
    (by ops_fast) (by ops_fast) (by ops_fast) (arc_u64_wf _) id6 ba6 (.Int (Int.ofNat prev)) (by simp))
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { iexact Hp6 }
  iintro %frL8 %stL8 %⟨hfnL8, hlocsL8, hstL8⟩
  -- Loop [8..10]: StorageLive 7 (`arcUnitTy`), StorageLive 8 (`arcOrderingTy`), _8 := Ordering::Acquire (`vid = 2`)
  iapply (arc_step_sl 7 arcUnitTy arcSz0 arcAl1 frL8 hstL8 hfnL8 hlocsL8 (by ops_fast) (by ops_fast)
    arc_unit_layout (arc_unit_wf _) (by ops_fast))
  iintro %id7 %ba7 %frL9 %stL9 %⟨_, _, _, hfnL9, hlocsL9, hstL9⟩ Htok7 Hun7 #Hinfo7
  iapply (arc_step_sl 8 arcOrderingTy arcSz1 arcAl1 frL9 hstL9 hfnL9 hlocsL9 (by ops_fast) (by ops_fast)
    arc_ordering_layout arc_ordering_wf (by ops_fast))
  iintro %id8 %ba8 %frL10 %stL10 %⟨_, _, _, hfnL10, hlocsL10, hstL10⟩ Htok8 Hun8 #Hinfo8
  ihave #Hlp8_L10 := arc_localPlace_of_allocInfo frL10 8 id8 ba8 arcOrderingTy arcSz1 arcAl1 (by rw [hfnL10]; ops_fast) (hlocsL10.get (by simp)) $$ Hinfo8
  iapply (arc_step_assignOrdering (ctx := ctx) (ci := ci) (st := stL10) rfl rfl rfl rfl rfl (Or.inr (Or.inr rfl)) (by ops_fast)
    frL10 hstL10 id8 ba8) $$ Hlp8_L10 Hun8
  iintro Hp8 %stL11 %hsrL11
  ihave Hp8 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id8 ba8) (.own 1) (.Variant 2 (.Tuple [])) arcOrderingTy) $$ Hp8
  obtain ⟨frL11, hstL11, hfnL11, hlocL11⟩ := arc_sameRuntime_frame hsrL11 hstL10
  have hlocsL11 : MainLocals frL11.locals _ := hlocL11 ▸ hlocsL10
  -- Loop [11]: Call _7 := fence(Move _8) (`FD[22]`)
  have hfe_get : pc0.env.prog.functions.get fenceName = some fenceMfn := by ops_fast
  have hfe_wf := function_wf_of_initOk arcMonoProg_initOk hfe_get
  iapply (Iris.BI.later_intro.trans (last_call_live_local_uninit (lid := 7) rfl ?_
    arcUnitTy ⟨ba7, some (id7, ())⟩ (by ops_fast) (arc_unit_wf _) arc_unit_noSafePtrs
    ⟨frL11, by rw [hstL11]; simp, hlocsL11.get (by simp)⟩
    _ rfl (regularDirectCall_of_funId ctx) ?_
    (fun args => iprop(⌜args = [(.Variant 2 (.Tuple []), arcOrderingTy)]⌝))
    (fun rv => iprop(⌜rv = unitValue⌝)) _ (BIBase.Entails.refl _)))
  { ops_fast }
  { intro callee fnName hfp hci
    rw [arc_callee_eq_of_funId (fid := 22) fenceName hfp hci]
    exact hfn_dom fenceName fenceMfn hfe_get }
  iintro %callee11 %cc11 %cargs11 %fnName11 %callee_fn11 %mArgs11 %⟨hfp11, habi11, hcargs11, hci11, hfn_p11, hargs_i11⟩
  have hfn_eq11 : fnName11 = fenceName := arc_callee_eq_of_funId (fid := 22) fenceName hfp11 hci11
  subst hfn_eq11; rw [hfe_get] at hfn_p11; have hcf11 := Option.some.inj hfn_p11; subst hcf11
  have hcc11 : cc11 = .Rust := by cases cc11 with | Rust => rfl | C => exact absurd habi11 (by ops_fast)
  subst hcc11
  rcases cargs11 with _ | ⟨ca11, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs11
  cases ca11 with
  | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs11; revert hcargs11; simp [packedSubsliceInfoAny?]
  | InPlace pp11 =>
    dsimp only [checkCallArgLowers] at hcargs11; simp only [Bool.and_eq_true] at hcargs11
    rw [arc_placeLowers_local hcargs11.2] at hargs_i11
    cases hargs_i11 with
    | cons ha11 hnil11 =>
      cases hnil11 with | nil =>
      cases ha11 with | inPlace _ mp11 hpi11 =>
      rw [arc_placeInst_local hpi11]
      isplitr; · iapply (fenceMfn_live_fn_spec pc0.env rfl TermPost hfn_dom)
      isplitl [Hun7]; · (dsimp only [stackPlace]; iexact Hun7)
      have hcurL11 : stL11.th.curFrame = .ret frL11 := by rw [hstL11]; exact Thread.curFrame_append_singleton ..
      ihave #Hlp8_L11 := arc_localPlace_of_allocInfo frL11 8 id8 ba8 arcOrderingTy arcSz1 arcAl1 (by rw [hfnL11, hfnL10]; ops_fast) (hlocsL11.get (by simp)) $$ Hinfo8
      let P_fe8 : IProp GF := iprop(localPlace X86_64 frL11 8 id8 ba8 arcOrderingTy arcSz1 arcAl1 ∗
        live_place_pts X86_64 pc0.env (stackPlace id8 ba8) (.own 1) (.Variant 2 (.Tuple [])) arcOrderingTy)
      iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) stL11.th _ []
        (fun vs => iprop(⌜vs = [(.Variant 2 (.Tuple []), arcOrderingTy)]⌝ ∗
          live_place_pts_uninit X86_64 pc0.env (stackPlace id8 ba8) (.own 1) arcOrderingTy ∗
          val_valid X86_64 pc0.env (.Variant 2 (.Tuple [])) arcOrderingTy)) P_fe8 ?_)
      · iintro ⟨#Hlp8_L11, Hp8⟩
        iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          (F₁ := ci.entryMask) (F₂ := ci.entryMask) stL11.th (.Local ⟨mkName 8⟩) _ P_fe8 ?_)
        · iintro ⟨#Hlp8_L11, Hp8⟩
          ihave Hpl8 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid stL11.th frL11 8 id8 ba8 arcOrderingTy arcSz1 arcAl1 hcurL11 $$ Hlp8_L11
          iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp8] Hpl8
          iintro %p8 %t8 ⟨%hp8, %ht8⟩; subst hp8 ht8
          iexists (.Variant 2 (.Tuple []))
          isplitr; · (ipureintro; exact ⟨arc_ordering_wf, arc_ordering_noSafePtrs⟩)
          isplitl [Hp8]; · (dsimp only [stackPlace]; iexact Hp8)
          iintro ⟨Hun8, #Hv8⟩
          ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) stL11.th $$ []; · itrivial
          iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun8] Hnil
          iintro %vs %hvs; subst hvs; isplitr; { ipureintro; rfl }; iframe Hun8 Hv8
        · dsimp only [P_fe8]; iframe Hlp8_L11 Hp8
      · isplitl [Hp8]; { dsimp only [P_fe8]; iframe Hlp8_L11 Hp8 }
        iintro %vs ⟨%hvs, Hun8, #Hv8⟩; subst hvs
        isplitr
        · ipureintro
          refine ⟨hfe_wf.1, hfe_wf.2, by ops_fast, by ops_fast, by ops_fast, by ops_fast, fun loc cval cty hm => ?_⟩
          change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Variant 2 (.Tuple []), arcOrderingTy)] at hm
          simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
          exact ⟨arcOrderingTy, by ops_fast, checkAbiCompat_arcOrdering, arc_ordering_wf⟩
        isplitr; { dsimp only [listSep]; isplitr; { iexact Hv8 }; itrivial }
        isplitr; · (ipureintro; rfl)
        iintro %rv11 %hrv11 Hp7 %stL12 %hsrL12; subst hrv11
        obtain ⟨frL12, hstL12, hfnL12, hlocL12⟩ := arc_sameRuntime_frame hsrL12 hstL11
        have hlocsL12 : MainLocals frL12.locals _ := hlocL12 ▸ hlocsL11
        -- Loop [12..13]: StorageDead 8 (`uninit`), StorageDead 7 (`live`)
        iapply (arc_step_sd_uninit 8 arcOrderingTy arcSz1 arcAl1 frL12 hstL12 (hfnL12.trans (hfnL11.trans hfnL10)) hlocsL12
          (by ops_fast) (by ops_fast) arc_ordering_layout arc_ordering_wf id8 ba8 (by simp))
        isplitl [Htok8]; { iexact Htok8 }; isplitl [Hun8]; { dsimp only [stackPlace]; iexact Hun8 }
        iintro %frL13 %stL13 %⟨hfnL13, hlocsL13, hstL13⟩
        iapply (arc_step_sd_live 7 arcUnitTy arcSz0 arcAl1 frL13 hstL13 hfnL13 hlocsL13
          (by ops_fast) (by ops_fast) arc_unit_layout (arc_unit_wf _) id7 ba7 unitValue (by simp))
        isplitl [Htok7]; { iexact Htok7 }; isplitl [Hp7]; { dsimp only [stackPlace]; iexact Hp7 }
        iintro %frL14 %stL14 %⟨hfnL14, hlocsL14, hstL14⟩
        -- Loop [14..15]: StorageLive 9 (`arcBoxInnerU64Ty`), StorageLive 10 (`arcRawPtrTy`)
        iapply (arc_step_sl 9 arcBoxInnerU64Ty arcSz8 arcAl8 frL14 hstL14 hfnL14 hlocsL14 (by ops_fast) (by ops_fast)
          arc_boxInnerU64_layout arc_boxInnerU64_wf (by ops_fast))
        iintro %id9 %ba9 %frL15 %stL15 %⟨hpos9, hal9, hinb9_8, hfnL15, hlocsL15, hstL15⟩ Htok9 Hun9 #Hinfo9
        iapply (arc_step_sl 10 arcRawPtrTy arcSz8 arcAl8 frL15 hstL15 hfnL15 hlocsL15 (by ops_fast) (by ops_fast)
          arc_rawPtr_layout (arc_rawPtr_wf _) (by ops_fast))
        iintro %id10 %ba10 %frL16 %stL16 %⟨_, _, _, hfnL16, hlocsL16, hstL16⟩ Htok10 Hun10 #Hinfo10
        -- Loop [16]: _10 := Copy((_1).0)
        ihave #Hlp10_L16 := arc_localPlace_of_allocInfo frL16 10 id10 ba10 arcRawPtrTy arcSz8 arcAl8 (by rw [hfnL16]; ops_fast) (hlocsL16.get (by simp)) $$ Hinfo10
        ihave #Hlp1_L16 := arc_localPlace_of_allocInfo frL16 1 id1 ba1 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfnL16]; ops_fast) (hlocsL16.get (by simp)) $$ Hinfo1
        iapply (arc_step_copyPtrFromValMyArc (ctx := ctx) (ci := ci) (st := stL16) rfl rfl rfl rfl (by ops_fast) rfl (by ops_fast)
          frL16 hstL16 id10 ba10 id1 ba1 hpos1 hal1 hinb1_8 ptr hptr_inb0) $$ Hinfo1 Hlp10_L16 Hlp1_L16 Hun10 Hp1
        iintro Hp10 Hp1 %stL17 %hsrL17
        obtain ⟨frL17, hstL17, hfnL17, hlocL17⟩ := arc_sameRuntime_frame hsrL17 hstL16
        have hlocsL17 : MainLocals frL17.locals _ := hlocL17 ▸ hlocsL16
        -- Loop [17]: Call _9 := Box::from_raw(Move _10) (`FD[23]`)
        let vInner0 : MrValue := .Tuple [arcAtomicUsizeVal 0, vData]
        have hd_box0 : ∀ tid,
            iprop(live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner0 arcInnerU64Ty ∗
              live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16) ⊢@{IProp GF}
            WPi (embedLangStep tid (pc0.env.checkValueDerefLang (.Ptr (ptr.widen none)) arcBoxInnerU64Ty).run) @>
              langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤
              {{ fun () => iprop(live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner0 arcInnerU64Ty ∗
                live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16) }} := by
          intro tid; rw [arcBoxInnerU64_eq]
          exact live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost tid pc0.env
            (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner0 arcInnerU64Ty
            (.Box arcBoxInnerPointee) arcBoxInnerPointee arcSz16 arcAl8 rfl
            (by rw [arcBoxInnerPointee_layout]; rfl) arc_innerU64_layout
        have hbfr_get : pc0.env.prog.functions.get boxFromRawInnerName = some boxFromRawInnerMfn := by ops_fast
        have hbfr_wf := function_wf_of_initOk arcMonoProg_initOk hbfr_get
        iapply (Iris.BI.later_intro.trans (last_call_live_uninit ?_ _ rfl (regularDirectCall_of_funId ctx) ?_
          (fun args => iprop(
            ⌜args = [(.Ptr (ptr.widen none), arcRawPtrTy)] ∧
              SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝ ∗
            live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner0 arcInnerU64Ty ∗
            live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16))
          (fun rv => iprop(
            ⌜rv = .Ptr (ptr.widen none)⌝ ∗
            live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner0 arcInnerU64Ty ∗
            live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16))
          _ (BIBase.Entails.refl _)))
        { ops_fast }
        { intro callee fnName hfp hci
          rw [arc_callee_eq_of_funId (fid := 23) boxFromRawInnerName hfp hci]
          exact hfn_dom boxFromRawInnerName boxFromRawInnerMfn hbfr_get }
        iintro %callee17 %cc17 %cargs17 %mDest17 %fnName17 %callee_fn17 %mArgs17 %mmDest17 %⟨hfp17, habi17, hcargs17, hplD17, hci17, hfn_p17, hargs_i17, hpiD17⟩
        have hfn_eq17 : fnName17 = boxFromRawInnerName := arc_callee_eq_of_funId (fid := 23) boxFromRawInnerName hfp17 hci17
        subst hfn_eq17; rw [hbfr_get] at hfn_p17; have hcf17 := Option.some.inj hfn_p17; subst hcf17
        have hplD9 : mDest17 = .Local 9 := arc_placeLowers_local hplD17
        rw [hplD9] at hpiD17; rw [arc_placeInst_local hpiD17]
        have hcc17 : cc17 = .Rust := by cases cc17 with | Rust => rfl | C => exact absurd habi17 (by ops_fast)
        subst hcc17
        rcases cargs17 with _ | ⟨ca17, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs17
        cases ca17 with
        | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs17; revert hcargs17; simp [packedSubsliceInfoAny?]
        | InPlace pp17 =>
          dsimp only [checkCallArgLowers] at hcargs17; simp only [Bool.and_eq_true] at hcargs17
          rw [arc_placeLowers_local hcargs17.2] at hargs_i17
          cases hargs_i17 with
          | cons ha17 hnil17 =>
            cases hnil17 with | nil =>
            cases ha17 with | inPlace _ mp17 hpi17 =>
            rw [arc_placeInst_local hpi17]
            isplitr; · iapply (boxFromRawInnerMfn_live_fn_spec pc0.env rfl TermPost hfn_dom ptr vInner0 hptr_inb0 (Int.ne_of_gt hptr_pos) hptr_al8)
            have hcurL17 : stL17.th.curFrame = .ret frL17 := by rw [hstL17]; exact Thread.curFrame_append_singleton ..
            ihave #Hlp9_L17 := arc_localPlace_of_allocInfo frL17 9 id9 ba9 arcBoxInnerU64Ty arcSz8 arcAl8 (by rw [hfnL17, hfnL16]; ops_fast) (hlocsL17.get (by simp)) $$ Hinfo9
            ihave #Hlp10_L17 := arc_localPlace_of_allocInfo frL17 10 id10 ba10 arcRawPtrTy arcSz8 arcAl8 (by rw [hfnL17, hfnL16]; ops_fast) (hlocsL17.get (by simp)) $$ Hinfo10
            ihave Hpl9_L17 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid stL17.th frL17 9 id9 ba9 arcBoxInnerU64Ty arcSz8 arcAl8 hcurL17 $$ Hlp9_L17
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
              [Hun9 Hp10 Htok_heap Hinner_raw Hp5 Hp2 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok9 Htok10 Htok11] Hpl9_L17
            iintro %pd9 %tyd9 ⟨%hpd9, %htyd9⟩; subst hpd9 htyd9
            isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
            isplitl [Hun9]; · (dsimp only [stackPlace]; iexact Hun9)
            let P_bfr10 : IProp GF := iprop(localPlace X86_64 frL17 10 id10 ba10 arcRawPtrTy arcSz8 arcAl8 ∗
              live_place_pts X86_64 pc0.env (stackPlace id10 ba10) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy)
            iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) stL17.th _ []
              (fun vs => iprop(⌜vs = [(.Ptr (ptr.widen none), arcRawPtrTy)]⌝ ∗
                live_place_pts_uninit X86_64 pc0.env (stackPlace id10 ba10) (.own 1) arcRawPtrTy ∗
                val_valid X86_64 pc0.env (.Ptr (ptr.widen none)) arcRawPtrTy)) P_bfr10 ?_)
            · iintro ⟨#Hlp10_L17, Hp10⟩
              iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) stL17.th (.Local ⟨mkName 10⟩) _ P_bfr10 ?_)
              · iintro ⟨#Hlp10_L17, Hp10⟩
                ihave Hpl10 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid stL17.th frL17 10 id10 ba10 arcRawPtrTy arcSz8 arcAl8 hcurL17 $$ Hlp10_L17
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp10] Hpl10
                iintro %p10 %t10 ⟨%hp10, %ht10⟩; subst hp10 ht10
                iexists (.Ptr (ptr.widen none))
                isplitr; · (ipureintro; exact ⟨arc_rawPtr_wf _, arc_rawPtr_noSafePtrs⟩)
                isplitl [Hp10]; · (dsimp only [stackPlace]; iexact Hp10)
                iintro ⟨Hun10, #Hv10⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) stL17.th $$ []; · itrivial
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun10] Hnil
                iintro %vs %hvs; subst hvs; isplitr; { ipureintro; rfl }; iframe Hun10 Hv10
              · dsimp only [P_bfr10]; iframe Hlp10_L17 Hp10
            · isplitl [Hp10]; { dsimp only [P_bfr10]; iframe Hlp10_L17 Hp10 }
              iintro %vs ⟨%hvs, Hun10, #Hv10⟩; subst hvs
              iexists arcBoxInnerU64Ty
              isplitr
              · ipureintro
                refine ⟨hbfr_wf.1, hbfr_wf.2, by ops_fast, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, by ops_fast, fun loc cval cty hm => ?_⟩
                change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr (ptr.widen none), arcRawPtrTy)] at hm
                simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                exact ⟨arcRawPtrTy, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, arc_rawPtr_wf _⟩
              isplitr; { dsimp only [listSep]; isplitr; { iexact Hv10 }; itrivial }
              isplitl [Hinner_raw]; { isplitr; { ipureintro; exact ⟨rfl, hptr_inb0, Int.ne_of_gt hptr_pos⟩ }; iframe Hinner_raw Hinb_heap }
              iintro %rv17 ⟨%hrv17, Hinner_raw, _⟩ Hp9; subst hrv17
              isplit
              · iintro %thV9 %mmDV9 %⟨hsrV9, hpiV9⟩
                rw [hplD9] at hpiV9; rw [arc_placeInst_local hpiV9]
                obtain ⟨frV9, hthV9, hfnV9, hlocV9⟩ := arc_sameRuntime_frame hsrV9 hstL17
                ihave #Hlp9_V := arc_localPlace_of_allocInfo frV9 9 id9 ba9 arcBoxInnerU64Ty arcSz8 arcAl8
                  (by rw [hfnV9, hfnL17, hfnL16]; ops_fast) (by rw [hlocV9]; exact hlocsL17.get (by simp)) $$ Hinfo9
                iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV9 (.Local ⟨mkName 9⟩) false _ _ (BIBase.Entails.refl _))
                ihave HplV9 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV9 frV9 9 id9 ba9
                  arcBoxInnerU64Ty arcSz8 arcAl8 (by rw [hthV9]; exact Thread.curFrame_append_singleton ..) $$ Hlp9_V
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                  [Hp9 Hun10 Htok_heap Hinner_raw Hp5 Hp2 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok9 Htok10 Htok11] HplV9
                iintro %pv9 %tv9 ⟨%hpv9, %htv9⟩; subst hpv9 htv9
                iexists (.Ptr (ptr.widen none)), iprop(live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner0 arcInnerU64Ty ∗
                  live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16)
                isplitr; · (ipureintro; exact ⟨arc_boxInnerU64_wf, arc_widePtrWf, ⟨ci.callers ++ [ci.caller_fr], frV9, congrArg Thread.stack hthV9⟩, hd_box0 ci.tid⟩)
                isplitl [Hp9]; · (dsimp only [stackPlace]; iexact Hp9)
                isplitl [Hinner_raw]; · (iframe Hinner_raw Hinb_heap)
                iintro ⟨Hp9, Hinner_raw, _⟩; isplitr; · (ipureintro; rfl)
                iintro %stL18 %hsrL18
                obtain ⟨frL18, hstL18, hfnL18, hlocL18⟩ := arc_sameRuntime_frame hsrL18 hstL17
                have hlocsL18 : MainLocals frL18.locals _ := hlocL18 ▸ hlocsL17
                -- Loop [18]: StorageDead 10 (`uninit`)
                iapply (arc_step_sd_uninit 10 arcRawPtrTy arcSz8 arcAl8 frL18 hstL18 (hfnL18.trans (hfnL17.trans hfnL16)) hlocsL18
                  (by ops_fast) (by ops_fast) arc_rawPtr_layout (arc_rawPtr_wf _) id10 ba10 (by simp))
                isplitl [Htok10]; { iexact Htok10 }; isplitl [Hun10]; { dsimp only [stackPlace]; iexact Hun10 }
                iintro %frL19 %stL19 %⟨hfnL19, hlocsL19, hstL19⟩
                -- Loop [19]: _0 := ()
                ihave #Hlp0_L19 := arc_localPlace_of_allocInfo frL19 0 id0 ba0 arcUnitTy arcSz0 arcAl1 (by rw [hfnL19]; ops_fast) (hlocsL19.get (by simp)) $$ Hinfo0
                iapply (arc_step_assignUnit_uninit (ctx := ctx) (ci := ci) (st := stL19) rfl rfl rfl rfl (by ops_fast) (by ops_fast) (by ops_fast)
                  frL19 hstL19 id0 ba0) $$ Hlp0_L19 [Hun0]; { dsimp only [stackPlace]; iexact Hun0 }
                iintro Hp0 %stL20 %hsrL20
                obtain ⟨frL20, hstL20, hfnL20, hlocL20⟩ := arc_sameRuntime_frame hsrL20 hstL19
                have hlocsL20 : MainLocals frL20.locals _ := hlocL20 ▸ hlocsL19
                -- Loop [20]: Drop(_9, FD[48]<ArcInner<T>, Global>) (`boxDropGlueInnerMfn`)
                have hdg_get : pc0.env.prog.functions.get boxDropGlueInnerName = some boxDropGlueInnerMfn := by ops_fast
                have hdg_wf := function_wf_of_initOk arcMonoProg_initOk hdg_get
                have hinb9_0 : SpecInt.inBounds ba9 .Unsigned (Target.ptrSize X86_64) = true :=
                  arc_inBounds_u64_of_plus_pos (by ops_fast) hinb9_8 hpos9
                have hinb9_pl : alloc_info (T := X86_64) id9 .Stack ba9 arcSz8 arcAl8 ⊢@{IProp GF}
                    live_place_inbounds X86_64 (stackPlace id9 ba9) arcSz8 := by
                  iintro #Hinfo
                  unfold live_place_inbounds
                  simp only [(by decide : ¬ (arcSz8.bytesNat = 0)), ↓reduceIte]
                  iexists id9, .Stack, ba9, arcSz8, arcAl8
                  isplitr
                  · ipureintro; refine ⟨rfl, Int.le_of_eq (Int.sub_self ba9).symm, ?_⟩
                    dsimp only [stackPlace, ThinPointer.widen]; rw [Int.sub_self, Int.zero_add]; exact Int.le_refl _
                  iexact Hinfo
                ihave #Hinb9 := hinb9_pl $$ Hinfo9
                iapply (Iris.BI.later_intro.trans (last_drop_precise_call_live ?_ ?_
                  (fun args => iprop(
                    ⌜args = [(.Ptr (stackPlace id9 ba9).ptr, arcRawPtrTy)] ∧ (stackPlace id9 ba9).ptr.metadata = none⌝ ∗
                    liveMutRefD X86_64 pc0.env arcBoxInnerU64Ty (Target.ptrSize X86_64) (stackPlace id9 ba9)
                      (.Ptr (ptr.widen none)) (fun _ => iprop(emp)) ∗
                    stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
                    live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1) vInner0 arcInnerU64Ty))
                  (fun rv => iprop(
                    ⌜rv = unitValue⌝ ∗
                    liveMutRefD X86_64 pc0.env arcBoxInnerU64Ty (Target.ptrSize X86_64) (stackPlace id9 ba9)
                      (.Ptr (ptr.widen none)) (fun _ => iprop(emp))))
                  _ (BIBase.Entails.refl _)))
                { exact myArcDrop_box9_needsDrop }
                { intro callee fnName hfp hci
                  rw [arc_callee_eq_of_funId (fid := 48) boxDropGlueInnerName hfp hci]
                  exact hfn_dom boxDropGlueInnerName boxDropGlueInnerMfn hdg_get }
                iintro %mPlaceD %calleeD %ptD %fnNameD %callee_fnD %argPlaceD %mkD %⟨hplD20, htyD20, hfpD20, hciD20, hfn_pD20, hpiD20, hmkD20⟩
                have hfn_eqD : fnNameD = boxDropGlueInnerName := arc_callee_eq_of_funId (fid := 48) boxDropGlueInnerName hfpD20 hciD20
                subst hfn_eqD; rw [hdg_get] at hfn_pD20; have hcfD := Option.some.inj hfn_pD20; subst hcfD
                rw [arc_placeLowers_local hplD20] at hpiD20; rw [arc_placeInst_local hpiD20]
                have hmk_eq : mkD = .None := myArcDrop_box9_metaKind_none htyD20 hmkD20
                subst hmk_eq
                ihave #Hdg_spec := arc_boxDropGlueInner_live_fn_spec_of_cache pc0.env rfl TermPost hfn_dom (stackPlace id9 ba9).ptr (Int.ne_of_gt hpos9) hal9 aid ptr hptr_prov vInner0 (fun _ => iprop(emp)) $$ Hcache
                isplitr; · (iapply (arc_iprop_eq_entails ?_) $$ Hdg_spec; rfl)
                iintro %th1D %hextD
                rcases hextD with ⟨cD, f0D, f1D, hstk0D, hstk1D, hfn1D, hsubD⟩
                have hst0_stk := congrArg Thread.stack hstL20; dsimp only at hst0_stk
                rw [hst0_stk] at hstk0D
                have hrevD := congrArg List.reverse hstk0D
                simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrevD
                have hf0D : f0D = frL20 := hrevD.1.symm; subst hf0D
                have hth1D_cur : th1D.curFrame = .ret f1D := by
                  cases th1D; dsimp only at hstk1D ⊢; rw [hstk1D]; exact Thread.curFrame_append_singleton ..
                ihave #Hlp9_D := arc_localPlace_of_allocInfo f1D 9 id9 ba9 arcBoxInnerU64Ty arcSz8 arcAl8
                  (by rw [hfn1D, hfnL20, hfnL19]; ops_fast) (hsubD _ _ (hlocsL20.get (by simp))) $$ Hinfo9
                ihave Hpl9_D := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid th1D f1D 9 id9 ba9 arcBoxInnerU64Ty arcSz8 arcAl8 hth1D_cur $$ Hlp9_D
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                  [Hp9 Htok_heap Hinner_raw Hp0 Hp5 Hp2 Hp11 Hp1 Htok0 Htok1 Htok2 Htok5 Htok9 Htok11] Hpl9_D
                iintro %p9D %t9D ⟨%hp9D, %ht9D⟩; subst hp9D ht9D
                isplitr
                · ipureintro
                  refine ⟨hinb9_0, trivial, hdg_wf.1, hdg_wf.2, by ops_fast, by ops_fast, ln 1, by ops_fast,
                    arcFnLocTy boxDropGlueInnerMfn (ln 1), by ops_fast,
                    by rw [checkAbiCompatibility.eq_def]; ops_fast, arc_rawPtr_wf _⟩
                isplitl [Hp9 Htok_heap Hinner_raw]
                · isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
                  isplitl [Hp9]
                  · iapply liveMutRefD_pack
                    isplitl [Hp9]; · (dsimp only [stackPlace]; iexact Hp9)
                    isplitr; · (iapply (arc_iprop_eq_entails ?_) $$ Hinb9; rfl)
                    iintro %_ _; imodintro; itrivial
                  iframe Htok_heap Hinner_raw
                iintro %_ ⟨_, Hbox9_back⟩ %stL21 %hsrL21
                iunfold liveMutRefD at Hbox9_back; iunfold mutRefHandle at Hbox9_back
                icases Hbox9_back with ⟨⟨Hp9, _⟩, _⟩
                obtain ⟨frL21, hstL21, hfnL21, hlocL21⟩ := arc_sameRuntime_frame hsrL21 hstL20
                have hlocsL21 : MainLocals frL21.locals _ := hlocL21 ▸ hlocsL20
                -- Loop [21]: StorageDead 9 (`live`)
                iapply (arc_step_sd_live 9 arcBoxInnerU64Ty arcSz8 arcAl8 frL21 hstL21 (hfnL21.trans (hfnL20.trans hfnL19)) hlocsL21
                  (by ops_fast) (by ops_fast) arc_boxInnerU64_layout arc_boxInnerU64_wf id9 ba9 (.Ptr (ptr.widen none)) (by simp))
                isplitl [Htok9]; { iexact Htok9 }; isplitl [Hp9]; { iexact Hp9 }
                iintro %frL22 %stL22 %⟨hfnL22, hlocsL22, hstL22⟩
                -- Loop [22]: Break 0
                iapply ((last_break_loop' (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) (post := post) (cont := cont) (Q_after := Q_after) (st := stL22)).trans (arc_iprop_eq_entails ?_)); { rfl }
                iintro %th_end %hsr_end
                obtain ⟨fr_b, hth_b, hfn_b, hloc_b⟩ := arc_sameRuntime_frame hsr_end hstL22
                dsimp only [Q_after]
                iexists fr_b, id5, ba5
                isplitr; · (ipureintro; exact ⟨hth_b, hfn_b.trans hfnL22, hloc_b ▸ hlocsL22⟩)
                dsimp only [stackPlace]
                iframe Htok5 Hp5 Htok2 Hp2 Htok11 Hp11 Htok1 Hp1 Htok0 Hp0
              · iintro %lid %lty %⟨hmd, hml, hns⟩
                rw [hplD9] at hmd; have hlid := PolyPlaceExpr.Local.inj hmd; subst hlid
                rw [show ctx.mfn.locals.get ⟨mkName 9⟩ = some arcBoxInnerU64Ty from by ops_fast] at hml
                have hlty := Option.some.inj hml; subst hlty
                exfalso; rw [arc_boxInnerU64_tyHasSafePtr] at hns; cases hns

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `MyArc<u64>::drop_arc(self)` (`FD[11]`),
    stepping `fetch_sub(1, Ordering::Release)` and `Loop` + `Switch` on `prev == 1`:
    when `prev == 1`, executing `fence(Ordering::Acquire)`, `Box::from_raw(self.ptr)`, and `.Drop`
    (`boxDropGlueInnerMfn`) deallocating the 16-byte heap `ArcInner<u64>`; when `prev ≠ 1`, returning `()`. -/
theorem myArcDropU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost myArcDropU64Mfn
        (myArcDropU64Spec (GF := GF) pc aid ptr cap γ q data) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc
  subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost myArcDropU64Mfn
    (myArcDropU64Spec (GF := GF) pc0 aid ptr cap γ q data)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := mkMyArcU64InstCtx pc0
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcOpsTbl arcCrate 8 myArcDropFd myArcDropSb myArcDropPf myArcDropU64Mfn
      arc_widePtrWf myArcDrop_hsb myArcDrop_lowered myArcDrop_inst
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (myArcDropU64Spec pc0 aid ptr cap γ q data) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myArcDropU64Spec]
  iintro ⟨%⟨ha_eq, hptr_pos, hptr_al8, hptr_inb16, hptr_inb0, hptr_prov⟩, #Hcache, Hhandle⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 1 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen_ap
  let vData : MrValue := .Int (Int.ofNat data.toNat)
  iexists iprop(emp)
  isplitr; · (ipureintro; exact ⟨arcMyArcU64Ty, by ops_fast, arc_myArcU64_wf, rfl, Or.inl arc_myArcU64_noSafePtrs, trivial⟩)
  isplitr; · itrivial
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok _
  have hret_ty_eq : ci.callee_ret_ty = arcUnitTy := by
    have h := ci.hret_ty
    change myArcDropU64Mfn.locals.get myArcDropU64Mfn.ret = some ci.callee_ret_ty at h
    rw [show myArcDropU64Mfn.locals.get myArcDropU64Mfn.ret = some arcUnitTy from by ops_fast] at h
    exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_unit_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  ihave Hun0 := arc_iprop_cast _ (live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ba0) (.own 1) arcUnitTy) $$ Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz0 arcAl1 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := by ops_fast
  ihave Ha₁ := live_frame_args_pts_1 hmfn_args pc0.env fr0 p1 (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty $$ Hargs
  iunfold live_frame_arg_pts at Ha₁
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, hpos1, hal1, hlay1, hinb1_8⟩, Htok1, Hp1⟩
  have hcty1 : cty1 = arcMyArcU64Ty := by
    rw [hfn0, show ctx.mfn.locals.get ⟨mkName 1⟩ = some arcMyArcU64Ty from by ops_fast] at hfty1
    exact (Option.some.inj hfty1).symm
  subst hcty1; rw [arc_myArcU64_layout] at hlay1; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1 hpos1 hal1 hinb1_8; subst hprov1
  ihave Hp1 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty) $$ Hp1
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by ops_fast, hmfn_args] at hperm0
    exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0..3] StorageLive 0, 11, 2, 3
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by ops_fast)); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  iapply (arc_step_sl 11 arcRawPtrTy arcSz8 arcAl8 fr0 hst1_th hfn0 hlocs0 (by ops_fast) (by ops_fast)
    arc_rawPtr_layout (arc_rawPtr_wf _) (by ops_fast))
  iintro %id11 %ba11 %fr1 %st2 %⟨_, _, _, hfn1, hlocs1, hst2⟩ Htok11 Hun11 #Hinfo11
  iapply (arc_step_sl 2 arcUsizeTy arcSz8 arcAl8 fr1 hst2 hfn1 hlocs1 (by ops_fast) (by ops_fast)
    (by ops_fast) (arc_u64_wf _) (by ops_fast))
  iintro %id2 %ba2 %fr2 %st3 %⟨_, _, _, hfn2, hlocs2, hst3⟩ Htok2 Hun2 #Hinfo2
  iapply (arc_step_sl 3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 fr2 hst3 hfn2 hlocs2 (by ops_fast) (by ops_fast)
    arc_refShrAtomicUsize_layout arc_refShrAtomicUsize_wf (by ops_fast))
  iintro %id3 %ba3 %fr3 %st4 %⟨_, _, _, hfn3, hlocs3, hst4⟩ Htok3 Hun3 #Hinfo3
  -- [4] _11 := Copy((_1).0)
  ihave #Hlp11_4 := arc_localPlace_of_allocInfo fr3 11 id11 ba11 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn3]; ops_fast) (hlocs3.get (by simp)) $$ Hinfo11
  ihave #Hlp1_4 := arc_localPlace_of_allocInfo fr3 1 id1 ba1 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn3]; ops_fast) (hlocs3.get (by simp)) $$ Hinfo1
  iapply (arc_step_copyPtrFromValMyArc (ctx := ctx) (ci := ci) (st := st4) rfl rfl rfl rfl (by ops_fast) rfl (by ops_fast)
    fr3 hst4 id11 ba11 id1 ba1 hpos1 hal1 hinb1_8 ptr hptr_inb0) $$ Hinfo1 Hlp11_4 Hlp1_4 Hun11 Hp1
  iintro Hp11 Hp1 %st5 %hsr5
  obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4
  have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs3
  -- [5] _3 := &((*_11).0)
  ihave #Hlp3_5 := arc_localPlace_of_allocInfo fr5 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 (by rw [hfn5, hfn3]; ops_fast) (hlocs5.get (by simp)) $$ Hinfo3
  ihave #Hlp11_5 := arc_localPlace_of_allocInfo fr5 11 id11 ba11 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn5, hfn3]; ops_fast) (hlocs5.get (by simp)) $$ Hinfo11
  iapply (arc_step_refCountFieldDerefRaw (ctx := ctx) (ci := ci) (st := st5) rfl rfl rfl rfl (by ops_fast) (by ops_fast) (by ops_fast)
    fr5 hst5 id3 ba3 id11 ba11 aid ptr cap γ q vData hptr_pos hptr_al8 hptr_inb16) $$
    Hlp3_5 Hlp11_5 Hun3 Hp11 Hhandle
  iintro Hp3 Hp11 Hhandle %st6 %hsr6
  obtain ⟨fr6, hst6, hfn6, hloc6⟩ := arc_sameRuntime_frame hsr6 hst5
  have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
  -- [6..7] StorageLive 4 (`arcOrderingTy`), _4 := Ordering::Release (`vid = 1`)
  iapply (arc_step_sl 4 arcOrderingTy arcSz1 arcAl1 fr6 hst6 (hfn6.trans (hfn5.trans hfn3)) hlocs6 (by ops_fast) (by ops_fast)
    arc_ordering_layout arc_ordering_wf (by ops_fast))
  iintro %id4 %ba4 %fr7 %st7 %⟨_, _, _, hfn7, hlocs7, hst7⟩ Htok4 Hun4 #Hinfo4
  ihave #Hlp4_7 := arc_localPlace_of_allocInfo fr7 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 (by rw [hfn7]; ops_fast) (hlocs7.get (by simp)) $$ Hinfo4
  iapply (arc_step_assignOrdering (ctx := ctx) (ci := ci) (st := st7) rfl rfl rfl rfl rfl (Or.inr (Or.inl rfl)) (by ops_fast)
    fr7 hst7 id4 ba4) $$ Hlp4_7 Hun4
  iintro Hp4 %st8 %hsr8
  ihave Hp4 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Variant 1 (.Tuple [])) arcOrderingTy) $$ Hp4
  obtain ⟨fr8, hst8, hfn8, hloc8⟩ := arc_sameRuntime_frame hsr8 hst7
  have hlocs8 : MainLocals fr8.locals _ := hloc8 ▸ hlocs7
  -- [8] Call _2 := AtomicUsize::fetch_sub(Move _3, Const 1, Move _4) (`FD[21]`)
  have hfs_get : pc0.env.prog.functions.get fetchSubName = some fetchSubMfn := by ops_fast
  have hfs_wf := function_wf_of_initOk arcMonoProg_initOk hfs_get
  iapply (Iris.BI.later_intro.trans (last_call_live_local_uninit (lid := 2) rfl ?_
    arcUsizeTy ⟨ba2, some (id2, ())⟩ (by ops_fast) (arc_u64_wf _) arc_u64_noSafePtrs
    ⟨fr8, by rw [hst8]; simp, hlocs8.get (by simp)⟩
    _ rfl (regularDirectCall_of_funId ctx) ?_
    (fun args => iprop(
      ⌜args = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
        (.Int 1, arcUsizeTy), (.Variant 1 (.Tuple []), arcOrderingTy)]⌝ ∗
      arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp))))
    (fun rv => iprop(∃ prev : Nat,
      ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧
        arcUsizeInt.canRepresent (Int.ofNat prev) = true⌝ ∗
      if prev = 1 then
        stackSlotTok X86_64 aid .Heap ptr.addr arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign ∗
        live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1)
          (.Tuple (if arcInnerU64Layout.countIdx = 0 then [.Int 0, vData] else [vData, .Int 0]))
          arcInnerU64Layout.innerTy ∗
        ▷ emp
      else arcCredit γ 1))
    _ (BIBase.Entails.refl _)))
  { ops_fast }
  { intro callee fnName hfp hci
    rw [arc_callee_eq_of_funId (fid := 21) fetchSubName hfp hci]
    exact hfn_dom fetchSubName fetchSubMfn hfs_get }
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
  have hfn_eq : fnName = fetchSubName := arc_callee_eq_of_funId (fid := 21) fetchSubName hfp hci
  subst hfn_eq; rw [hfs_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
  have hcc : cc = .Rust := by cases cc with | Rust => rfl | C => exact absurd habi (by ops_fast)
  subst hcc
  rcases cargs with _ | ⟨ca0, _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca0, hca1, hca2⟩
  cases ca0 with
  | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca0; revert hca0; simp [packedSubsliceInfoAny?]
  | InPlace pp0 =>
    cases ca1 with
    | InPlace _ => exfalso; dsimp only [checkCallArgLowers] at hca1; cases hca1
    | ByValue pv1 =>
      cases ca2 with
      | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca2; revert hca2; simp [packedSubsliceInfoAny?]
      | InPlace pp2 =>
        dsimp only [checkCallArgLowers] at hca0 hca1 hca2; simp only [Bool.and_eq_true] at hca0 hca2
        obtain ⟨pt_u, hpv1, hty_u⟩ := arc_opLowers_constInt hca1; subst hpv1
        have hr_u := resolvePolyTy_of_tyLowers_fast (env := ctx.κ.monoEnv) (hlow := hty_u) (expectedTy := arcUsizeTy) (by ops_fast)
        rw [arc_placeLowers_local hca0.2, arc_placeLowers_local hca2.2] at hargs_i
        cases hargs_i with
        | cons ha0 h1 =>
          cases h1 with
          | cons ha1 h2 =>
            cases h2 with
            | cons ha2 hnil =>
              cases hnil with | nil =>
              cases ha0 with | inPlace _ mp0 hpi0 =>
              cases ha1 with | byValue _ mv1 hvi1 =>
              cases ha2 with | inPlace _ mp2 hpi2 =>
              rw [arc_placeInst_local hpi0, arc_valueInst_constInt hr_u rfl hvi1, arc_placeInst_local hpi2]
              isplitr; · iapply (fetchSubMfn_live_fn_spec pc0.env rfl TermPost hfn_dom aid ptr cap γ q vData (fun _ => iprop(emp)) hptr_al8)
              isplitl [Hun2]; · (dsimp only [stackPlace]; iexact Hun2)
              have hcur8 : st8.th.curFrame = .ret fr8 := by rw [hst8]; exact Thread.curFrame_append_singleton ..
              ihave #Hlp3_8 := arc_localPlace_of_allocInfo fr8 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 (by rw [hfn8, hfn7]; ops_fast) (hlocs8.get (by simp)) $$ Hinfo3
              ihave #Hlp4_8 := arc_localPlace_of_allocInfo fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 (by rw [hfn8, hfn7]; ops_fast) (hlocs8.get (by simp)) $$ Hinfo4
              have hd_atom : arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) ⊢@{IProp GF}
                  WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)) arcRefShrAtomicUsizeTy).run) @>
                    langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤
                    {{ fun () => arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) }} := by
                rw [arcRefShrAtomicUsize_eq]
                exact iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
                  ((arcInnerU64Layout.countPtr ptr).widen none) (.Ref .Immutable arcAtomicUsizePointee)
                  arcAtomicUsizePointee arcSz8 _ _ rfl (by rw [arcAtomicUsizePointee_layout]; rfl)
                  (arcHandle_count_inbounds_vs arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData
                    (fun _ => iprop(emp)) arcSz8 arcAl8 (by ops_fast) arcInnerCountFit)
              let P_fs0 : IProp GF := iprop(localPlace X86_64 fr8 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 ∗
                localPlace X86_64 fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 ∗
                live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)) arcRefShrAtomicUsizeTy ∗
                live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Variant 1 (.Tuple [])) arcOrderingTy ∗
                arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)))
              let P_fs1 : IProp GF := iprop(localPlace X86_64 fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 ∗
                live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Variant 1 (.Tuple [])) arcOrderingTy)
              let Q_fs2 : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun vs => iprop(⌜vs = [(.Variant 1 (.Tuple []), arcOrderingTy)]⌝ ∗
                live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) arcOrderingTy ∗ val_valid X86_64 pc0.env (.Variant 1 (.Tuple [])) arcOrderingTy)
              let Q_fs1 : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun vs => iprop(⌜vs = [(.Int 1, .Int arcUsizeInt), (.Variant 1 (.Tuple []), arcOrderingTy)]⌝ ∗
                live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) arcOrderingTy ∗ val_valid X86_64 pc0.env (.Variant 1 (.Tuple [])) arcOrderingTy)
              let Q_fs0 : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun vs =>
                iprop(⌜vs = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy), (.Int 1, .Int arcUsizeInt), (.Variant 1 (.Tuple []), arcOrderingTy)]⌝ ∗
                  live_place_pts_uninit X86_64 pc0.env (stackPlace id3 ba3) (.own 1) arcRefShrAtomicUsizeTy ∗
                  live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) arcOrderingTy ∗
                  arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)) ∗
                  val_valid X86_64 pc0.env (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)) arcRefShrAtomicUsizeTy ∗
                  val_valid X86_64 pc0.env (.Variant 1 (.Tuple [])) arcOrderingTy)
              iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st8.th _ _ Q_fs0 P_fs0 ?_)
              · iintro ⟨#Hlp3_8, #Hlp4_8, Hp3, Hp4, Hhandle⟩
                iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  (F₁ := ci.entryMask) (F₂ := ci.entryMask) st8.th (.Local ⟨mkName 3⟩) _ P_fs0 ?_)
                · iintro ⟨#Hlp3_8, #Hlp4_8, Hp3, Hp4, Hhandle⟩
                  ihave Hpl3 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st8.th fr8 3 id3 ba3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 hcur8 $$ Hlp3_8
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp3 Hp4 Hhandle] Hpl3
                  iintro %p3 %t3 ⟨%hp3, %ht3⟩; subst hp3 ht3
                  iexists (.Ptr ((arcInnerU64Layout.countPtr ptr).widen none)),
                    (arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q vData (fun _ => iprop(emp)))
                  isplitr; · (ipureintro; exact ⟨arc_refShrAtomicUsize_wf, hd_atom⟩)
                  isplitl [Hp3]; · (dsimp only [stackPlace]; iexact Hp3)
                  isplitl [Hhandle]; · iexact Hhandle
                  iintro ⟨Hun3, #Hv3, Hhandle⟩
                  iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st8.th _ _ Q_fs1 P_fs1 ?_)
                  · iintro ⟨#Hlp4_8, Hp4⟩; iapply larg_byValue
                    ihave Hc1 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                      (E := ⊤) (F := ci.entryMask) st8.th 1 (.Int arcUsizeInt) $$ []; · itrivial
                    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp4] Hc1
                    iintro %v1 %t1 ⟨%hv1, %ht1⟩; subst hv1 ht1
                    iapply (arc_LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st8.th _ [] Q_fs2 P_fs1 ?_)
                    · iintro ⟨#Hlp4_8, Hp4⟩
                      iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                        (F₁ := ci.entryMask) (F₂ := ci.entryMask) st8.th (.Local ⟨mkName 4⟩) _ P_fs1 ?_)
                      · iintro ⟨#Hlp4_8, Hp4⟩
                        ihave Hpl4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st8.th fr8 4 id4 ba4 arcOrderingTy arcSz1 arcAl1 hcur8 $$ Hlp4_8
                        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp4] Hpl4
                        iintro %p4 %t4 ⟨%hp4, %ht4⟩; subst hp4 ht4
                        iexists (.Variant 1 (.Tuple []))
                        isplitr; · (ipureintro; exact ⟨arc_ordering_wf, arc_ordering_noSafePtrs⟩)
                        isplitl [Hp4]; · (dsimp only [stackPlace]; iexact Hp4)
                        iintro ⟨Hun4, #Hv4⟩
                        ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st8.th $$ []; · itrivial
                        iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun4] Hnil
                        iintro %vs %hvs; subst hvs; isplitr; { ipureintro; rfl }; iframe Hun4 Hv4
                      · dsimp only [P_fs1]; iframe Hlp4_8 Hp4
                    · isplitl [Hp4]; { dsimp only [P_fs1]; iframe Hlp4_8 Hp4 }
                      iintro %vs ⟨%hvs, Hun4, #Hv4⟩; subst hvs; isplitr; { ipureintro; rfl }; iframe Hun4 Hv4
                  · isplitl [Hp4]; { dsimp only [P_fs1]; iframe Hlp4_8 Hp4 }
                    iintro %vs ⟨%hvs, Hun4, #Hv4⟩; subst hvs; isplitr; { ipureintro; rfl }
                    iframe Hun3 Hun4 Hhandle Hv3 Hv4
                · dsimp only [P_fs0]; iframe Hlp3_8 Hlp4_8 Hp3 Hp4 Hhandle
              · isplitl [Hp3 Hp4 Hhandle]; { dsimp only [P_fs0]; iframe Hlp3_8 Hlp4_8 Hp3 Hp4 Hhandle }
                iintro %vs ⟨%hvs, Hun3, Hun4, Hhandle, #Hv3, #Hv4⟩; subst hvs
                isplitr
                · ipureintro
                  refine ⟨hfs_wf.1, hfs_wf.2, by ops_fast, by ops_fast, by ops_fast, by ops_fast, fun loc cval cty hm => ?_⟩
                  change (loc, cval, cty) ∈
                    [(⟨mkName 1⟩, .Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
                     (⟨mkName 2⟩, .Int 1, arcUsizeTy),
                     (⟨mkName 3⟩, .Variant 1 (.Tuple []), arcOrderingTy)] at hm
                  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                  · exact ⟨arcRefShrAtomicUsizeTy, by ops_fast, by rw [checkAbiCompatibility.eq_def]; ops_fast, arc_refShrAtomicUsize_wf⟩
                  · exact ⟨arcUsizeTy, by ops_fast, by ops_fast, arc_u64_wf _⟩
                  · exact ⟨arcOrderingTy, by ops_fast, checkAbiCompat_arcOrdering, arc_ordering_wf⟩
                isplitr
                · dsimp only [listSep]
                  isplitr; · iexact Hv3
                  isplitr; { iapply (show ⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 1) (.Int arcUsizeInt) from by unfold val_valid; ipureintro; decide) }
                  isplitr; · iexact Hv4
                  itrivial
                isplitl [Hhandle]; { isplitr; { ipureintro; rfl }; iexact Hhandle }
                iintro %rv ⟨%prev, %⟨hrv, _, _, hprev_rep⟩, HdropRes⟩ Hp2 %st9 %hsr9; subst hrv
                irevert Hp2; dsimp only [stackPlace]; iintro Hp2
                obtain ⟨fr9, hst9, hfn9, hloc9⟩ := arc_sameRuntime_frame hsr9 hst8
                have hlocs9 : MainLocals fr9.locals _ := hloc9 ▸ hlocs8
                -- [9] 1-iteration `Loop` (`Switch` on `prev == 1`: `prev ≠ 1` -> `_0 := ()` + `Break 0`; `prev == 1` -> `fence` + `Box::from_raw` + `Drop` + `Break 0`)
                let DropRes : IProp GF := iprop(
                  if prev = 1 then
                    stackSlotTok X86_64 aid .Heap ptr.addr arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign ∗
                    live_place_pts X86_64 pc0.env (arcInnerU64Layout.innerPlace ptr) (.own 1)
                      (.Tuple (if arcInnerU64Layout.countIdx = 0 then [.Int 0, vData] else [vData, .Int 0]))
                      arcInnerU64Layout.innerTy ∗
                    ▷ emp
                  else arcCredit γ 1)
                let Inv : IProp GF := iprop(
                  stackSlotTok X86_64 id4 .Stack ba4 arcSz1 arcAl1 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) arcOrderingTy ∗
                  stackSlotTok X86_64 id3 .Stack ba3 arcSz8 arcAl8 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id3 ba3) (.own 1) arcRefShrAtomicUsizeTy ∗
                  stackSlotTok X86_64 id2 .Stack ba2 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy ∗
                  stackSlotTok X86_64 id11 .Stack ba11 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id11 ba11) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
                  stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
                  stackSlotTok X86_64 id0 .Stack ba0 arcSz0 arcAl1 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ba0) (.own 1) arcUnitTy ∗ DropRes)
                let Q_after : Thread (BasicMem X86_64) → IProp GF := fun th_b => iprop(
                  ∃ (fr_b : StackFrame (BasicMem X86_64)) (id5 : AllocId) (ba5 : Address),
                    ⌜th_b = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_b], state := .Enabled, unwind_payloads := ci.up } ∧ fr_b.func = ctx.mfn ∧
                      MainLocals fr_b.locals [(⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩),
                        (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩), (⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]⌝ ∗
                    stackSlotTok X86_64 id5 .Stack ba5 arcSz1 arcAl1 ∗ live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (.Bool (decide (prev = 1))) .Bool ∗
                    stackSlotTok X86_64 id2 .Stack ba2 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy ∗
                    stackSlotTok X86_64 id11 .Stack ba11 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id11 ba11) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
                    stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
                    stackSlotTok X86_64 id0 .Stack ba0 arcSz0 arcAl1 ∗ live_place_pts X86_64 pc0.env (stackPlace id0 ba0) (.own 1) unitValue arcUnitTy)
                iapply (last_loop' ?_ Inv Q_after); { ops_fast }
                isplitl [Htok4 Hun4 Htok3 Hun3 Htok2 Hp2 Htok11 Hp11 Htok1 Hp1 Htok0 Hun0 HdropRes]
                · dsimp only [Inv, DropRes, stackPlace]
                  iframe Htok4 Hun4 Htok3 Hun3 Htok2 Hp2 Htok11 Hp11 Htok1 Hp1 Htok0 Hun0 HdropRes
                isplitr
                · imodintro
                  iintro %stL0 %cont %hsrL0 ⟨Htok4, Hun4, Htok3, Hun3, Htok2, Hp2, Htok11, Hp11, Htok1, Hp1, Htok0, Hun0, HdropRes⟩ _
                  dsimp only [MiniRust.LLBC.Block.statements]
                  obtain ⟨frL0, hstL0, hfnL0, hlocL0⟩ := arc_sameRuntime_frame hsrL0 hst9
                  have hlocsL0 : MainLocals frL0.locals _ := hlocL0 ▸ hlocs9
                  -- Loop [0..1]: StorageDead 4 (`uninit`), StorageDead 3 (`uninit`)
                  iapply (arc_step_sd_uninit 4 arcOrderingTy arcSz1 arcAl1 frL0 hstL0 (hfnL0.trans (hfn9.trans (hfn8.trans hfn7))) hlocsL0
                    (by ops_fast) (by ops_fast) arc_ordering_layout arc_ordering_wf id4 ba4 (by simp))
                  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4]; { iexact Hun4 }
                  iintro %frL1 %stL1 %⟨hfnL1, hlocsL1, hstL1⟩
                  iapply (arc_step_sd_uninit 3 arcRefShrAtomicUsizeTy arcSz8 arcAl8 frL1 hstL1 hfnL1 hlocsL1
                    (by ops_fast) (by ops_fast) arc_refShrAtomicUsize_layout arc_refShrAtomicUsize_wf id3 ba3 (by simp))
                  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }
                  iintro %frL2 %stL2 %⟨hfnL2, hlocsL2, hstL2⟩
                  -- Loop [2..3]: StorageLive 5 (`.Bool`), StorageLive 6 (`arcUsizeTy`)
                  iapply (arc_step_sl 5 .Bool arcSz1 arcAl1 frL2 hstL2 hfnL2 hlocsL2 (by ops_fast) (by ops_fast)
                    arc_bool_layout (arc_bool_wf _) (by ops_fast))
                  iintro %id5 %ba5 %frL3 %stL3 %⟨_, _, _, hfnL3, hlocsL3, hstL3⟩ Htok5 Hun5 #Hinfo5
                  iapply (arc_step_sl 6 arcUsizeTy arcSz8 arcAl8 frL3 hstL3 hfnL3 hlocsL3 (by ops_fast) (by ops_fast)
                    (by ops_fast) (arc_u64_wf _) (by ops_fast))
                  iintro %id6 %ba6 %frL4 %stL4 %⟨_, _, _, hfnL4, hlocsL4, hstL4⟩ Htok6 Hun6 #Hinfo6
                  -- Loop [4]: _6 := Copy(_2) (`retag = false` because `usize` is scalar!)
                  last_assign_uninit
                  iintro %mD6 %mR6 %mmD6 %mmR6 %⟨hpl6, hrl6, hpi6, hvi6⟩
                  rw [arc_placeLowers_local hpl6] at hpi6; rw [arc_placeInst_local hpi6]
                  rw [arc_opLowers_copyLocal (arc_rvalueLowers_use hrl6)] at hvi6
                  rw [arc_valueInst_loadLocal hvi6]
                  have hcurL4 : stL4.th.curFrame = .ret frL4 := by rw [hstL4]; exact Thread.curFrame_append_singleton ..
                  ihave #Hlp6_L4 := arc_localPlace_of_allocInfo frL4 6 id6 ba6 arcUsizeTy arcSz8 arcAl8 (by rw [hfnL4]; ops_fast) (hlocsL4.get (by simp)) $$ Hinfo6
                  ihave #Hlp2_L4 := arc_localPlace_of_allocInfo frL4 2 id2 ba2 arcUsizeTy arcSz8 arcAl8 (by rw [hfnL4]; ops_fast) (hlocsL4.get (by simp)) $$ Hinfo2
                  ihave Hpl6_L4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid stL4.th frL4 6 id6 ba6 arcUsizeTy arcSz8 arcAl8 hcurL4 $$ Hlp6_L4
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hun6 Hp2 Hun5 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok6 Htok11 HdropRes] Hpl6_L4
                  iintro %pd6 %tyd6 ⟨%hpd6, %htyd6⟩; subst hpd6 htyd6
                  ihave Hld2_L4 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                    stL4.th frL4 2 id2 ba2 arcUsizeTy arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat prev)) hcurL4 (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp2_L4 Hp2
                  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hun6 Hun5 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok6 Htok11 HdropRes] Hld2_L4
                  iintro %vr6 %tyr6 ⟨⟨%hvr6, %htyr6⟩, Hp2⟩; subst hvr6 htyr6
                  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _⟩)
                  isplitl [Hun6]; · (dsimp only [stackPlace]; iexact Hun6)
                  isplitr; · iapply (show ⊢@{IProp GF} val_valid X86_64 pc0.env (.Int (Int.ofNat prev)) arcUsizeTy from by unfold arcUsizeTy val_valid; ipureintro; exact hprev_rep)
                  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  iintro Hp6 %stL5 %hsrL5
                  obtain ⟨frL5, hstL5, hfnL5, hlocL5⟩ := arc_sameRuntime_frame hsrL5 hstL4
                  have hlocsL5 : MainLocals frL5.locals _ := hlocL5 ▸ hlocsL4
                  -- Loop [5]: _5 := Move(_6) == Const(1usize)
                  last_assign_uninit
                  iintro %mD5 %mR5 %mmD5 %mmR5 %⟨hpl5, hrl5, hpi5, hvi5⟩
                  rw [arc_placeLowers_local hpl5] at hpi5; rw [arc_placeInst_local hpi5]
                  obtain ⟨pt_u5, hmR5, hty_u5_or⟩ := arc_rvalueLowers_binOpEqMoveConstInt (cty := .Scalar (.Integer (.Unsigned .Usize))) hrl5
                  subst hmR5
                  have hty_u5 : TyLowers ctx.krate 8 pc0.bundle (.Scalar (.Integer (.Unsigned .Usize))) pt_u5 := by
                    rcases hty_u5_or with h | h <;> exact h
                  have hr_u5 := resolvePolyTy_of_tyLowers_fast (env := ctx.κ.monoEnv) (hlow := hty_u5) (expectedTy := arcUsizeTy) (by ops_fast)
                  have hmmR5 : mmR5 = .BinOp (.Rel .Eq) (.Load (.Local ⟨mkName 6⟩)) (.Constant (.Int 1) arcUsizeTy) := by
                    cases hvi5 with
                    | binOp _ _ _ mL mR res hL hR hlow =>
                      rw [arc_valueInst_loadLocal hL, arc_valueInst_constInt hr_u5 rfl hR] at hlow
                      exact (Except.ok.inj hlow).symm
                  subst hmmR5
                  have hcurL5 : stL5.th.curFrame = .ret frL5 := by rw [hstL5]; exact Thread.curFrame_append_singleton ..
                  ihave #Hlp5_L5 := arc_localPlace_of_allocInfo frL5 5 id5 ba5 .Bool arcSz1 arcAl1 (by rw [hfnL5, hfnL4]; ops_fast) (hlocsL5.get (by simp)) $$ Hinfo5
                  ihave #Hlp6_L5 := arc_localPlace_of_allocInfo frL5 6 id6 ba6 arcUsizeTy arcSz8 arcAl8 (by rw [hfnL5, hfnL4]; ops_fast) (hlocsL5.get (by simp)) $$ Hinfo6
                  ihave Hpl5_L5 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid stL5.th frL5 5 id5 ba5 .Bool arcSz1 arcAl1 hcurL5 $$ Hlp5_L5
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hun5 Hp6 Hp2 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok6 Htok11 HdropRes] Hpl5_L5
                  iintro %pd5 %tyd5 ⟨%hpd5, %htyd5⟩; subst hpd5 htyd5
                  have hcmp_eq : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Eq (compare (Int.ofNat prev) 1) =
                      (.Bool (decide (prev = 1)), .Bool) := by
                    by_cases hp1 : prev = 1
                    · subst hp1; rfl
                    · have hne_i : Int.ofNat prev ≠ 1 := fun h => hp1 (Int.ofNat.inj h)
                      have hne_c : compare (Int.ofNat prev) 1 ≠ .eq := fun hc => hne_i (Int.compare_eq_eq.mp hc)
                      have hd_f : decide (prev = 1) = false := decide_eq_false hp1
                      cases hcmp : compare (Int.ofNat prev) 1 with
                      | lt => simp [GlobalEnv.evalRelOp, hd_f]
                      | eq => exact absurd hcmp hne_c
                      | gt => simp [GlobalEnv.evalRelOp, hd_f]
                  let P_bin : IProp GF := iprop(localPlace X86_64 frL5 6 id6 ba6 arcUsizeTy arcSz8 arcAl8 ∗
                    live_place_pts X86_64 pc0.env (stackPlace id6 ba6) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy)
                  have Hbin0 : P_bin ⊢@{IProp GF}
                      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask stL5.th
                        (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName 6⟩)) (.Constant (.Int 1) arcUsizeTy))
                        (fun vr tyr => iprop(⌜vr = .Bool (decide (prev = 1)) ∧ tyr = .Bool⌝ ∗
                          live_place_pts X86_64 pc0.env (stackPlace id6 ba6) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy)) :=
                    lval_binOp_rel_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                      (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask) stL5.th .Eq _ _ _ P_bin (by
                      iintro ⟨#Hlp6_L5, Hp6⟩
                      ihave Hld6 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                        stL5.th frL5 6 id6 ba6 arcUsizeTy arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat prev))
                        hcurL5 (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp6_L5 [Hp6]; · (dsimp only [stackPlace]; iexact Hp6)
                      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld6
                      iintro %vl %tl ⟨⟨%hvl, %htl⟩, Hp6⟩; subst hvl htl
                      ihave Hc1 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                        (E := ⊤) (F := ci.entryMask) stL5.th 1 arcUsizeTy $$ []; · itrivial
                      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp6] Hc1
                      iintro %vr %tr ⟨%hvr, %htr⟩; subst hvr htr
                      iexists arcUsizeInt, (Int.ofNat prev), 1
                      isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
                      rw [hcmp_eq]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hp6)
                  ihave Hbin := Hbin0 $$ [Hp6]; · (dsimp only [P_bin]; iframe Hlp6_L5 Hp6)
                  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hun5 Hp2 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok6 Htok11 HdropRes] Hbin
                  iintro %vb5 %tb5 ⟨⟨%hvb5, %htb5⟩, Hp6⟩; subst hvb5 htb5
                  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_bool_wf _⟩)
                  isplitl [Hun5]; · (dsimp only [stackPlace]; iexact Hun5)
                  isplitr; · iapply (show ⊢@{IProp GF} val_valid X86_64 pc0.env (.Bool (decide (prev = 1))) .Bool from by unfold val_valid; itrivial)
                  simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  iintro Hp5 %stL6 %hsrL6
                  obtain ⟨frL6, hstL6, hfnL6, hlocL6⟩ := arc_sameRuntime_frame hsrL6 hstL5
                  have hlocsL6 : MainLocals frL6.locals _ := hlocL6 ▸ hlocsL5
                  -- Loop [6]: Switch on `Move(_5)` (`prev == 1` falls through to `[7..22]`; `prev ≠ 1` runs `SD 6; _0 := (); Break 0`)
                  let Q_join : Thread (BasicMem X86_64) → IProp GF := fun th_j => iprop(⌜prev = 1 ∧ Thread.SameRuntime stL6.th th_j⌝ ∗
                    stackSlotTok X86_64 id6 .Stack ba6 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id6 ba6) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy ∗
                    stackSlotTok X86_64 id5 .Stack ba5 arcSz1 arcAl1 ∗ live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (.Bool (decide (prev = 1))) .Bool ∗
                    stackSlotTok X86_64 id2 .Stack ba2 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat prev)) arcUsizeTy ∗
                    stackSlotTok X86_64 id11 .Stack ba11 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id11 ba11) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
                    stackSlotTok X86_64 id1 .Stack ba1 arcSz8 arcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
                    stackSlotTok X86_64 id0 .Stack ba0 arcSz0 arcAl1 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ba0) (.own 1) arcUnitTy ∗ DropRes)
                  iapply (last_switch_bool' ?_ Q_join); { ops_fast }
                  iintro %mOpS %mmOpS %⟨hopS, hviS⟩
                  rw [arc_opLowers_moveLocal hopS] at hviS; rw [arc_valueInst_loadLocal hviS]
                  have hcurL6 : stL6.th.curFrame = .ret frL6 := by rw [hstL6]; exact Thread.curFrame_append_singleton ..
                  ihave #Hlp5_L6 := arc_localPlace_of_allocInfo frL6 5 id5 ba5 .Bool arcSz1 arcAl1 (by rw [hfnL6, hfnL5, hfnL4]; ops_fast) (hlocsL6.get (by simp)) $$ Hinfo5
                  ihave Hld5_L6 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                    stL6.th frL6 5 id5 ba5 .Bool arcSz1 arcAl1 (.own 1) (.Bool (decide (prev = 1)))
                    hcurL6 (arc_bool_wf _) arc_bool_noSafePtrs $$ Hlp5_L6 [Hp5]; · (dsimp only [stackPlace]; iexact Hp5)
                  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                    [Hp6 Hp2 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok6 Htok11 HdropRes] Hld5_L6
                  iintro %vb %tb ⟨⟨%hvb, %htb⟩, Hp5⟩; subst hvb htb
                  -- Branch join continuation (`prev = 1`: `SD 6` -> `fence` -> `Box::from_raw` -> `Drop` -> `Break 0`)
                  ihave #Hfallthrough := myArcDropU64_fallthrough g_ptrs f_ptrs v_ptrs out err ov ptw oe ncs TermPost hfn_dom
                    aid ptr cap γ data hptr_pos hptr_al8 hptr_inb0 hptr_prov ci LAstPost.empty cont
                    id0 ba0 id1 ba1 hpos1 hal1 hinb1_8 id11 ba11 id2 ba2 id5 ba5 id6 ba6 prev frL6 stL6.th hstL6
                    (hfnL6.trans (hfnL5.trans hfnL4)) hlocsL6 $$ []; · iframe Hinfo0 Hinfo1 Hcache
                  by_cases hp1 : prev = 1
                  · -- `prev = 1`: `decide (prev = 1) = true` -> branch `0` (`statements = []`)
                    have hd_t : decide (prev = 1) = true := decide_eq_true hp1
                    iexists true, _
                    isplitr; · (ipureintro; rw [hd_t]; exact ⟨rfl, rfl, rfl⟩)
                    isplitl [Hp5 Hp6 Hp2 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok6 Htok11 HdropRes]
                    · iintro %st_br %hsr_br; dsimp only [MiniRust.LLBC.Block.statements]
                      iapply last_nil; dsimp only [LAstPost.switchBranch, Q_join]
                      isplitr; · (ipureintro; exact ⟨hp1, hsr_br⟩)
                      dsimp only [stackPlace]
                      iframe Htok6 Hp6 Htok5 Hp5 Htok2 Hp2 Htok11 Hp11 Htok1 Hp1 Htok0 Hun0 HdropRes
                    · iapply (arc_iprop_eq_entails ?_) $$ Hfallthrough; rfl
                  · -- `prev ≠ 1`: `decide (prev = 1) = false` -> branch `1` (`SD 6; _0 := (); Break 0`)
                    have hd_f : decide (prev = 1) = false := decide_eq_false hp1
                    iexists false, _
                    isplitr; · (ipureintro; rw [hd_f]; exact ⟨rfl, rfl, rfl⟩)
                    isplitl [Hp5 Hp6 Hp2 Hp11 Hp1 Hun0 Htok0 Htok1 Htok2 Htok5 Htok6 Htok11 HdropRes]
                    · iintro %st_br %hsr_br; dsimp only [MiniRust.LLBC.Block.statements]
                      obtain ⟨fr_br0, hst_br0, hfn_br0, hloc_br0⟩ := arc_sameRuntime_frame hsr_br hstL6
                      have hlocs_br0 : MainLocals fr_br0.locals _ := hloc_br0 ▸ hlocsL6
                      iapply (arc_step_sd_live 6 arcUsizeTy arcSz8 arcAl8 fr_br0 hst_br0
                        (hfn_br0.trans (hfnL6.trans (hfnL5.trans hfnL4))) hlocs_br0
                        (by ops_fast) (by ops_fast) (by ops_fast) (arc_u64_wf _) id6 ba6 (.Int (Int.ofNat prev)) (by simp))
                      isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { iexact Hp6 }
                      iintro %fr_br1 %st_br1 %⟨hfn_br1, hlocs_br1, hst_br1⟩
                      ihave #Hlp0_br1 := arc_localPlace_of_allocInfo fr_br1 0 id0 ba0 arcUnitTy arcSz0 arcAl1
                        (by rw [hfn_br1]; ops_fast) (hlocs_br1.get (by simp)) $$ Hinfo0
                      iapply (arc_step_assignUnit_uninit (ctx := ctx) (ci := ci) (st := st_br1) rfl rfl rfl rfl
                        (by ops_fast) (by ops_fast) (by ops_fast) fr_br1 hst_br1 id0 ba0) $$ Hlp0_br1 [Hun0]; { dsimp only [stackPlace]; iexact Hun0 }
                      iintro Hp0 %st_br2 %hsr_br2
                      obtain ⟨fr_br2, hst_br2, hfn_br2, hloc_br2⟩ := arc_sameRuntime_frame hsr_br2 hst_br1
                      have hlocs_br2 : MainLocals fr_br2.locals _ := hloc_br2 ▸ hlocs_br1
                      iapply last_break_switchBranch'
                      iintro %th_end %hsr_end
                      obtain ⟨fr_b, hth_b, hfn_b, hloc_b⟩ := arc_sameRuntime_frame hsr_end hst_br2
                      dsimp only [Q_after]
                      iexists fr_b, id5, ba5
                      isplitr; · (ipureintro; exact ⟨hth_b, hfn_b.trans (hfn_br2.trans hfn_br1), hloc_b ▸ hlocs_br2⟩)
                      dsimp only [stackPlace]
                      iframe Htok5 Hp5 Htok2 Hp2 Htok11 Hp11 Htok1 Hp1 Htok0 Hp0
                    · iapply (arc_iprop_eq_entails ?_) $$ Hfallthrough; rfl
                · -- After `Loop`: `[10] StorageDead 5`, `[11] StorageDead 2`, `[12] Return`
                  iintro %th_brk %st10 %hsr10 ⟨%fr_b, %id5, %ba5, %⟨hth_b, hfn_b, hlocs_b⟩, Htok5, Hp5, Htok2, Hp2, Htok11, Hp11, Htok1, Hp1, Htok0, Hp0⟩
                  obtain ⟨fr10, hst10, hfn10, hloc10⟩ := arc_sameRuntime_frame hsr10 hth_b
                  have hlocs10 : MainLocals fr10.locals _ := hloc10 ▸ hlocs_b
                  iapply (arc_step_sd_live 5 .Bool arcSz1 arcAl1 fr10 hst10 (hfn10.trans hfn_b) hlocs10
                    (by ops_fast) (by ops_fast) arc_bool_layout (arc_bool_wf _) id5 ba5 (.Bool (decide (prev = 1))) (by simp))
                  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hp5]; { iexact Hp5 }
                  iintro %fr11 %st11 %⟨hfn11, hlocs11, hst11⟩
                  iapply (arc_step_sd_live 2 arcUsizeTy arcSz8 arcAl8 fr11 hst11 hfn11 hlocs11
                    (by ops_fast) (by ops_fast) (by ops_fast) (arc_u64_wf _) id2 ba2 (.Int (Int.ofNat prev)) (by simp))
                  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
                  iintro %fr12 %st12 %⟨hfn12, hlocs12, hst12⟩
                  have hperm12 : List.Perm fr12.locals.entries
                      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) ::
                        [(⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) := by
                    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by ops_fast]
                    exact hlocs12.perm.trans (List.Perm.swap ..)
                  iapply (last_return_entry fr12 (by rw [hst12]; simp)
                    ⟨ba0, some (id0, ())⟩ unitValue id0 arcSz0 arcAl1
                    [(⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]
                    hperm12 rfl (by rw [hret_ty_eq]; exact arc_unit_layout)
                    (by rw [hret_ty_eq]; exact arc_unit_wf _) (by rw [hret_ty_eq]; exact arc_unit_noSafePtrs))
                  isplitl [Htok0]; · iexact Htok0
                  isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
                  isplitl [Htok11 Hp11 Htok1 Hp1]
                  · dsimp only [listSep]
                    isplitl [Htok11 Hp11]
                    · iunfold live_local_slot_res; iexists id11, arcSz8, arcAl8, arcRawPtrTy
                      isplitr; · (ipureintro; exact ⟨by ops_fast, arc_rawPtr_layout, rfl⟩)
                      isplitl [Htok11]; · iexact Htok11
                      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy); dsimp only [stackPlace]; iexact Hp11
                    isplitl [Htok1 Hp1]
                    · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcMyArcU64Ty
                      isplitr; · (ipureintro; exact ⟨by ops_fast, arc_myArcU64_layout, rfl⟩)
                      isplitl [Htok1]; · iexact Htok1
                      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty); dsimp only [stackPlace]; iexact Hp1
                    · itrivial
                  isplitl [Htok]; · iexact Htok
                  ipureintro; rfl

end MyArcAstProofs

end LLBC.Showcases.UnsafeCellAndArcImported

