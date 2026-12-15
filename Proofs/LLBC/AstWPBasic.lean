/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.AstWPCore

/-!
# Structured LLBC AST Program Logic — Basic Statements, Inversions & Assignments

Companion module to `Proofs.LLBC.AstWPCore` and `Proofs.LLBC.AstWP`:
- Section 1: Generalized `AstStmtsLower` inversion & CFG alignment helpers.
- Section 2: `StorageLive`, `StorageDead`, `PlaceMention`, `SetDiscriminant`, and `Assign`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open LLBC.IrisExt

section AstWPHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ## Section 1: Generalized `AstStmtsLower` Inversions & CFG Alignment Helpers -/

theorem astStmtsLower_storageLive_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.StorageLive loc :: rest)) :
    (Bool.or (loc == 0) (decide (loc ≤ argCount)) = true ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest) ∨
    (Bool.or (loc == 0) (decide (loc ≤ argCount)) = false ∧ loc ∈ userLocals ∧
      polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.StorageLive loc) ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest) := by
  cases h with
  | storageLiveSkip => exact .inl ⟨by assumption, by assumption⟩
  | storageLiveEmit => exact .inr ⟨by assumption, by assumption, by assumption, by assumption⟩

theorem astStmtsLower_storageDead_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.StorageDead loc :: rest)) :
    (Bool.or (loc == 0) (decide (loc ≤ argCount)) = true ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest) ∨
    (Bool.or (loc == 0) (decide (loc ≤ argCount)) = false ∧ loc ∈ userLocals ∧
      polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.StorageDead loc) ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest) := by
  cases h with
  | storageDeadSkip => exact .inl ⟨by assumption, by assumption⟩
  | storageDeadEmit => exact .inr ⟨by assumption, by assumption, by assumption, by assumption⟩

theorem astStmtsLower_placeMention_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {place : MiniRust.LLBC.Place} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.PlaceMention place :: rest)) :
    ∃ mPlace,
      polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.PlaceMention mPlace) ∧
      PlaceLowers krate ptrSize bundle place mPlace ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest := by
  cases h with
  | placeMention _ _ _ _ _ _ _ _ _ mPlace _ hat hpl hrest => exact ⟨mPlace, hat, hpl, hrest⟩

theorem astStmtsLower_setDiscriminant_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {dest : MiniRust.LLBC.Place} {vid : MiniRust.LLBC.VariantId} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.SetDiscriminant dest vid :: rest)) :
    ∃ ref mDest,
      dest.ty = .Adt ref ∧
      polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.SetDiscriminant mDest ref.id vid) ∧
      PlaceLowers krate ptrSize bundle dest mDest ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest := by
  cases h with
  | setDiscriminant _ _ _ _ _ _ _ _ _ ref _ mDest _ hty hat hpl hrest =>
    exact ⟨ref, mDest, hty, hat, hpl, hrest⟩

theorem astStmtsLower_assign_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Assign dest rval :: rest)) :
    (∃ mDest mRval withRetag,
      withRetag = (rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty) ∧
      polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.Assign mDest mRval) ∧
      PlaceLowers krate ptrSize bundle dest mDest ∧
      RvalueLowers krate ptrSize bundle rval dest.ty mRval ∧
      (withRetag = true → polyBlockStmtAtKind? pf.blocks curBb (stmtIdx + 1) expectedKind = some (.Validate mDest false)) ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks
        curBb (stmtIdx + (if withRetag then 2 else 1)) exits rest) ∨
    (∃ op srcPlace boxPlace elem mDest tgt innerVal,
      rval = .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op ∧
      (op = .Copy srcPlace ∨ op = .Move srcPlace) ∧
      srcPlace.kind = .Projection boxPlace elem ∧
      polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.Assign mDest (.UnOp (.Cast (.Transmute tgt)) innerVal)) ∧
      PlaceLowers krate ptrSize bundle dest mDest ∧
      TyLowers krate ptrSize bundle dest.ty tgt ∧
      ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy krate boxPlace.ty = true ∧
          PlaceLowers krate ptrSize bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
       OperandLowers krate ptrSize bundle op innerVal) ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest) ∨
    (∃ ref ptrOp extraOps ptrTmp extraTmps mDest destTyId withRetag initStmts boxSlice fullSs term,
      rval = .Aggregate (.Adt ref none none) (ptrOp :: extraOps) ∧
      isLoweredBoxTy krate dest.ty = true ∧
      withRetag = (!tyDefinitelyNoRetag krate dest.ty) ∧
      (ptrTmp :: extraTmps).Nodup ∧
      AstBoxAdtOpsLower krate ptrSize bundle pf.locals userLocals (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts ∧
      PlaceLowers krate ptrSize bundle dest mDest ∧
      TyLowers krate ptrSize bundle dest.ty destTyId ∧
      boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
        ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++ (if withRetag then [.Validate mDest false] else []) ∧
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := term, kind := expectedKind } ∧
      stmtIdx + boxSlice.length ≤ fullSs.length ∧
      (fullSs.drop stmtIdx).take boxSlice.length = boxSlice ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + boxSlice.length) exits rest) := by
  cases h with
  | assignSimple _ _ _ _ _ _ _ _ _ _ mDest mRval withRetag _ hwt hat hpl hrv hval hrest =>
    exact .inl ⟨mDest, mRval, withRetag, hwt, hat, hpl, hrv, hval, hrest⟩
  | assignBoxDerefTransmute _ _ _ _ _ _ _ _ _ op srcPlace boxPlace elem mDest tgt innerVal _
      hop hproj hat hpl hty hinner hrest =>
    exact .inr (.inl ⟨op, srcPlace, boxPlace, elem, mDest, tgt, innerVal, rfl, hop, hproj,
      hat, hpl, hty, hinner, hrest⟩)
  | assignBoxAdt _ _ _ _ _ _ _ _ _ ref ptrOp extraOps ptrTmp extraTmps mDest destTyId withRetag
      initStmts boxSlice fullSs term _ hbox hwt hnodup hops hpl hty hslice hblk hle htake hrest =>
    exact .inr (.inr ⟨ref, ptrOp, extraOps, ptrTmp, extraTmps, mDest, destTyId, withRetag,
      initStmts, boxSlice, fullSs, term, rfl, hbox, hwt, hnodup, hops, hpl, hty,
      hslice, hblk, hle, htake, hrest⟩)

theorem astStmtsLower_return_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {rest : List MiniRust.LLBC.Statement}
    (hreg : expectedKind = .Regular) (hret_none : exits.ret = none)
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Return :: rest)) :
    ∃ fullSs,
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Return, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] := by
  cases h with
  | returnStmt _ _ _ _ _ _ _ fullSs term _ _ hblk hle hdrop hcases =>
    rcases hcases with ⟨_, rfl⟩ | ⟨hne, _⟩ | ⟨_, retBb, _, hsome⟩
    · exact ⟨fullSs, hblk, hle, hdrop⟩
    · exact absurd hreg hne
    · rw [hret_none] at hsome; cases hsome

theorem astStmtsLower_break_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx depth : Nat} {exits : PolyStructuredExits}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Break depth :: rest)) :
    ∃ target fullSs,
      depth ∉ disabledBrks ∧ exits.brk[depth]? = some target ∧
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto target, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] := by
  cases h with
  | breakStmt _ _ _ _ _ _ _ _ target fullSs _ _ hnd hbrk hblk hle hdrop =>
    exact ⟨target, fullSs, hnd, hbrk, hblk, hle, hdrop⟩

theorem astStmtsLower_continue_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx depth : Nat} {exits : PolyStructuredExits}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Continue depth :: rest)) :
    ∃ target fullSs,
      exits.cont[depth]? = some target ∧
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto target, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] := by
  cases h with
  | continueStmt _ _ _ _ _ _ _ _ target fullSs _ _ hcont hblk hle hdrop =>
    exact ⟨target, fullSs, hcont, hblk, hle, hdrop⟩

theorem astStmtsLower_unreachable_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.UndefinedBehavior :: rest)) :
    ∃ fullSs,
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Unreachable, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] := by
  cases h with
  | unreachableStmt _ _ _ _ _ _ _ fullSs _ _ hblk hle hdrop => exact ⟨fullSs, hblk, hle, hdrop⟩

theorem astStmtsLower_unwindResume_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {rest : List MiniRust.LLBC.Statement}
    (hreg : expectedKind = .Regular)
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.UnwindResume :: rest)) :
    ∃ fullSs,
      lookupBlock? pf.blocks curBb =
        some { statements := fullSs, terminator := .Intrinsic .Abort [] (.Local 0) none, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] := by
  cases h with
  | unwindResumeStmt _ _ _ _ _ _ _ fullSs term _ _ hblk hle hdrop hcases =>
    rcases hcases with ⟨hclean, _⟩ | ⟨_, rfl⟩
    · rw [hreg] at hclean; cases hclean
    · exact ⟨fullSs, hblk, hle, hdrop⟩

theorem astStmtsLower_unwindTerminate_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {funId : MiniRust.LLBC.FunDeclId} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.UnwindTerminate funId :: rest)) :
    ∃ fullSs,
      lookupBlock? pf.blocks curBb =
        some { statements := fullSs, terminator := .Intrinsic .Abort [] (.Local 0) none, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] := by
  cases h with
  | unwindTerminateStmt _ _ _ _ _ _ _ _ fullSs _ _ hblk hle hdrop => exact ⟨fullSs, hblk, hle, hdrop⟩

theorem astStmtsLower_panic_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {call : MiniRust.LLBC.Call} {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Panic call onUnwind :: rest)) :
    ∃ fullSs,
      lookupBlock? pf.blocks curBb =
        some { statements := fullSs, terminator := .Intrinsic .Abort [] (.Local 0) none, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] := by
  cases h with
  | panicStmt _ _ _ _ _ _ _ _ _ fullSs _ _ hblk hle hdrop => exact ⟨fullSs, hblk, hle, hdrop⟩

theorem astStmtsLower_assert_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Assert data onUnwind :: rest)) :
    ∃ abortBb nextOut fullSs u8Id mCond,
      lookupBlock? pf.blocks curBb =
        some { statements := fullSs,
               terminator := .Switch (.UnOp (.Cast (.Transmute u8Id)) mCond) [(if data.expected then 1 else 0, nextOut)] abortBb,
               kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] ∧
      operandTy data.cond = .Scalar .Bool ∧
      OperandLowers krate ptrSize bundle data.cond mCond ∧
      bundle.polyTypes[u8Id]? = some (.Int astU8IntTy) ∧
      lookupBlock? pf.blocks abortBb =
        some { statements := [],
               terminator := if data.onFailureIsUb then .Unreachable else .Intrinsic .Abort [] (.Local 0) none,
               kind := expectedKind } ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest := by
  cases h with
  | assertStmt _ _ _ _ _ _ _ abortBb nextOut _ _ fullSs u8Id mCond _ _ hblk hle hdrop hty hop hu8 hab hrest =>
    exact ⟨abortBb, nextOut, fullSs, u8Id, mCond, hblk, hle, hdrop, hty, hop, hu8, hab, hrest⟩

theorem astStmtsLower_loop_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {body : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Loop body :: rest)) :
    (∃ headerBb afterBb fullSs,
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto headerBb, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        false inCleanup false expectedKind (disabledBrks.map (· + 1)) headerBb 0
        (exits.enterLoop afterBb headerBb) body.statements ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        true inCleanup canReturn expectedKind disabledBrks afterBb 0 exits rest) ∨
    (∃ headerBb fullSs,
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto headerBb, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        false inCleanup false expectedKind (0 :: disabledBrks.map (· + 1)) headerBb 0
        ((exits.withNormal none).enterLoop headerBb headerBb) body.statements) := by
  cases h with
  | loopStmtCont _ _ _ _ _ _ _ headerBb afterBb fullSs _ _ _ hblk hle hdrop hbody hrest =>
    exact .inl ⟨headerBb, afterBb, fullSs, hblk, hle, hdrop, hbody, hrest⟩
  | loopStmtDiv _ _ _ _ _ _ _ headerBb fullSs _ _ _ hblk hle hdrop hbody =>
    exact .inr ⟨headerBb, fullSs, hblk, hle, hdrop, hbody⟩

theorem astStmtsLower_switch_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {data : MiniRust.LLBC.SwitchData} {branches : List MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Switch data branches :: rest)) :
    (∃ joinBb fullSs mScrut mCases mFb,
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Switch mScrut mCases mFb, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] ∧
      SwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut ∧
      (mCases.map Prod.fst).Nodup ∧
      AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind
        disabledBrks (exits.withNormal (some joinBb)) branches data.branches mCases ∧
      AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind
        disabledBrks (exits.withNormal (some joinBb)) branches data.fallback mFb ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        true inCleanup canReturn expectedKind disabledBrks joinBb 0 exits rest) ∨
    (∃ fullSs mScrut mCases mFb,
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Switch mScrut mCases mFb, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] ∧
      SwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut ∧
      (mCases.map Prod.fst).Nodup ∧
      AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind
        disabledBrks (exits.withNormal none) branches data.branches mCases ∧
      AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind
        disabledBrks (exits.withNormal none) branches data.fallback mFb) := by
  cases h with
  | switchStmtJoin _ _ _ _ _ _ _ joinBb _ _ fullSs mScrut mCases mFb _ _ hblk hle hdrop hsc hnd hcs hfb hrest =>
    exact .inl ⟨joinBb, fullSs, mScrut, mCases, mFb, hblk, hle, hdrop, hsc, hnd, hcs, hfb, hrest⟩
  | switchStmtDiv _ _ _ _ _ _ _ _ _ fullSs mScrut mCases mFb _ _ hblk hle hdrop hsc hnd hcs hfb =>
    exact .inr ⟨fullSs, mScrut, mCases, mFb, hblk, hle, hdrop, hsc, hnd, hcs, hfb⟩

theorem astStmtsLower_dropConditional_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Drop place fnPtr .Conditional onUnwind :: rest)) :
    ∃ nextOut fullSs mPlace,
      isNoopDestructFnPtr fnPtr = true ∧
      PlaceLowers krate ptrSize bundle place mPlace ∧
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto nextOut, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [.PlaceMention mPlace] ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest := by
  cases h with
  | dropConditional _ _ _ _ _ _ _ nextOut _ _ _ fullSs mPlace _ _ hnoop hpl hblk hle hdrop hrest =>
    exact ⟨nextOut, fullSs, mPlace, hnoop, hpl, hblk, hle, hdrop, hrest⟩

theorem astStmtsLower_call_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Call call dest onUnwind :: rest)) :
    ∃ nextW nextOut uwTgt? isPackedDest retTmp? fullSs nextStmts term mDest callDest,
      lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := term, kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧
      PlaceLowers krate ptrSize bundle dest mDest ∧
      isPackedDest = (placePackedMinAlignAny? krate dest).isSome ∧
      ((∃ callee cc cargs fp, term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
          call.func = .Regular fp ∧ FnPtrLowers krate ptrSize bundle fp callee ∧
          checkCallRegularAbi krate fp cc = true ∧ CallArgsLowers krate ptrSize bundle call.args cargs) ∨
       (∃ fnVal cc cargs, term = .CallIndirect fnVal cc cargs callDest (some nextW) uwTgt? ∧
          ((∃ p mp, call.func = .Move p ∧ PlaceLowers krate ptrSize bundle p mp ∧ fnVal = .Load mp) ∨
           (∃ c, call.func = .Const c ∧ OperandLowers krate ptrSize bundle (.Const c) fnVal)) ∧
          checkCallIndirectAbi argCount call.func cc = true ∧ CallArgsLowers krate ptrSize bundle call.args cargs)) ∧
      ((isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop stmtIdx = [] ∧ callDest = mDest ∧
          nextStmts = [.Validate mDest false]) ∨
       (isPackedDest = true ∧ ∃ retTmp ptyId, retTmp? = some retTmp ∧ retTmp ∉ userLocals ∧
          lookupLocal? pf.locals retTmp = some ptyId ∧ TyLowers krate ptrSize bundle dest.ty ptyId ∧
          fullSs.drop stmtIdx = [.StorageLive retTmp] ∧ callDest = .Local retTmp ∧
          nextStmts = [.Validate (.Local retTmp) false, .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp])) ∧
      lookupBlock? pf.blocks nextW = some { statements := nextStmts, terminator := .Goto nextOut, kind := expectedKind } ∧
      AstUnwindLower krate ptrSize bundle pf argCount userLocals expectedKind disabledBrks exits retTmp? uwTgt? onUnwind ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest := by
  cases h with
  | callStmt _ _ _ _ _ _ _ nextW nextOut uwTgt? isPackedDest retTmp? _ _ _ fullSs nextStmts term
      mDest callDest _ _ hblk hle hpl hpk hterm hdest hnw huw hrest =>
    exact ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hblk, hle, hpl, hpk, hterm, hdest, hnw, huw, hrest⟩

theorem astStmtsLower_dropPrecise_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Drop place fnPtr .Precise onUnwind :: rest)) :
    ∃ nextOut uwOpt fullSs mPlace pt callee packAlign? packedSub?,
      lookupBlock? pf.blocks curBb =
        some { statements := fullSs,
               terminator := .Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? [],
               kind := expectedKind } ∧
      stmtIdx ≤ fullSs.length ∧ fullSs.drop stmtIdx = [] ∧
      PlaceLowers krate ptrSize bundle place mPlace ∧
      TyLowers krate ptrSize bundle place.ty pt ∧
      FnPtrLowers krate ptrSize bundle fnPtr callee ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest := by
  cases h with
  | dropPrecise _ _ _ _ _ _ _ nextOut uwOpt _ _ _ fullSs mPlace pt callee packAlign? packedSub? _ _
      hblk hle hdrop hpl hty hfn _ _ _ hrest =>
    exact ⟨nextOut, uwOpt, fullSs, mPlace, pt, callee, packAlign?, packedSub?,
      hblk, hle, hdrop, hpl, hty, hfn, hrest⟩

/-! ### CFG Position Stepping & `Thread.SameRuntime` Helpers -/

theorem stmtListInst_elim_nil {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {mss : List Statement}
    (h : ss = []) (hs : StmtListInst T bundle prog tbl env fnLocals ss mss) : mss = [] := by
  subst h; cases hs; rfl

theorem stmtListInst_elim_cons {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {p : PolyStatement} {ps : List PolyStatement} {mss : List Statement}
    (h : ss = p :: ps) (hnv : ∀ lid, p ≠ .Validate (.Local lid) false)
    (hs : StmtListInst T bundle prog tbl env fnLocals ss mss) :
    ∃ ms mRest, mss = ms :: mRest ∧ StmtInst T bundle prog tbl env p ms ∧
      StmtListInst T bundle prog tbl env fnLocals ps mRest := by
  subst h
  cases hs with
  | cons _ _ ms mRest hi hr => exact ⟨ms, mRest, rfl, hi, hr⟩
  | skipNoSafePtrValidate lid _ _ _ _ _ _ => exact absurd rfl (hnv lid)

theorem stmtListInst_elim_validate {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {mDest : PolyPlaceExpr} {ps : List PolyStatement} {mss : List Statement}
    (h : ss = .Validate mDest false :: ps)
    (hs : StmtListInst T bundle prog tbl env fnLocals ss mss) :
    (∃ lid lty, mDest = .Local lid ∧ fnLocals.get ⟨mkName lid⟩ = some lty ∧
      (!tyHasSafePtr lty) = true ∧ StmtListInst T bundle prog tbl env fnLocals ps mss) ∨
    (∃ mmDest mRest, PlaceInst T bundle prog tbl env mDest mmDest ∧
      mss = .Validate mmDest false :: mRest ∧ StmtListInst T bundle prog tbl env fnLocals ps mRest) := by
  subst h
  cases hs with
  | cons _ _ ms mRest hi hr =>
    cases hi with
    | validate _ _ mmDest hpl => exact .inr ⟨mmDest, mRest, hpl, rfl, hr⟩
  | skipNoSafePtrValidate lid lty _ _ hloc hno hr =>
    exact .inl ⟨lid, lty, rfl, hloc, hno, hr⟩

theorem astPos_standard_block {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    (hnodrop : isPolyDropTerm pos.pbb.terminator = false) :
    BlockInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals pos.pbb pos.mbb ∧
    pos.mTail = [] ∧
    pos.mbb.statements = pos.mPref ++ pos.mSuff := by
  cases pos.hbi_split with
  | standard _ hstd _ hmTail _ =>
    refine ⟨hstd, hmTail, ?_⟩
    rw [pos.hprefix_eq, pos.hsplit, hmTail, List.append_nil]
  | dropNoop _ _ _ _ _ _ _ _ _ hterm => simp [hterm, isPolyDropTerm] at hnodrop
  | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm => simp [hterm, isPolyDropTerm] at hnodrop

theorem astPos_block_end_standard {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    (hnodrop : isPolyDropTerm pos.pbb.terminator = false)
    (hdrop : pos.pbb.statements.drop pos.stmtIdx = []) :
    pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb ∧
    (pos.fr.next_stmt == pos.mbb.statements.len) = true ∧
    TermInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv pos.pbb.terminator pos.mbb.terminator ∧
    pos.mbb.kind = pos.pbb.kind := by
  obtain ⟨hstd, _, hmbb⟩ := astPos_standard_block pos hnodrop
  have hmSuff : pos.mSuff = [] := stmtListInst_elim_nil hdrop pos.hsuff_inst
  have hmbb' : pos.mbb.statements = pos.mPref ++ [] := by rw [hmbb, hmSuff]
  refine ⟨?_, ?_, hstd.term_ok, hstd.kind_eq⟩
  · rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  · rw [pos.hfr_stmt, hmbb']; exact specList_len_eq_true_of_nil rfl

noncomputable def astPos_jump_block {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    {allowEmpty' inCleanup' canReturn' : Bool} {expectedKind' : BbKind}
    {disabledBrks' : List Nat} {targetBb : Nat} {exits' : PolyStructuredExits}
    {stmts' : List MiniRust.LLBC.Statement}
    {pbb' : PolyBasicBlock} {th' : Thread (BasicMem T)}
    (hjmp : th.jumpToBlock ⟨mkName targetBb⟩ = .ret th')
    (hpbb' : lookupBlock? ctx.pf.blocks targetBb = some pbb')
    (hreg' : expectedKind' = .Regular) (hret' : exits'.ret = none)
    (hnorm' : ∀ nb, exits'.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb)
    (hlower' : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) allowEmpty' inCleanup' canReturn' expectedKind'
      disabledBrks' targetBb 0 exits' stmts') :
    AstPos T ctx ci th' stmts' :=
  let mbb' := Classical.choose (astFunInst_lookupBlock? ctx.hinst hpbb')
  let hmbb' : ctx.mfn.blocks.get ⟨mkName targetBb⟩ = some mbb' :=
    (Classical.choose_spec (astFunInst_lookupBlock? ctx.hinst hpbb')).1
  let hbi' : AstBlockInst T pc.bundle pc.env.prog ctx.tbl ctx.pf ctx.κ.monoEnv ctx.mfn pbb' mbb' :=
    (Classical.choose_spec (astFunInst_lookupBlock? ctx.hinst hpbb')).2
  let sp := astBlockInst_to_split hbi'
  let stmtPrefix' := Classical.choose sp
  let mTail' := Classical.choose (Classical.choose_spec sp)
  have hsp := Classical.choose_spec (Classical.choose_spec sp)
  let fr' : StackFrame (BasicMem T) := pos.fr.jumpToBlock ⟨mkName targetBb⟩
  { allowEmpty := allowEmpty'
    inCleanup := inCleanup'
    canReturn := canReturn'
    expectedKind := expectedKind'
    disabledBrks := disabledBrks'
    curBb := targetBb
    stmtIdx := 0
    exits := exits'
    pbb := pbb'
    mbb := mbb'
    stmtPrefix := stmtPrefix'
    mTail := mTail'
    mPref := []
    mSuff := stmtPrefix'
    fr := fr'
    hpbb := hpbb'
    hmbb := hmbb'
    hbi := hbi'
    hbi_split := hsp.2.2
    hprefix_eq := hsp.1
    hlist_inst := hsp.2.1
    hsplit := rfl
    hstmt_le := Nat.zero_le _
    hpref_inst := StmtListInst.nil
    hsuff_inst := by simpa using hsp.2.1
    hth_eq := by
      have hj := hjmp
      rw [pos.hth_eq, Thread.jumpToBlock_append_singleton] at hj
      cases hj; rfl
    hfr_func := by dsimp [fr', StackFrame.jumpToBlock]; exact pos.hfr_func
    hfr_pop := by dsimp [fr', StackFrame.jumpToBlock]; exact pos.hfr_pop
    hfr_bb := rfl
    hfr_stmt := rfl
    hfr_extra := by dsimp [fr', StackFrame.jumpToBlock]; exact pos.hfr_extra
    hfr_sorted := by dsimp [fr', StackFrame.jumpToBlock]; exact pos.hfr_sorted
    hlocals_pf := by dsimp [fr', StackFrame.jumpToBlock]; exact pos.hlocals_pf
    hreg := hreg'
    hret_none := hret'
    hnormal_blk := hnorm'
    hlower := hlower' }

@[reducible] noncomputable def astPos_step_stmt_with_locals {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    {pStmt : PolyStatement} {mStmt : Statement} {mRest : List Statement}
    (hs_at : pos.pbb.statements.drop pos.stmtIdx = pStmt :: pos.pbb.statements.drop (pos.stmtIdx + 1))
    (hstmt_le' : pos.stmtIdx + 1 ≤ pos.pbb.statements.length)
    (hinst_stmt : StmtInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv pStmt mStmt)
    (hmsuff : pos.mSuff = mStmt :: mRest)
    (hsuff_rest : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      (pos.pbb.statements.drop (pos.stmtIdx + 1)) mRest)
    {allowEmpty' inCleanup' canReturn' : Bool} {disabledBrks' : List Nat}
    {exits' : PolyStructuredExits} {stmts' : List MiniRust.LLBC.Statement}
    (hret' : exits'.ret = none)
    (hlower' : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) allowEmpty' inCleanup' canReturn' pos.expectedKind
      disabledBrks' pos.curBb (pos.stmtIdx + 1) exits' stmts')
    (locs' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hsorted' : LLBC.IrisExt.specMapSorted locs')
    (hlocals_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)
    (hnorm' : ∀ nb, exits'.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      exact pos.hnormal_blk) :
    let fr' : StackFrame (BasicMem T) :=
      { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
    AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      stmts' :=
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
  { allowEmpty := allowEmpty'
    inCleanup := inCleanup'
    canReturn := canReturn'
    expectedKind := pos.expectedKind
    disabledBrks := disabledBrks'
    curBb := pos.curBb
    stmtIdx := pos.stmtIdx + 1
    exits := exits'
    pbb := pos.pbb
    mbb := pos.mbb
    stmtPrefix := pos.stmtPrefix
    mTail := pos.mTail
    mPref := pos.mPref ++ [mStmt]
    mSuff := mRest
    fr := fr'
    hpbb := pos.hpbb
    hmbb := pos.hmbb
    hbi := pos.hbi
    hbi_split := pos.hbi_split
    hprefix_eq := pos.hprefix_eq
    hlist_inst := pos.hlist_inst
    hsplit := by rw [pos.hsplit, hmsuff]; simp [List.append_assoc]
    hstmt_le := hstmt_le'
    hpref_inst := by
      have htake' : pos.pbb.statements.take (pos.stmtIdx + 1) = pos.pbb.statements.take pos.stmtIdx ++ [pStmt] := by
        have hlt : pos.stmtIdx < pos.pbb.statements.length := by omega
        have hd := List.drop_eq_getElem_cons hlt
        rw [hs_at] at hd
        cases hd
        exact List.take_succ_eq_append_getElem hlt
      rw [htake']
      exact StmtListInst.append pos.hpref_inst
        (StmtListInst.cons pStmt [] mStmt [] hinst_stmt StmtListInst.nil)
    hsuff_inst := hsuff_rest
    hth_eq := rfl
    hfr_func := pos.hfr_func
    hfr_pop := pos.hfr_pop
    hfr_bb := pos.hfr_bb
    hfr_stmt := by dsimp [fr']; rw [pos.hfr_stmt]; simp [List.length_append]
    hfr_extra := pos.hfr_extra
    hfr_sorted := hsorted'
    hlocals_pf := hlocals_pf'
    hreg := pos.hreg
    hret_none := hret'
    hnormal_blk := hnorm'
    hlower := hlower' }

@[reducible] noncomputable def astPos_step_stmt_same_locals {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    {pStmt : PolyStatement} {mStmt : Statement} {mRest : List Statement}
    (hs_at : pos.pbb.statements.drop pos.stmtIdx = pStmt :: pos.pbb.statements.drop (pos.stmtIdx + 1))
    (hstmt_le' : pos.stmtIdx + 1 ≤ pos.pbb.statements.length)
    (hinst_stmt : StmtInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv pStmt mStmt)
    (hmsuff : pos.mSuff = mStmt :: mRest)
    (hsuff_rest : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      (pos.pbb.statements.drop (pos.stmtIdx + 1)) mRest)
    {allowEmpty' inCleanup' canReturn' : Bool} {disabledBrks' : List Nat}
    {exits' : PolyStructuredExits} {stmts' : List MiniRust.LLBC.Statement}
    (hret' : exits'.ret = none)
    (hlower' : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) allowEmpty' inCleanup' canReturn' pos.expectedKind
      disabledBrks' pos.curBb (pos.stmtIdx + 1) exits' stmts')
    (hnorm' : ∀ nb, exits'.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      exact pos.hnormal_blk) :
    let fr' : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
    AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      stmts' :=
  astPos_step_stmt_with_locals pos hs_at hstmt_le' hinst_stmt hmsuff hsuff_rest hret' hlower'
    pos.fr.locals pos.hfr_sorted pos.hlocals_pf hnorm'

theorem astPos_at_nonValidate_polyStmt {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    {pStmt : PolyStatement}
    (hat : polyBlockStmtAtKind? ctx.pf.blocks pos.curBb pos.stmtIdx pos.expectedKind = some pStmt)
    (hnv : ∀ lid, pStmt ≠ .Validate (.Local lid) false) :
    ∃ mStmt mRest,
      pos.pbb.statements.drop pos.stmtIdx = pStmt :: pos.pbb.statements.drop (pos.stmtIdx + 1) ∧
      pos.stmtIdx + 1 ≤ pos.pbb.statements.length ∧
      StmtInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv pStmt mStmt ∧
      pos.mSuff = mStmt :: mRest ∧
      StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
        (pos.pbb.statements.drop (pos.stmtIdx + 1)) mRest ∧
      pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb ∧
      (pos.fr.next_stmt == pos.mbb.statements.len) = false ∧
      pos.mbb.statements.indexAtM pos.fr.next_stmt = .ret mStmt := by
  obtain ⟨pbb0, hpbb0, _, hlt0, _, hdrop0, _⟩ := polyBlockStmtAtKind?_some_elim hat
  rw [pos.hpbb] at hpbb0
  cases hpbb0
  obtain ⟨mStmt, mRest, hmsuff, hinst, hrest⟩ := stmtListInst_elim_cons hdrop0 hnv pos.hsuff_inst
  have hmbb_eq : pos.mbb.statements = pos.mPref ++ mStmt :: (mRest ++ pos.mTail) := by
    rw [pos.hprefix_eq, pos.hsplit, hmsuff]
    simp [List.append_assoc]
  refine ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest, ?_, ?_, ?_⟩
  · rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  · rw [pos.hfr_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons rfl
  · rw [pos.hfr_stmt, hmbb_eq]; exact specList_indexAtM_of_cons pos.mPref mStmt _

theorem astPos_at_validate_step_or_skip {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    {pStmt : PolyStatement} {mStmt : Statement} {mRest : List Statement}
    (hs_at : pos.pbb.statements.drop pos.stmtIdx = pStmt :: pos.pbb.statements.drop (pos.stmtIdx + 1))
    (_hstmt_le1 : pos.stmtIdx + 1 ≤ pos.pbb.statements.length)
    (hinst_stmt : StmtInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv pStmt mStmt)
    (hmsuff : pos.mSuff = mStmt :: mRest)
    (hsuff_rest : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      (pos.pbb.statements.drop (pos.stmtIdx + 1)) mRest)
    {mDest : PolyPlaceExpr}
    (hat : polyBlockStmtAtKind? ctx.pf.blocks pos.curBb (pos.stmtIdx + 1) pos.expectedKind = some (.Validate mDest false))
    {allowEmpty' inCleanup' canReturn' : Bool} {disabledBrks' : List Nat}
    {exits' : PolyStructuredExits} {stmts' : List MiniRust.LLBC.Statement}
    (hret' : exits'.ret = none)
    (hlower' : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) allowEmpty' inCleanup' canReturn' pos.expectedKind
      disabledBrks' pos.curBb (pos.stmtIdx + 1 + 1) exits' stmts')
    (hnorm' : ∀ nb, exits'.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      exact pos.hnormal_blk) :
    let fr1 : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
    let th1 : Thread (BasicMem T) :=
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up }
    (∃ lid lty, mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
      (!tyHasSafePtr lty) = true ∧
      ∃ pos2 : AstPos T ctx ci th1 stmts',
        pos2.exits = exits' ∧ pos2.inCleanup = inCleanup' ∧
        pos2.canReturn = canReturn' ∧ pos2.expectedKind = pos.expectedKind ∧
        pos2.disabledBrks = disabledBrks') ∨
    (∃ (mmDest : PlaceExpr) (_mRest : List Statement),
      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
      fr1.func.blocks.get fr1.next_block = some pos.mbb ∧
      (fr1.next_stmt == pos.mbb.statements.len) = false ∧
      pos.mbb.statements.indexAtM fr1.next_stmt = .ret (.Validate mmDest false) ∧
      let fr2 : StackFrame (BasicMem T) := { fr1 with next_stmt := fr1.next_stmt + 1 }
      ∃ pos2 : AstPos T ctx ci
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := ci.up }
          stmts',
        pos2.exits = exits' ∧ pos2.inCleanup = inCleanup' ∧
        pos2.canReturn = canReturn' ∧ pos2.expectedKind = pos.expectedKind ∧
        pos2.disabledBrks = disabledBrks') := by
  intro fr1 th1
  obtain ⟨pbb0, hpbb0, _, hlt0, _, hdrop0, htake0⟩ := polyBlockStmtAtKind?_some_elim hat
  rw [pos.hpbb] at hpbb0
  cases hpbb0
  have htake1 : pos.pbb.statements.take (pos.stmtIdx + 1) = pos.pbb.statements.take pos.stmtIdx ++ [pStmt] := by
    have hlt : pos.stmtIdx < pos.pbb.statements.length := by omega
    have hd := List.drop_eq_getElem_cons hlt
    rw [hs_at] at hd
    cases hd
    exact List.take_succ_eq_append_getElem hlt
  have hmbb_eq1 : pos.mbb.statements = (pos.mPref ++ [mStmt]) ++ mRest ++ pos.mTail := by
    rw [pos.hprefix_eq, pos.hsplit, hmsuff]
    simp [List.append_assoc]
  have hfr1_stmt : fr1.next_stmt = Int.ofNat (pos.mPref ++ [mStmt]).length := by
    dsimp [fr1]; rw [pos.hfr_stmt]; simp [List.length_append]
  have hpref1 : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      (pos.pbb.statements.take (pos.stmtIdx + 1)) (pos.mPref ++ [mStmt]) := by
    rw [htake1]
    exact StmtListInst.append pos.hpref_inst
      (StmtListInst.cons pStmt [] mStmt [] hinst_stmt StmtListInst.nil)
  rcases stmtListInst_elim_validate hdrop0 hsuff_rest with
    ⟨lid, lty, rfl, hloc, hno, hrest⟩ | ⟨mmDest, mRest2, hpl, hmsuff2, hrest⟩
  · refine .inl ⟨lid, lty, rfl, hloc, hno, ⟨{
      allowEmpty := allowEmpty'
      inCleanup := inCleanup'
      canReturn := canReturn'
      expectedKind := pos.expectedKind
      disabledBrks := disabledBrks'
      curBb := pos.curBb
      stmtIdx := pos.stmtIdx + 1 + 1
      exits := exits'
      pbb := pos.pbb
      mbb := pos.mbb
      stmtPrefix := pos.stmtPrefix
      mTail := pos.mTail
      mPref := pos.mPref ++ [mStmt]
      mSuff := mRest
      fr := fr1
      hpbb := pos.hpbb
      hmbb := pos.hmbb
      hbi := pos.hbi
      hbi_split := pos.hbi_split
      hprefix_eq := pos.hprefix_eq
      hlist_inst := pos.hlist_inst
      hsplit := by rw [pos.hsplit, hmsuff]; simp [List.append_assoc]
      hstmt_le := hlt0
      hpref_inst := by
        rw [htake0]
        simpa using StmtListInst.append hpref1
          (StmtListInst.skipNoSafePtrValidate lid lty [] [] hloc hno StmtListInst.nil)
      hsuff_inst := hrest
      hth_eq := rfl
      hfr_func := pos.hfr_func
      hfr_pop := pos.hfr_pop
      hfr_bb := pos.hfr_bb
      hfr_stmt := hfr1_stmt
      hfr_extra := pos.hfr_extra
      hfr_sorted := pos.hfr_sorted
      hlocals_pf := pos.hlocals_pf
      hreg := pos.hreg
      hret_none := hret'
      hnormal_blk := hnorm'
      hlower := hlower' }, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hmbb_eq2 : pos.mbb.statements = (pos.mPref ++ [mStmt]) ++ (.Validate mmDest false) :: (mRest2 ++ pos.mTail) := by
      rw [hmbb_eq1, hmsuff2]
      simp [List.append_assoc]
    refine .inr ⟨mmDest, mRest2, hpl, ?_, ?_, ?_, ⟨{
      allowEmpty := allowEmpty'
      inCleanup := inCleanup'
      canReturn := canReturn'
      expectedKind := pos.expectedKind
      disabledBrks := disabledBrks'
      curBb := pos.curBb
      stmtIdx := pos.stmtIdx + 1 + 1
      exits := exits'
      pbb := pos.pbb
      mbb := pos.mbb
      stmtPrefix := pos.stmtPrefix
      mTail := pos.mTail
      mPref := (pos.mPref ++ [mStmt]) ++ [.Validate mmDest false]
      mSuff := mRest2
      fr := { fr1 with next_stmt := fr1.next_stmt + 1 }
      hpbb := pos.hpbb
      hmbb := pos.hmbb
      hbi := pos.hbi
      hbi_split := pos.hbi_split
      hprefix_eq := pos.hprefix_eq
      hlist_inst := pos.hlist_inst
      hsplit := by rw [pos.hsplit, hmsuff, hmsuff2]; simp [List.append_assoc]
      hstmt_le := hlt0
      hpref_inst := by
        rw [htake0]
        exact StmtListInst.append hpref1
          (StmtListInst.cons (.Validate mDest false) [] (.Validate mmDest false) []
            (.validate mDest false mmDest hpl) StmtListInst.nil)
      hsuff_inst := hrest
      hth_eq := rfl
      hfr_func := pos.hfr_func
      hfr_pop := pos.hfr_pop
      hfr_bb := pos.hfr_bb
      hfr_stmt := by rw [hfr1_stmt]; simp [List.length_append]; omega
      hfr_extra := pos.hfr_extra
      hfr_sorted := pos.hfr_sorted
      hlocals_pf := pos.hlocals_pf
      hreg := pos.hreg
      hret_none := hret'
      hnormal_blk := hnorm'
      hlower := hlower' }, rfl, rfl, rfl, rfl, rfl⟩⟩
    · dsimp [fr1]; rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
    · rw [hfr1_stmt, hmbb_eq2]; exact specList_len_eq_false_of_cons rfl
    · rw [hfr1_stmt, hmbb_eq2]; exact specList_indexAtM_of_cons (pos.mPref ++ [mStmt]) (.Validate mmDest false) _

theorem astFunLowered_local_info {ctx : AstFunCtx T GF pc sem}
    {loc : Nat} (hmem : loc ∈ ctx.sb.locals.map (·.index)) :
    ∃ pty rty,
      lookupLocal? ctx.pf.locals loc = some pty ∧
      (loc, pty) ∈ ctx.pf.locals ∧
      ctx.κ.resolvePoly? pty false 64 = .ok rty ∧
      ctx.mfn.locals.get ⟨mkName loc⟩ = some rty.ty := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsbLocs, _⟩ :=
    astFunLowered_extract ctx.hlower ctx.hsb
  rcases List.mem_map.mp hmem with ⟨ld, hld_mem, rfl⟩
  rcases hsbLocs ld hld_mem with ⟨pty, hlk, _⟩
  have hmem_pf := lookupLocal?_some_mem hlk
  rcases ctx.hinst.locals_ok ld.index pty hmem_pf with ⟨rty, hres, hmfn⟩
  exact ⟨pty, rty, hlk, hmem_pf, hres, hmfn⟩

theorem Thread.SameRuntime.symm {T : Type} [Target T] {th₁ th₂ : Thread (BasicMem T)}
    (h : Thread.SameRuntime th₁ th₂) : Thread.SameRuntime th₂ th₁ := by
  rcases h with ⟨callers, fr₁, fr₂, up, rfl, rfl, hfn, hloc, hpop, hex⟩
  exact ⟨callers, fr₂, fr₁, up, rfl, rfl, hfn.symm, hloc.symm, hpop.symm, hex.symm⟩

theorem Thread.SameRuntime.trans {T : Type} [Target T] {th₁ th₂ th₃ : Thread (BasicMem T)}
    (h12 : Thread.SameRuntime th₁ th₂) (h23 : Thread.SameRuntime th₂ th₃) :
    Thread.SameRuntime th₁ th₃ := by
  rcases h12 with ⟨c1, fr1, fr2, up1, rfl, h2eq, hfn1, hloc1, hpop1, hex1⟩
  rcases h23 with ⟨c2, fr2', fr3, up2, h2eq', rfl, hfn2, hloc2, hpop2, hex2⟩
  rw [h2eq] at h2eq'
  have hup : up1 = up2 := (Thread.mk.inj h2eq').2.2
  have hstk : c1 ++ [fr2] = c2 ++ [fr2'] := (Thread.mk.inj h2eq').1
  have hrev := congrArg List.reverse hstk
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
  have hc : c1 = c2 := by
    have := congrArg List.reverse hrev.2
    simpa using this
  have hfr2 : fr2 = fr2' := hrev.1
  subst hup hc hfr2
  exact ⟨c1, fr1, fr3, up1, rfl, rfl, hfn2.trans hfn1, hloc2.trans hloc1, hpop2.trans hpop1, hex2.trans hex1⟩

theorem localPlace_of_SameRuntime {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
    {callers : SpecList (StackFrame (BasicMem T))} {fr₁ fr₂ : StackFrame (BasicMem T)}
    {up : SpecList (ThinPointer (BasicProvenance Unit))}
    (hsame : Thread.SameRuntime
      { stack := callers ++ [fr₁], state := .Enabled, unwind_payloads := up }
      { stack := callers ++ [fr₂], state := .Enabled, unwind_payloads := up })
    (x : Nat) (id : AllocId) (ba : Address) (ty : Ty) (sz : Size) (al : Align) :
    localPlace T fr₁ x id ba ty sz al ⊢@{IProp GF} localPlace T fr₂ x id ba ty sz al := by
  rcases hsame with ⟨c', f1, f2, u', h1, h2, hfn, hloc, _⟩
  have hf1 : fr₁ = f1 := by
    have := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) h1
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  have hf2 : fr₂ = f2 := by
    have := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) h2
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  subst hf1 hf2
  unfold localPlace
  rw [hfn, hloc]

end AstWPHelpers

/-! ## Section 2: Storage, Simple Statements & Assignments (`LAstWP`) -/

section AstWPStmtsAndAssign

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

theorem last_wp_elim {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} {th : Thread (BasicMem T)}
    {exits0 : PolyStructuredExits} {inCleanup0 canReturn0 : Bool}
    {expectedKind0 : BbKind} {disabledBrks0 : List Nat}
    (Rf : IProp GF) (tail : List MiniRust.LLBC.Statement)
    (pos : AstPos T ctx ci th (stmts ++ tail))
    (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (hst : st.th = th)
    (hmeta : pos.exits = exits0 ∧ pos.inCleanup = inCleanup0 ∧
      pos.canReturn = canReturn0 ∧ pos.expectedKind = expectedKind0 ∧
      pos.disabledBrks = disabledBrks0) :
    LAstWP ctx ci TermPost F stmts post st -∗
    Rf -∗
    □ AstExitsMatch exits0 (LAstPost.frameL Rf post) outerExits -∗
    (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = exits0 ∧
        pos'.inCleanup = inCleanup0 ∧
        pos'.canReturn = canReturn0 ∧
        pos'.expectedKind = expectedKind0 ∧
        pos'.disabledBrks = disabledBrks0⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th := by
  rcases hmeta with ⟨rfl, rfl, rfl, rfl, rfl⟩
  subst hst
  unfold LAstWP
  iintro Hwp HRf #Hexits Htail
  iapply Hwp $$ %Rf %tail %pos %outerExits HRf Hexits Htail

theorem monoStmtsWP_wand {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (mStmts : List Statement) (th : Thread (BasicMem T))
    (Φ₁ Φ₂ : Thread (BasicMem T) → IProp GF) :
    (∀ th', Φ₁ th' -∗ Φ₂ th') -∗
    MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid F th mStmts Φ₁ -∗
    MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid F th mStmts Φ₂ := by
  induction mStmts generalizing th with
  | nil =>
    iintro Hwand H1
    dsimp only [MonoStmtsWP]
    iapply Hwand $$ H1
  | cons mStmt mRest ih =>
    iintro Hwand H1
    dsimp only [MonoStmtsWP]
    inext
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hwand] H1
    iintro %th1 ⟨%c1, %fr1, %c0, %fr0, %hp, Hrest⟩
    iexists c1, fr1, c0, fr0
    isplitr; · ipureintro; exact hp
    iapply (ih _) $$ Hwand Hrest

theorem last_storageLive_skip {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hskip : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = true) :
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro Hrest %Rf %tail %pos %outerExits HRf #Hexits Htail
  have hlower_rest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) pos.allowEmpty pos.inCleanup pos.canReturn
      pos.expectedKind pos.disabledBrks pos.curBb pos.stmtIdx pos.exits (rest ++ tail) := by
    rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨_, hr⟩ | ⟨hns, _⟩
    · exact hr
    · rw [hskip] at hns; cases hns
  let pos' : AstPos T ctx ci st.th (rest ++ tail) := { pos with hlower := hlower_rest }
  let st' : AstState T ctx ci rest := ⟨st.th, ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hrest' := Hrest $$ %st' []
  · ipureintro; rfl
  iapply Hrest' $$ %Rf %tail %pos' %outerExits HRf Hexits Htail

theorem last_storageDead_skip {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hskip : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = true) :
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st := by
  unfold LAstWP
  iintro Hrest %Rf %tail %pos %outerExits HRf #Hexits Htail
  have hlower_rest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) pos.allowEmpty pos.inCleanup pos.canReturn
      pos.expectedKind pos.disabledBrks pos.curBb pos.stmtIdx pos.exits (rest ++ tail) := by
    rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨_, hr⟩ | ⟨hns, _⟩
    · exact hr
    · rw [hskip] at hns; cases hns
  let pos' : AstPos T ctx ci st.th (rest ++ tail) := { pos with hlower := hlower_rest }
  let st' : AstState T ctx ci rest := ⟨st.th, ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hrest' := Hrest $$ %st' []
  · ipureintro; rfl
  iapply Hrest' $$ %Rf %tail %pos' %outerExits HRf Hexits Htail

theorem last_storageLive_fresh {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (pty : PolyTyId) (rty : ResolvedTy) (sz : Size) (al : Align)
    (hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
        (∀ (id : AllocId) (ba : Address) (fr' : StackFrame (BasicMem T))
           (st' : AstState T ctx ci rest),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted fr'.locals ∧
            fr'.func = ctx.mfn ∧
            fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) } ∧
            (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y) ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          localPlace T fr' loc id ba rty.ty sz al -∗
          locOwn (GF := GF) ci.γf (.alloc id) pty .bot -∗
          LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, huser, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  have hmfn_ty : pos.fr.func.locals.get ⟨mkName loc⟩ = some rty.ty := by
    rcases ctx.hinst.locals_ok loc pty hmem with ⟨rty0, hres0, hmfn0⟩
    have h1 : ctx.κ.resolvePoly? pty false 64 = resolvePoly? T pc.bundle ctx.κ.monoEnv pty false := rfl
    rw [hres] at h1; rw [← h1] at hres0; cases hres0
    rw [pos.hfr_func]; exact hmfn0
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave ⟨%hget_none, Hcont⟩ := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  ihave Hsl := lstmt_storageLive_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr loc pty
    (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hres hlay hwf hmfn_ty hget_none $$ []
  · itrivial
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsl
  iintro %th1 ⟨%id, %ba, %⟨hgt, hal, hinb, hsorted', hne_get, hth1⟩, Hloc, Hown⟩
  let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) }
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    fun_pf_locals_insertOnly_preserves pos.hlocals_pf hmem
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
      locs' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  have hloc' : localPlace T { pos.fr with locals := locs' } loc id ba rty.ty sz al ⊢@{IProp GF}
      localPlace T fr' loc id ba rty.ty sz al := by
    unfold localPlace; dsimp only [fr']; exact .rfl
  ihave Hloc' := hloc' $$ Hloc
  ihave Hwp := Hcont $$ %id %ba %fr' %st' [] Hloc' Hown
  · ipureintro
    exact ⟨hgt, hal, hinb, hsorted', pos.hfr_func, rfl, hne_get, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

theorem last_storageLive_raw_fresh {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (ty : Ty) (sz : Size) (al : Align)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
        (∀ (id : AllocId) (ba : Address) (fr' : StackFrame (BasicMem T))
           (st' : AstState T ctx ci rest),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted fr'.locals ∧
            fr'.func = ctx.mfn ∧
            fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) } ∧
            (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y) ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          stackSlotTok T id .Stack ba sz al -∗
          live_place_pts_uninit T pc.env
            { ptr := ({ addr := ba, provenance := some (id, ()) } :
                ThinPointer (BasicProvenance Unit)).widen none, aligned := true }
            (.own 1) ty -∗
          LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, huser, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  obtain ⟨pty, _, _, hmem_pf, _, _⟩ := astFunLowered_local_info huser
  have hmfn_fr : pos.fr.func.locals.get ⟨mkName loc⟩ = some ty := by rw [pos.hfr_func]; exact hmfn
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave ⟨%hget_none, Hcont⟩ := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName loc⟩ ty sz al
    (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hmfn_fr hlay hwf hget_none $$ []
  · itrivial
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsl
  iintro %th1 ⟨%id, %ba, %⟨hgt, hal, hinb, hsorted', _, hne_get, hth1⟩, Htok, Huninit⟩
  let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) }
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    fun_pf_locals_insertOnly_preserves pos.hlocals_pf hmem_pf
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
      locs' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hwp := Hcont $$ %id %ba %fr' %st' [] Htok Huninit
  · ipureintro
    exact ⟨hgt, hal, hinb, hsorted', pos.hfr_func, rfl, hne_get, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

theorem last_storageLive_reuse {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (pty : PolyTyId) (rty : ResolvedTy) (sz : Size) (al : Align)
    (hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (old_id : AllocId) (old_ba : Address),
          localPlace T fr loc old_id old_ba rty.ty sz al ∗
          locOwn (GF := GF) ci.γf (.alloc old_id) pty .bot ∗
          (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜new_ptr.provenance = some (new_id, ()) ∧
              0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
              SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              LLBC.IrisExt.specMapSorted fr'.locals ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y) ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗
            locOwn (GF := GF) ci.γf (.alloc new_id) pty .bot -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%old_id, %old_ba, Hloc_old, Hown_old, Hcont⟩
  ihave Hsl := lstmt_storageLive_reuse_uninit_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr loc pty old_id old_ba
    (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hres hlay hwf $$ Hloc_old Hown_old
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsl
  iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', hne_get, hth1⟩, Hloc_new, Hown_new⟩
  let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ new_ptr
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    fun_pf_locals_insertOnly_preserves pos.hlocals_pf hmem
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
      locs' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  have hloc' : localPlace T { pos.fr with locals := locs' } loc new_id new_ptr.addr rty.ty sz al ⊢@{IProp GF}
      localPlace T fr' loc new_id new_ptr.addr rty.ty sz al := by
    unfold localPlace; dsimp only [fr']; exact .rfl
  ihave Hloc' := hloc' $$ Hloc_new
  ihave Hwp := Hcont $$ %new_id %new_ptr %fr' %st' [] Hloc' Hown_new
  · ipureintro
    exact ⟨hnp, hgt, hal, hinb, hsorted', pos.hfr_func, rfl, hne_get, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

private theorem lstmt_lupd {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {TermPost : TerminationInfo → IProp GF} {tid : ThreadId} {F : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement} {P : IProp GF}
    {Φ : Thread (BasicMem T) → IProp GF} :
    ⊢@{IProp GF}
      LUpd1 κ γt γf ⊤ F P -∗
      (P -∗ LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F F self stmt Φ) -∗
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F F self stmt Φ := by
  unfold LUpd1 LUpd LStmtWP
  iintro Hupd Hk Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HP⟩
  ihave Hk' := Hk $$ HP
  iapply Hk' $$ Hframe' Hpool'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Logical update converting any live stack slot `locOwn γf (.alloc id) pty v` into `.bot`
    given a cleanup wand `ownValPlace ... pty v ==∗ live_place_pts_uninit ... rty.ty`. -/
theorem lupd_loc_stack_deinit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal) :
    ⊢@{IProp GF}
      locOwn (GF := GF) γf (.alloc id) pty v -∗
      (∀ (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al)⌝ -∗
        alloc_info (T := T) id .Stack ba sz al -∗
        ownValPlace κ γt (stackPlace id ba) pty v ==∗
          live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty) -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty .bot) := by
  iintro Hown Hclean
  iapply (LUpd_frame_only κ γt γf F)
  iintro Hframe
  imod (LLBCFrame.loc_acc κ γt γf (.alloc id) pty v) $$ Hown Hframe with ⟨Hcell, Hclose⟩
  unfold locCells
  icases Hcell with ⟨%ba, %sz, %al, %rty, %⟨hres, hlay⟩, Htok, Hval⟩
  obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? κ hres
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok', #Hinfo⟩
  ihave Hclean1 := Hclean $$ %ba %sz %al %rty [] Hinfo Hval
  · ipureintro; exact ⟨hres, hlay⟩
  imod Hclean1 with Huninit
  ihave Hclosed := Hclose $$ %.bot [Htok' Huninit]
  · iexists ba, sz, al, rty
    isplitr; · ipureintro; exact ⟨hres, hlay⟩
    isplitl [Htok']; · iexact Htok'
    rw [ownValPlace_bot κ hres hgp γt (stackPlace id ba)]
    iexact Huninit
  imod Hclosed with ⟨Hframe', Hown'⟩
  imodintro
  isplitl [Hframe']; · iexact Hframe'
  iexact Hown'

/-- `StorageLive` reuse rule for an initialized `locOwn` stack slot (`v : LLBCVal`, e.g. at a
    `Loop` `continue` back-edge), converting `ownValPlace` to uninitialized before reallocating. -/
theorem last_storageLive_reuse_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (pty : PolyTyId) (rty : ResolvedTy) (sz : Size) (al : Align)
    (hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (old_id : AllocId) (old_ba : Address) (v : LLBCVal),
          localPlace T fr loc old_id old_ba rty.ty sz al ∗
          locOwn (GF := GF) ci.γf (.alloc old_id) pty v ∗
          (ownValPlace ctx.κ ci.γt (stackPlace old_id old_ba) pty v ==∗
            live_place_pts_uninit T pc.env (stackPlace old_id old_ba) (.own 1) rty.ty) ∗
          (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜new_ptr.provenance = some (new_id, ()) ∧
              0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
              SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              LLBC.IrisExt.specMapSorted fr'.locals ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y) ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗
            locOwn (GF := GF) ci.γf (.alloc new_id) pty .bot -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%old_id, %old_ba, %v, Hloc_old, Hown_old, Hclean, Hcont⟩
  have hlp_elim : localPlace T pos.fr loc old_id old_ba rty.ty sz al ⊢@{IProp GF}
      (iprop(⌜pos.fr.func.locals.get ⟨mkName loc⟩ = some rty.ty ∧
          pos.fr.locals.get ⟨mkName loc⟩ = some { addr := old_ba, provenance := some (old_id, ()) }⌝ ∗
        alloc_info (GF := GF) (T := T) old_id .Stack old_ba sz al) : IProp GF) := by
    unfold localPlace; exact .rfl
  ihave Hloc_u := hlp_elim $$ Hloc_old
  icases Hloc_u with ⟨%hloc_pure, #Hinfo_old⟩
  rw [← pos.hth_eq]
  iapply (lstmt_lupd (κ := ctx.κ) (γt := ci.γt) (γf := ci.γf)
    (SpawnOblig := threadWP pc.env TermPost) (TermPost := NoErrPost) (tid := ci.tid)
    (F := F) (self := st.th) (stmt := .StorageLive ⟨mkName loc⟩)) $$ [Hown_old Hclean]
  · iapply (lupd_loc_stack_deinit ctx.κ ci.γt ci.γf old_id pty v) $$ Hown_old
    iintro %ba' %sz' %al' %rty' %⟨hres', hlay'⟩ #Hinfo' Hval
    have hrty : rty' = rty := by rw [hres] at hres'; cases hres'; rfl
    subst hrty
    icases alloc_info_agree (T := T) old_id .Stack .Stack ba' old_ba sz' sz al' al $$ Hinfo' Hinfo_old
      with ⟨_, %hba, _, _⟩
    subst hba
    iapply Hclean $$ Hval
  · iintro Hown_bot
    have hloc_re : alloc_info (GF := GF) (T := T) old_id .Stack old_ba sz al ⊢@{IProp GF}
        localPlace T pos.fr loc old_id old_ba rty.ty sz al := by
      iintro #Hi
      unfold localPlace
      isplitr
      · ipureintro; exact hloc_pure
      · iexact Hi
    ihave Hloc' := hloc_re $$ Hinfo_old
    ihave Hsl := lstmt_storageLive_reuse_uninit_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr loc pty old_id old_ba
        (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hres hlay hwf $$ Hloc' Hown_bot
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf Htail Hcont] Hsl
    iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', hne_get, hth1⟩, Hloc_new, Hown_new⟩
    let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ new_ptr
    let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
    let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
    have hth1_eq : th1 =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hth1]
      exact congrArg (fun th : Thread (BasicMem T) =>
        ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
           state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
    have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
      fun_pf_locals_insertOnly_preserves pos.hlocals_pf hmem
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
        locs' hsorted' hlocs_pf'
    let st' : AstState T ctx ci rest :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
       ⟨tail, ⟨pos'⟩⟩⟩
    have hloc_res : localPlace T { pos.fr with locals := locs' } loc new_id new_ptr.addr rty.ty sz al ⊢@{IProp GF}
        localPlace T fr' loc new_id new_ptr.addr rty.ty sz al := by
      unfold localPlace; dsimp only [fr']; exact .rfl
    ihave Hloc_fin := hloc_res $$ Hloc_new
    ihave Hwp := Hcont $$ %new_id %new_ptr %fr' %st' [] Hloc_fin Hown_new
    · ipureintro
      exact ⟨hnp, hgt, hal, hinb, hsorted', pos.hfr_func, rfl, hne_get, rfl⟩
    rw [hth1_eq]
    iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [fr'] at pos' st'
    iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

/-- Raw reuse `Statement.StorageLive` rule consuming uninitialized `stackSlotTok ∗ live_place_pts_uninit`. -/
theorem last_storageLive_raw_reuse_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (ty : Ty) (sz : Size) (al : Align)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (old_id : AllocId) (old_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜fr.locals.get ⟨mkName loc⟩ = some old_ptr ∧ old_ptr.provenance = some (old_id, ())⌝ ∗
          stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ∗
          (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜new_ptr.provenance = some (new_id, ()) ∧
              0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
              SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              LLBC.IrisExt.specMapSorted fr'.locals ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y) ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            stackSlotTok T new_id .Stack new_ptr.addr sz al -∗
            live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, huser, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  obtain ⟨pty, _, _, hmem_pf, _, _⟩ := astFunLowered_local_info huser
  have hmfn_fr : pos.fr.func.locals.get ⟨mkName loc⟩ = some ty := by rw [pos.hfr_func]; exact hmfn
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%old_id, %old_ptr, %⟨hloc, hprov⟩, Htok_old, Hun_old, Hcont⟩
  ihave Hsl := lstmt_storageLive_raw_reuse_uninit_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    NoErrPost ci.tid (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName loc⟩ ty sz al
    old_ptr old_id (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hmfn_fr hlay hwf hloc hprov
    $$ [Htok_old Hun_old]
  · isplitl [Htok_old]; · iexact Htok_old
    iexact Hun_old
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsl
  iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', _hloc_get, hne_get, hth1⟩, Htok_new, Hun_new⟩
  let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ new_ptr
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ := by
    intro l p hget_l
    by_cases hl : l = ⟨mkName loc⟩
    · subst hl; exact ⟨loc, pty, hmem_pf, rfl⟩
    · rw [hne_get l hl] at hget_l; exact pos.hlocals_pf l p hget_l
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
      locs' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hwp := Hcont $$ %new_id %new_ptr %fr' %st' [] Htok_new Hun_new
  · ipureintro
    exact ⟨hnp, hgt, hal, hinb, hsorted', pos.hfr_func, rfl, hne_get, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

/-- Raw reuse `Statement.StorageLive` rule consuming initialized `stackSlotTok ∗ live_place_pts`. -/
theorem last_storageLive_raw_reuse_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (ty : Ty) (sz : Size) (al : Align)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (old_id : AllocId) (old_ptr : ThinPointer (BasicProvenance Unit)) (v_old : MrValue),
          ⌜fr.locals.get ⟨mkName loc⟩ = some old_ptr ∧ old_ptr.provenance = some (old_id, ())⌝ ∗
          stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
          live_place_pts T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ∗
          (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜new_ptr.provenance = some (new_id, ()) ∧
              0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
              SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              LLBC.IrisExt.specMapSorted fr'.locals ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y) ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            stackSlotTok T new_id .Stack new_ptr.addr sz al -∗
            live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, huser, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  obtain ⟨pty, _, _, hmem_pf, _, _⟩ := astFunLowered_local_info huser
  have hmfn_fr : pos.fr.func.locals.get ⟨mkName loc⟩ = some ty := by rw [pos.hfr_func]; exact hmfn
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%old_id, %old_ptr, %v_old, %⟨hloc, hprov⟩, Htok_old, Hpts_old, Hcont⟩
  ihave Hsl := lstmt_storageLive_raw_reuse_live_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    NoErrPost ci.tid (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName loc⟩ ty sz al
    old_ptr old_id v_old (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hmfn_fr hlay hwf hloc hprov
    $$ [Htok_old Hpts_old]
  · isplitl [Htok_old]; · iexact Htok_old
    iexact Hpts_old
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsl
  iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', _hloc_get, hne_get, hth1⟩, Htok_new, Hun_new⟩
  let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ new_ptr
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ := by
    intro l p hget_l
    by_cases hl : l = ⟨mkName loc⟩
    · subst hl; exact ⟨loc, pty, hmem_pf, rfl⟩
    · rw [hne_get l hl] at hget_l; exact pos.hlocals_pf l p hget_l
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
      locs' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hwp := Hcont $$ %new_id %new_ptr %fr' %st' [] Htok_new Hun_new
  · ipureintro
    exact ⟨hnp, hgt, hal, hinb, hsorted', pos.hfr_func, rfl, hne_get, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

/-- Unified raw `Statement.StorageLive` rule handling both `none` and `some old_ptr` (e.g. inside loops). -/
theorem last_storageLive_raw_any {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (ty : Ty) (sz : Size) (al : Align)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        (match fr.locals.get ⟨mkName loc⟩ with
          | none => emp
          | some old_ptr =>
            ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
              stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
              live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ∗
        (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
           (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted fr'.locals ∧
            fr'.func = ctx.mfn ∧
            fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
            (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y) ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al -∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty -∗
          LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, huser, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  obtain ⟨pty, _, _, hmem_pf, _, _⟩ := astFunLowered_local_info huser
  have hmfn_fr : pos.fr.func.locals.get ⟨mkName loc⟩ = some ty := by rw [pos.hfr_func]; exact hmfn
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave ⟨Hold, Hcont⟩ := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  ihave Hsl := lstmt_storageLive_raw_any_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    NoErrPost ci.tid (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName loc⟩ ty sz al
    (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hmfn_fr hlay hwf $$ Hold
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsl
  iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', _hloc_get, hne_get, hth1⟩, Htok_new, Hun_new⟩
  let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ new_ptr
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ := by
    intro l p hget_l
    by_cases hl : l = ⟨mkName loc⟩
    · subst hl; exact ⟨loc, pty, hmem_pf, rfl⟩
    · rw [hne_get l hl] at hget_l; exact pos.hlocals_pf l p hget_l
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
      locs' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hwp := Hcont $$ %new_id %new_ptr %fr' %st' [] Htok_new Hun_new
  · ipureintro
    exact ⟨hnp, hgt, hal, hinb, hsorted', pos.hfr_func, rfl, hne_get, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

theorem last_storageDead_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (pty : PolyTyId) (rty : ResolvedTy) (sz : Size) (al : Align)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (id : AllocId) (ba : Address),
          localPlace T fr loc id ba rty.ty sz al ∗
          locOwn (GF := GF) ci.γf (.alloc id) pty .bot ∗
          (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜fr.locals.remove ⟨mkName loc⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
              LLBC.IrisExt.specMapSorted locals' ∧
              locals'.get ⟨mkName loc⟩ = none ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = locals' ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageDead ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%id, %ba, Hloc, Hown, Hcont⟩
  ihave Hsd := lstmt_storageDead_uninit_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr loc pty id ba
    (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hres $$ Hloc Hown
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsd
  iintro %th1 ⟨%locals', %⟨hrem, hsorted', hnone', hne_get, hth1⟩⟩
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locals' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locals', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locals'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    fun_pf_locals_remove_preserves pos.hfr_sorted pos.hlocals_pf hrem
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageDead loc) hmsuff hrest_inst pos.hret_none hrest
      locals' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hwp := Hcont $$ %locals' %fr' %st' []
  · ipureintro; exact ⟨hrem, hsorted', hnone', hne_get, pos.hfr_func, rfl, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locals' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

/-- Initialized `locOwn` `Statement.StorageDead` rule (`v : LLBCVal`, e.g. initialized
    `Copy`/non-`Drop` locals): converts `ownValPlace` to `live_place_pts_uninit` inside `LLBCFrame`
    and frees the stack slot cleanly. -/
theorem last_storageDead_deinit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (pty : PolyTyId) (rty : ResolvedTy) (sz : Size) (al : Align)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (id : AllocId) (ba : Address) (v : LLBCVal),
          localPlace T fr loc id ba rty.ty sz al ∗
          locOwn (GF := GF) ci.γf (.alloc id) pty v ∗
          (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
            live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty) ∗
          (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜fr.locals.remove ⟨mkName loc⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
              LLBC.IrisExt.specMapSorted locals' ∧
              locals'.get ⟨mkName loc⟩ = none ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = locals' ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageDead ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%id, %ba, %v, Hloc, Hown, Hclean, Hcont⟩
  have hlp_elim : localPlace T pos.fr loc id ba rty.ty sz al ⊢@{IProp GF}
      (iprop(⌜pos.fr.func.locals.get ⟨mkName loc⟩ = some rty.ty ∧
          pos.fr.locals.get ⟨mkName loc⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
        alloc_info (GF := GF) (T := T) id .Stack ba sz al) : IProp GF) := by
    unfold localPlace; exact .rfl
  ihave Hloc_u := hlp_elim $$ Hloc
  icases Hloc_u with ⟨%hloc_pure, #Hinfo_old⟩
  rw [← pos.hth_eq]
  iapply (lstmt_lupd (κ := ctx.κ) (γt := ci.γt) (γf := ci.γf)
    (SpawnOblig := threadWP pc.env TermPost) (TermPost := NoErrPost) (tid := ci.tid)
    (F := F) (self := st.th) (stmt := .StorageDead ⟨mkName loc⟩)) $$ [Hown Hclean]
  · iapply (lupd_loc_stack_deinit ctx.κ ci.γt ci.γf id pty v) $$ Hown
    iintro %ba' %sz' %al' %rty' %⟨hres', _⟩ #Hinfo' Hval
    have hrty : rty' = rty := by rw [hres] at hres'; cases hres'; rfl
    subst hrty
    icases alloc_info_agree (T := T) id .Stack .Stack ba' ba sz' sz al' al $$ Hinfo' Hinfo_old
      with ⟨_, %hba, _, _⟩
    subst hba
    iapply Hclean $$ Hval
  · iintro Hown_bot
    have hloc_re : alloc_info (GF := GF) (T := T) id .Stack ba sz al ⊢@{IProp GF}
        localPlace T pos.fr loc id ba rty.ty sz al := by
      iintro #Hi
      unfold localPlace
      isplitr
      · ipureintro; exact hloc_pure
      · iexact Hi
    ihave Hloc' := hloc_re $$ Hinfo_old
    ihave Hsd := lstmt_storageDead_uninit_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr loc pty id ba
        (congrArg Thread.stack pos.hth_eq) pos.hfr_sorted hres $$ Hloc' Hown_bot
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf Htail Hcont] Hsd
    iintro %th1 ⟨%locals', %⟨hrem, hsorted', hnone', hne_get, hth1⟩⟩
    let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locals' }
    let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locals', next_stmt := pos.fr.next_stmt + 1 }
    have hth1_eq : th1 =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hth1]
      exact congrArg (fun th : Thread (BasicMem T) =>
        ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
           state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
    have hlocs_pf' : ∀ l p, locals'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
      fun_pf_locals_remove_preserves pos.hfr_sorted pos.hlocals_pf hrem
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageDead loc) hmsuff hrest_inst pos.hret_none hrest
        locals' hsorted' hlocs_pf'
    let st' : AstState T ctx ci rest :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
       ⟨tail, ⟨pos'⟩⟩⟩
    ihave Hwp := Hcont $$ %locals' %fr' %st' []
    · ipureintro; exact ⟨hrem, hsorted', hnone', hne_get, pos.hfr_func, rfl, rfl⟩
    rw [hth1_eq]
    iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locals' }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [fr'] at pos' st'
    iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

/-- Convenience `locOwn` `Statement.StorageDead` rule when `ownValPlace` reduces to `live_place_pts`. -/
theorem last_storageDead_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (pty : PolyTyId) (rty : ResolvedTy) (sz : Size) (al : Align)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (id : AllocId) (ba : Address) (v : LLBCVal),
          localPlace T fr loc id ba rty.ty sz al ∗
          locOwn (GF := GF) ci.γf (.alloc id) pty v ∗
          (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
            ∃ mrVal : MrValue,
              live_place_pts T pc.env (stackPlace id ba) (.own 1) mrVal rty.ty) ∗
          (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜fr.locals.remove ⟨mkName loc⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
              LLBC.IrisExt.specMapSorted locals' ∧
              locals'.get ⟨mkName loc⟩ = none ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = locals' ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st := by
  refine last_storageDead_deinit hns pty rty sz al hres hlay P ?_
  iintro HP %fr %hp
  ihave ⟨%id, %ba, %v, Hloc, Hown, Hpts, Hcont⟩ := hstep $$ HP %fr []
  · ipureintro; exact hp
  iexists id, ba, v
  isplitl [Hloc]; · iexact Hloc
  isplitl [Hown]; · iexact Hown
  isplitl [Hpts]
  · iintro Hval
    ihave Hpts1 := Hpts $$ Hval
    imod Hpts1 with ⟨%mrVal, Hlive⟩
    imodintro
    iapply (live_place_pts_to_uninit pc.env (stackPlace id ba) (.own 1) mrVal rty.ty) $$ Hlive
  · iexact Hcont

theorem last_storageDead_raw_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (ty : Ty) (sz : Size) (al : Align)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (_hwf : ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜fr.locals.get ⟨mkName loc⟩ = some ptr ∧ ptr.provenance = some (id, ())⌝ ∗
          stackSlotTok T id .Stack ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
          (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜fr.locals.remove ⟨mkName loc⟩ = (some ptr, locals') ∧
              LLBC.IrisExt.specMapSorted locals' ∧
              locals'.get ⟨mkName loc⟩ = none ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = locals' ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  have hidx : pos.fr.func.locals.indexAtM ⟨mkName loc⟩ = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [pos.hfr_func, hmfn]; rfl
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageDead ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%id, %ptr, %⟨hget, hprov⟩, Htok, Huninit, Hcont⟩
  obtain ⟨locals', hrem, hsorted', hnone', hne_get⟩ :=
    LLBC.IrisExt.specMap_remove_of_sorted_get_some pos.fr.locals ⟨mkName loc⟩ ptr pos.hfr_sorted hget
  ihave Hsd := lstmt_storageDead_raw_uninit ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName loc⟩ ty sz al ptr locals' id
    (congrArg Thread.stack pos.hth_eq) hidx hlay hrem hprov $$ [Htok Huninit]
  · isplitl [Htok]; · iexact Htok
    iexact Huninit
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsd
  iintro %th1 %hth1
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locals' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locals', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locals'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    fun_pf_locals_remove_preserves pos.hfr_sorted pos.hlocals_pf hrem
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageDead loc) hmsuff hrest_inst pos.hret_none hrest
      locals' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hwp := Hcont $$ %locals' %fr' %st' []
  · ipureintro; exact ⟨hrem, hsorted', hnone', hne_get, pos.hfr_func, rfl, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locals' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

theorem last_storageDead_raw_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (ty : Ty) (sz : Size) (al : Align)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (_hwf : ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ -∗
        ∃ (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue),
          ⌜fr.locals.get ⟨mkName loc⟩ = some ptr ∧ ptr.provenance = some (id, ())⌝ ∗
          stackSlotTok T id .Stack ptr.addr sz al ∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
          (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
             (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜fr.locals.remove ⟨mkName loc⟩ = (some ptr, locals') ∧
              LLBC.IrisExt.specMapSorted locals' ∧
              locals'.get ⟨mkName loc⟩ = none ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = locals' ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  have hidx : pos.fr.func.locals.indexAtM ⟨mkName loc⟩ = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [pos.hfr_func, hmfn]; rfl
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageDead ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave Hfr' := Hfr $$ %pos.fr []
  · ipureintro; exact ⟨pos.hth_eq, pos.hfr_func, pos.hfr_sorted⟩
  icases Hfr' with ⟨%id, %ptr, %v, %⟨hget, hprov⟩, Htok, Hpts, Hcont⟩
  obtain ⟨locals', hrem, hsorted', hnone', hne_get⟩ :=
    LLBC.IrisExt.specMap_remove_of_sorted_get_some pos.fr.locals ⟨mkName loc⟩ ptr pos.hfr_sorted hget
  ihave Hsd := lstmt_storageDead_raw_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName loc⟩ ty sz al ptr locals' id v
    (congrArg Thread.stack pos.hth_eq) hidx hlay hrem hprov $$ [Htok Hpts]
  · isplitl [Htok]; · iexact Htok
    iexact Hpts
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsd
  iintro %th1 %hth1
  let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locals' }
  let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locals', next_stmt := pos.fr.next_stmt + 1 }
  have hth1_eq : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1]
    exact congrArg (fun th : Thread (BasicMem T) =>
      ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
         state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
  have hlocs_pf' : ∀ l p, locals'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
    fun_pf_locals_remove_preserves pos.hfr_sorted pos.hlocals_pf hrem
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageDead loc) hmsuff hrest_inst pos.hret_none hrest
      locals' hsorted' hlocs_pf'
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  ihave Hwp := Hcont $$ %locals' %fr' %st' []
  · ipureintro; exact ⟨hrem, hsorted', hnone', hne_get, pos.hfr_func, rfl, rfl⟩
  rw [hth1_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locals' }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

theorem last_storageDead_none {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {loc : Nat} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    (ty : Ty) (sz : Size) (al : Align)
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (_hwf : ty.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fr : StackFrame (BasicMem T)),
        ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        ⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
        (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
          LAstWP ctx ci TermPost F rest post st')) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  have hmfn_fr : pos.fr.func.locals.get ⟨mkName loc⟩ = some ty := by rw [pos.hfr_func]; exact hmfn
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageDead ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  icases hstep $$ HP with Hfr
  ihave ⟨%hnone, Hcont⟩ := Hfr $$ %pos.fr []
  · ipureintro; exact pos.hth_eq
  ihave Hsd := lstmt_storageDead_none ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr loc ty sz al
    (congrArg Thread.stack pos.hth_eq) hmfn_fr hlay hnone $$ []
  · itrivial
  rw [← pos.hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Htail Hcont] Hsd
  iintro %th1 %hth1; subst hth1
  let fr' : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
  let pos' : AstPos T ctx ci
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
      (rest ++ tail) :=
    astPos_step_stmt_same_locals pos hdrop0 hlt0 (.storageDead loc) hmsuff hrest_inst pos.hret_none hrest
  let st' : AstState T ctx ci rest :=
    ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
     ⟨tail, ⟨pos'⟩⟩⟩
  have hsame : Thread.SameRuntime st.th st'.th := by
    rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr', ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ihave Hwp := Hcont $$ %st' []
  · ipureintro; exact hsame
  conv => rhs; rw [pos.hth_eq]
  iexists (ci.callers ++ [ci.caller_fr]), pos.fr
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr'] at pos' st'
  iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

theorem last_placeMention {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.PlaceMention place :: rest)} (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
          (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.PlaceMention place :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  obtain ⟨mPlace, hat, hpl, hrest⟩ := astStmtsLower_placeMention_inv (by simpa using pos.hlower)
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst with
  | placeMention _ mmPlace hpli =>
    conv => rhs; rw [pos.hth_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
      (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.PlaceMention mmPlace) hbb_fr hne hstmt_at)
    inext
    ihave Hstep := hstep $$ HP %mPlace %mmPlace []
    · ipureintro; exact ⟨hpl, hpli⟩
    have hpm :
        (LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
          (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) ⊢@{IProp GF}
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
          (fun _ _ => iprop(⌜st.th = st.th⌝ ∗
            (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st'))) := by
      iintro Hp
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hp
      iintro %p %ty Hrest_p
      isplitr; · ipureintro; rfl
      iexact Hrest_p
    ihave Hstmt := lstmt_placeMention ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th mmPlace
      (fun th1 => iprop(⌜th1 = st.th⌝ ∗
        (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
          LAstWP ctx ci TermPost F rest post st'))) _ hpm $$ Hstep
    rw [← pos.hth_eq]
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf Htail] Hstmt
    iintro %th1 ⟨%hth1, Hcont⟩
    subst th1
    let fr' : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      astPos_step_stmt_same_locals pos hdrop0 hlt0 (.placeMention mPlace mmPlace hpli) hmsuff hrest_inst pos.hret_none hrest
    let st' : AstState T ctx ci rest :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
       ⟨tail, ⟨pos'⟩⟩⟩
    have hsame : Thread.SameRuntime st.th st'.th := by
      rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr', ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ihave Hwp := Hcont $$ %st' []
    · ipureintro; exact hsame
    conv => rhs; rw [pos.hth_eq]
    iexists (ci.callers ++ [ci.caller_fr]), pos.fr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [fr'] at pos' st'
    iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

theorem last_setDiscriminant {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {vid : MiniRust.LLBC.VariantId}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.SetDiscriminant dest vid :: rest)} (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (ref : MiniRust.LLBC.TypeDeclRef) (mDest : PolyPlaceExpr) (mmDest : PlaceExpr) (disc : Int),
        ⌜dest.ty = .Adt ref ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          variantDiscriminant? pc.bundle ref.id vid = .ok disc⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun p ty => iprop(∃ variants discr_ty disc0 size align var data,
            ⌜ty = .Enum variants discr_ty disc0 size align ∧
              ty.Wf T pc.env.prog ∧
              variants.get disc = some var ∧
              align.isAligned p.ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_pts T pc.env p (.own 1) data var.ty ∗
            live_place_inbounds T p size ∗
            (live_place_pts T pc.env p (.own 1) (.Variant disc data) ty -∗
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st')))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.SetDiscriminant dest vid :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  obtain ⟨ref, mDest, hty, hat, hpl, hrest⟩ :=
    astStmtsLower_setDiscriminant_inv (by simpa using pos.hlower)
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst with
  | setDiscriminant _ _ _ mmDest disc hpli hdisc =>
    conv => rhs; rw [pos.hth_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
      (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.SetDiscriminant mmDest disc) hbb_fr hne hstmt_at)
    inext
    ihave Hstep := hstep $$ HP %ref %mDest %mmDest %disc []
    · ipureintro; exact ⟨hty, hpl, hpli, hdisc⟩
    have hpm :
        (LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun p ty => iprop(∃ variants discr_ty disc0 size align var data,
            ⌜ty = .Enum variants discr_ty disc0 size align ∧
              ty.Wf T pc.env.prog ∧
              variants.get disc = some var ∧
              align.isAligned p.ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_pts T pc.env p (.own 1) data var.ty ∗
            live_place_inbounds T p size ∗
            (live_place_pts T pc.env p (.own 1) (.Variant disc data) ty -∗
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st')))) ⊢@{IProp GF}
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun p ty => iprop(∃ variants discr_ty disc0 size align var data,
            ⌜ty = .Enum variants discr_ty disc0 size align ∧
              ty.Wf T pc.env.prog ∧
              variants.get disc = some var ∧
              align.isAligned p.ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_pts T pc.env p (.own 1) data var.ty ∗
            live_place_inbounds T p size ∗
            (live_place_pts T pc.env p (.own 1) (.Variant disc data) ty -∗
              iprop(⌜st.th = st.th⌝ ∗
                (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st'))))) := by
      iintro Hp
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hp
      iintro %p %ty ⟨%v, %d, %d0, %sz, %al, %var, %data, %hp_e, Hpts_e, Hib_e, Hrest_e⟩
      iexists v, d, d0, sz, al, var, data
      isplitr; · ipureintro; exact hp_e
      isplitl [Hpts_e]; · iexact Hpts_e
      isplitl [Hib_e]; · iexact Hib_e
      iintro Hpts_e'
      isplitr; · ipureintro; rfl
      iapply Hrest_e $$ Hpts_e'
    ihave Hstmt := lstmt_setDiscriminant_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th mmDest disc
      (fun th1 => iprop(⌜th1 = st.th⌝ ∗
        (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
          LAstWP ctx ci TermPost F rest post st'))) _ hpm $$ Hstep
    rw [← pos.hth_eq]
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf Htail] Hstmt
    iintro %th1 ⟨%hth1, Hcont⟩
    subst th1
    let fr' : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      astPos_step_stmt_same_locals pos hdrop0 hlt0
        (.setDiscriminant mDest ref.id vid mmDest disc hpli hdisc) hmsuff hrest_inst pos.hret_none hrest
    let st' : AstState T ctx ci rest :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
       ⟨tail, ⟨pos'⟩⟩⟩
    have hsame : Thread.SameRuntime st.th st'.th := by
      rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr', ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ihave Hwp := Hcont $$ %st' []
    · ipureintro; exact hsame
    conv => rhs; rw [pos.hth_eq]
    iexists (ci.callers ++ [ci.caller_fr]), pos.fr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [fr'] at pos' st'
    iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail

/-- Helper stepping `AstStmtsLower.assignSimple` to `LAstWP`, shared by `last_assign_simple` and
    `last_assign_boxAdt`. -/
private theorem astPos_assignSimple_step {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest rval :: rest)}
    {Rf : IProp GF} {tail : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci st.th (.Assign dest rval :: rest ++ tail))
    {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    {mDest : PolyPlaceExpr} {mRval : PolyValueExpr} {withRetag : Bool}
    (hwt : withRetag = Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty))
    (hat : polyBlockStmtAtKind? ctx.pf.blocks pos.curBb pos.stmtIdx pos.expectedKind = some (.Assign mDest mRval))
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval)
    (hval : withRetag = true → polyBlockStmtAtKind? ctx.pf.blocks pos.curBb (pos.stmtIdx + 1) pos.expectedKind = some (.Validate mDest false))
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) pos.allowEmpty pos.inCleanup pos.canReturn
      pos.expectedKind pos.disabledBrks pos.curBb (pos.stmtIdx + (if withRetag then 2 else 1)) pos.exits (rest ++ tail))
    (Q : PolyPlaceExpr → IProp GF) :
    Rf ∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits ∗
    (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧
        pos'.inCleanup = pos.inCleanup ∧
        pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧
        pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
    ▷ (∀ (mDest' : PolyPlaceExpr) (mRval' : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest' ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval' ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval' mmRval⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Assign mmDest mmRval) (fun th1 => iprop(
            ⌜th1 = st.th⌝ ∗
            (if Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
              (Q mDest' ∗
                ((∀ (mmDestV : PlaceExpr) (thV : Thread (BasicMem T)),
                    ⌜PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV ∧
                      Thread.SameRuntime st.th thV⌝ -∗
                    Q mDest' -∗
                    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                      (.Validate mmDestV false) (fun th2 => iprop(
                        ⌜th2 = thV⌝ ∗
                        (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost F rest post st')))) ∧
                  (∀ lid lty,
                    ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                      (!tyHasSafePtr lty) = true⌝ -∗
                    Q mDest' -∗
                    (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                      LAstWP ctx ci TermPost F rest post st'))))
             else
              (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st'))))) ⊢@{IProp GF}
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits st.th := by
  iintro ⟨HRf, #Hexits, Htail, Hstep⟩
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst with
  | assign _ _ mmDest mmRval hpli hvli =>
    conv => rhs; rw [pos.hth_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
      (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.Assign mmDest mmRval) hbb_fr hne hstmt_at)
    inext
    ihave Hstep := Hstep $$ %mDest %mRval %mmDest %mmRval []
    · ipureintro; exact ⟨hpl, hrv, hpli, hvli⟩
    rw [← pos.hth_eq]
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf Htail] Hstep
    iintro %th1 ⟨%hth1, Hafter⟩
    irevert Hafter
    rw [hth1, ← hwt]
    let fr1 : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
    let th1 : Thread (BasicMem T) :=
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up }
    cases hwr : withRetag
    · rw [hwr] at hrest
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      iintro Hafter
      conv => rhs; rw [pos.hth_eq]
      iexists (ci.callers ++ [ci.caller_fr]), pos.fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let pos1 : AstPos T ctx ci th1 (rest ++ tail) :=
        astPos_step_stmt_same_locals pos hdrop0 hlt0 (.assign mDest mRval mmDest mmRval hpli hvli)
          hmsuff hrest_inst pos.hret_none (by simpa using hrest)
      let st1 : AstState T ctx ci rest := ⟨th1, ⟨tail, ⟨pos1⟩⟩⟩
      have hsame_fin : Thread.SameRuntime st.th st1.th := by
        rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ihave Hwp := Hafter $$ %st1 []
      · ipureintro; exact hsame_fin
      dsimp only [th1, fr1] at pos1
      iapply (last_wp_elim Rf tail pos1 outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail
    · rw [hwr] at hrest
      simp only [↓reduceIte] at hrest ⊢
      iintro Hafter
      conv => rhs; rw [pos.hth_eq]
      iexists (ci.callers ++ [ci.caller_fr]), pos.fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      have hat_val := hval hwr
      have hrest_nop : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
          (ctx.sb.locals.map (·.index)) pos.allowEmpty pos.inCleanup pos.canReturn
          pos.expectedKind pos.disabledBrks pos.curBb (pos.stmtIdx + 1 + 1) pos.exits (rest ++ tail) := by
        simpa [Nat.add_assoc] using hrest
      icases Hafter with ⟨HQ, Hbranch⟩
      rcases astPos_at_validate_step_or_skip pos hdrop0 hlt0 (.assign mDest mRval mmDest mmRval hpli hvli)
          hmsuff hrest_inst hat_val pos.hret_none hrest_nop with
        ⟨lid, lty, rfl, hloc_lid, hno_lid, ⟨pos2, hmeta2⟩⟩ |
        ⟨mmDestV, _mRestV, hpliV, hbbV, hneV, hstmtV, ⟨pos2, hmeta2⟩⟩
      · have hsame_mid : Thread.SameRuntime st.th th1 := by
          rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
        let st2 : AstState T ctx ci rest := ⟨th1, ⟨tail, ⟨pos2⟩⟩⟩
        ihave Hskip := BI.and_elim_r $$ Hbranch
        ihave Hafter2 := Hskip $$ %lid %lty [] HQ
        · ipureintro; exact ⟨rfl, hloc_lid, hno_lid⟩
        ihave Hwp := Hafter2 $$ %st2 []
        · ipureintro; exact hsame_mid
        dsimp only [th1, fr1] at pos2
        iapply (last_wp_elim Rf tail pos2 outerExits rfl hmeta2) $$ Hwp HRf Hexits Htail
      · have hsame_mid : Thread.SameRuntime st.th th1 := by
          rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ihave Hval_fn := BI.and_elim_l $$ Hbranch
        dsimp only [th1] at pos2 hbbV hneV hstmtV
        iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
          (ci.callers ++ [ci.caller_fr]) fr1 ci.up pos.mbb (.Validate mmDestV false) hbbV hneV hstmtV)
        inext
        ihave Hval_step := Hval_fn $$ %mmDestV %th1 [] HQ
        · ipureintro; exact ⟨hpliV, hsame_mid⟩
        iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
          $$ [HRf Htail] Hval_step
        iintro %th2 ⟨%hth2, Hafter2⟩
        subst th2
        let fr2 : StackFrame (BasicMem T) := { fr1 with next_stmt := fr1.next_stmt + 1 }
        let th2 : Thread (BasicMem T) :=
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := ci.up }
        let st2 : AstState T ctx ci rest := ⟨th2, ⟨tail, ⟨pos2⟩⟩⟩
        have hsame2 : Thread.SameRuntime st.th th2 := by
          rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr2, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ihave Hwp := Hafter2 $$ %st2 []
        · ipureintro; exact hsame2
        iexists (ci.callers ++ [ci.caller_fr]), fr1
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        iapply (last_wp_elim Rf tail pos2 outerExits rfl hmeta2) $$ Hwp HRf Hexits Htail

/-- General simple assignment rule covering all `AstRvalueLower` cases (including optional
    retag `.Validate dest false` and `StmtListInst.skipNoSafePtrValidate`). -/
theorem last_assign_simple {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hsimple :
      (∀ (op : MiniRust.LLBC.Operand), rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ (ref : MiniRust.LLBC.TypeDeclRef) (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand),
          rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (P : IProp GF) (Q : PolyPlaceExpr → IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Assign mmDest mmRval) (fun th1 => iprop(
            ⌜th1 = st.th⌝ ∗
            (if Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
              (Q mDest ∗
                ((∀ (mmDestV : PlaceExpr) (thV : Thread (BasicMem T)),
                    ⌜PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV ∧
                      Thread.SameRuntime st.th thV⌝ -∗
                    Q mDest -∗
                    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                      (.Validate mmDestV false) (fun th2 => iprop(
                        ⌜th2 = thV⌝ ∗
                        (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost F rest post st')))) ∧
                  (∀ lid lty,
                    ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                      (!tyHasSafePtr lty) = true⌝ -∗
                    Q mDest -∗
                    (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                      LAstWP ctx ci TermPost F rest post st'))))
             else
              (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st'))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_assign_inv (by simpa using pos.hlower) with
    ⟨mDest, mRval, withRetag, hwt, hat, hpl, hrv, hval, hrest⟩ |
    ⟨op, _, _, _, _, _, _, rfl, _⟩ |
    ⟨ref, ptrOp, extraOps, _, _, _, _, _, _, _, _, _, rfl, hbox, _⟩
  · iapply (astPos_assignSimple_step pos hwt hat hpl hrv hval hrest Q)
    isplitl [HRf]; · iexact HRf
    isplitr; · iexact Hexits
    isplitl [Htail]; · iexact Htail
    inext; iapply hstep $$ HP
  · exact absurd rfl (hsimple.1 op)
  · rcases hsimple.2 with hnb | hna
    · rw [hnb] at hbox; cases hbox
    · exact absurd rfl (hna ref ptrOp extraOps)

/-- High-level uninitialized destination `Assign` rule for `hasNoSafePtrs = true` destinations,
    automatically discharging `withRetag` validation when `rvalueNeedsRetag && !tyDefinitelyNoRetag = false`
    (or via `hrevalidate` when `withRetag = true`). -/
theorem last_assign_noSafePtrs_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hsimple :
      (∀ (op : MiniRust.LLBC.Operand), rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ (ref : MiniRust.LLBC.TypeDeclRef) (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand),
          rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun p ty_dst =>
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
              (fun v ty_src =>
                iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog ∧
                    ty_dst.hasNoSafePtrs = true⌝ ∗
                  live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
                  val_valid T pc.env v ty_dst ∗
                  (if Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
                    (live_place_pts T pc.env p (.own 1) v ty_dst -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                            (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                              live_place_pts T pc.env p' (.own 1) v ty' ∗
                              (live_place_pts T pc.env p' (.own 1) v ty' -∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost F rest post st')))) ∧
                        (∀ lid lty,
                          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st')))
                   else
                    (live_place_pts T pc.env p (.own 1) v ty_dst -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st := by
  let Q : PolyPlaceExpr → IProp GF := fun mDestQ =>
    iprop(∃ (p : MrPlace) (ty_dst : Ty) (v : MrValue),
      ⌜ty_dst.Wf T pc.env.prog ∧ ty_dst.hasNoSafePtrs = true⌝ ∗
      live_place_pts T pc.env p (.own 1) v ty_dst ∗
      (live_place_pts T pc.env p (.own 1) v ty_dst -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDestQ mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                live_place_pts T pc.env p' (.own 1) v ty' ∗
                (live_place_pts T pc.env p' (.own 1) v ty' -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                    LAstWP ctx ci TermPost F rest post st')))) ∧
          (∀ lid lty,
            ⌜mDestQ = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st'))))
  refine last_assign_simple hsimple P Q ?_
  iintro HP %mDest %mRval %mmDest %mmRval %hp
  ihave Hpl := hstep $$ HP %mDest %mRval %mmDest %mmRval []
  · ipureintro; exact hp
  iapply (lstmt_assign_uninit_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) (F₃ := F) st.th mmDest mmRval _ _ BI.entails_refl)
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
  iintro %p %ty_dst Hvl
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hvl
  iintro %v %ty_src ⟨%⟨heq, hwide, hwf, hno⟩, Huninit, Hval, Hafter⟩
  isplitr; · ipureintro; exact ⟨heq, hwide, hwf⟩
  isplitl [Huninit]; · iexact Huninit
  isplitl [Hval]; · iexact Hval
  iintro Hpts
  isplitr; · ipureintro; rfl
  cases hre : Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iapply Hafter $$ Hpts
  · simp only [↓reduceIte]
    isplitl [Hpts Hafter]
    · iexists p, ty_dst, v
      isplitr; · ipureintro; exact ⟨hwf, hno⟩
      isplitl [Hpts]; · iexact Hpts
      iexact Hafter
    · isplit
      · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨%p0, %ty0, %v0, %⟨hwf0, hno0⟩, Hpts0, Hafter0⟩
        rcases hsameV with ⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩
        have hstkV : thV.stack = cV ++ [frV] := by rw [hthV_eq]
        iapply (lstmt_validate_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (F₁ := F) (F₂ := F) thV mmDestV false _ _ BI.entails_refl)
        ihave Hafter_all := Hafter0 $$ Hpts0
        ihave Hafter_l := BI.and_elim_l $$ Hafter_all
        ihave HlocV := Hafter_l $$ %thV %mmDestV []
        · ipureintro; exact ⟨⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩, hpiV⟩
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] HlocV
        iintro %p' %ty' ⟨%⟨hp', hty'⟩, Hpts0', Hcont0⟩
        subst hp' hty'
        iexists v0
        isplitr; · ipureintro; exact ⟨hwf0, ctx.hwide, hno0, ⟨cV, frV, hstkV⟩⟩
        isplitl [Hpts0']; · iexact Hpts0'
        iintro Hpts0''
        isplitr; · ipureintro; rfl
        iapply Hcont0 $$ Hpts0''
      · iintro %lid %lty %hl ⟨%p0, %ty0, %v0, _, Hpts0, Hafter0⟩
        ihave Hafter_all := Hafter0 $$ Hpts0
        ihave Hafter_r := BI.and_elim_r $$ Hafter_all
        iapply Hafter_r $$ %lid %lty []
        ipureintro; exact hl

/-- High-level initialized destination `Assign` rule for `hasNoSafePtrs = true` destinations,
    automatically handling both `withRetag = false` and `withRetag = true` with zero deref obligations. -/
theorem last_assign_noSafePtrs_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hsimple :
      (∀ (op : MiniRust.LLBC.Operand), rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ (ref : MiniRust.LLBC.TypeDeclRef) (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand),
          rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun p ty_dst =>
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
              (fun v ty_src => ∃ v_old,
                iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog ∧
                    ty_dst.hasNoSafePtrs = true⌝ ∗
                  live_place_pts T pc.env p (.own 1) v_old ty_dst ∗
                  val_valid T pc.env v ty_dst ∗
                  (if Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
                    (live_place_pts T pc.env p (.own 1) v ty_dst -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                            (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                              live_place_pts T pc.env p' (.own 1) v ty' ∗
                              (live_place_pts T pc.env p' (.own 1) v ty' -∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost F rest post st')))) ∧
                        (∀ lid lty,
                          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st')))
                   else
                    (live_place_pts T pc.env p (.own 1) v ty_dst -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st := by
  let Q : PolyPlaceExpr → IProp GF := fun mDestQ =>
    iprop(∃ (p : MrPlace) (ty_dst : Ty) (v : MrValue),
      ⌜ty_dst.Wf T pc.env.prog ∧ ty_dst.hasNoSafePtrs = true⌝ ∗
      live_place_pts T pc.env p (.own 1) v ty_dst ∗
      (live_place_pts T pc.env p (.own 1) v ty_dst -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDestQ mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                live_place_pts T pc.env p' (.own 1) v ty' ∗
                (live_place_pts T pc.env p' (.own 1) v ty' -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                    LAstWP ctx ci TermPost F rest post st')))) ∧
          (∀ lid lty,
            ⌜mDestQ = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st'))))
  refine last_assign_simple hsimple P Q ?_
  iintro HP %mDest %mRval %mmDest %mmRval %hp
  ihave Hpl := hstep $$ HP %mDest %mRval %mmDest %mmRval []
  · ipureintro; exact hp
  iapply (lstmt_assign_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) (F₃ := F) st.th mmDest mmRval _ _ BI.entails_refl)
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
  iintro %p %ty_dst Hvl
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hvl
  iintro %v %ty_src ⟨%v_old, %⟨heq, hwide, hwf, hno⟩, Hlive_old, Hval, Hafter⟩
  iexists v_old
  isplitr; · ipureintro; exact ⟨heq, hwide, hwf⟩
  isplitl [Hlive_old]; · iexact Hlive_old
  isplitl [Hval]; · iexact Hval
  iintro Hpts
  isplitr; · ipureintro; rfl
  cases hre : Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iapply Hafter $$ Hpts
  · simp only [↓reduceIte]
    isplitl [Hpts Hafter]
    · iexists p, ty_dst, v
      isplitr; · ipureintro; exact ⟨hwf, hno⟩
      isplitl [Hpts]; · iexact Hpts
      iexact Hafter
    · isplit
      · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨%p0, %ty0, %v0, %⟨hwf0, hno0⟩, Hpts0, Hafter0⟩
        rcases hsameV with ⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩
        have hstkV : thV.stack = cV ++ [frV] := by rw [hthV_eq]
        iapply (lstmt_validate_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (F₁ := F) (F₂ := F) thV mmDestV false _ _ BI.entails_refl)
        ihave Hafter_all := Hafter0 $$ Hpts0
        ihave Hafter_l := BI.and_elim_l $$ Hafter_all
        ihave HlocV := Hafter_l $$ %thV %mmDestV []
        · ipureintro; exact ⟨⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩, hpiV⟩
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] HlocV
        iintro %p' %ty' ⟨%⟨hp', hty'⟩, Hpts0', Hcont0⟩
        subst hp' hty'
        iexists v0
        isplitr; · ipureintro; exact ⟨hwf0, ctx.hwide, hno0, ⟨cV, frV, hstkV⟩⟩
        isplitl [Hpts0']; · iexact Hpts0'
        iintro Hpts0''
        isplitr; · ipureintro; rfl
        iapply Hcont0 $$ Hpts0''
      · iintro %lid %lty %hl ⟨%p0, %ty0, %v0, _, Hpts0, Hafter0⟩
        ihave Hafter_all := Hafter0 $$ Hpts0
        ihave Hafter_r := BI.and_elim_r $$ Hafter_all
        iapply Hafter_r $$ %lid %lty []
        ipureintro; exact hl

/-- General uninitialized destination `Assign` rule (handling optional `withRetag` with general
    deref witness `D`, including safe-pointer/reference assignments). -/
theorem last_assign_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hsimple :
      (∀ (op : MiniRust.LLBC.Operand), rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ (ref : MiniRust.LLBC.TypeDeclRef) (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand),
          rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun p ty_dst =>
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
              (fun v ty_src =>
                iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                  live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
                  val_valid T pc.env v ty_dst ∗
                  (if Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
                    iprop(∃ D : IProp GF,
                      ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v ty_dst).run) @>
                        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                      D ∗
                      (live_place_pts T pc.env p (.own 1) v ty_dst -∗ D -∗
                        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                            ⌜Thread.SameRuntime st.th thV ∧
                              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                                live_place_pts T pc.env p' (.own 1) v ty' ∗ D ∗
                                (live_place_pts T pc.env p' (.own 1) v ty' -∗ D -∗
                                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                    LAstWP ctx ci TermPost F rest post st')))) ∧
                          (∀ lid lty,
                            ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                              (!tyHasSafePtr lty) = true⌝ -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st'))))
                   else
                    iprop(live_place_pts T pc.env p (.own 1) v ty_dst -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st := by
  let Q : PolyPlaceExpr → IProp GF := fun mDestQ =>
    iprop(∃ (p : MrPlace) (ty_dst : Ty) (v : MrValue) (D : IProp GF),
      ⌜ty_dst.Wf T pc.env.prog ∧
        (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v ty_dst).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
      D ∗
      live_place_pts T pc.env p (.own 1) v ty_dst ∗
      (live_place_pts T pc.env p (.own 1) v ty_dst -∗ D -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDestQ mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                live_place_pts T pc.env p' (.own 1) v ty' ∗ D ∗
                (live_place_pts T pc.env p' (.own 1) v ty' -∗ D -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                    LAstWP ctx ci TermPost F rest post st')))) ∧
          (∀ lid lty,
            ⌜mDestQ = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st'))))
  refine last_assign_simple hsimple P Q ?_
  iintro HP %mDest %mRval %mmDest %mmRval %hp
  ihave Hpl := hstep $$ HP %mDest %mRval %mmDest %mmRval []
  · ipureintro; exact hp
  iapply (lstmt_assign_uninit_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) (F₃ := F) st.th mmDest mmRval _ _ BI.entails_refl)
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
  iintro %p %ty_dst Hvl
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hvl
  iintro %v %ty_src ⟨%⟨heq, hwide, hwf⟩, Huninit, Hval, Hafter⟩
  isplitr; · ipureintro; exact ⟨heq, hwide, hwf⟩
  isplitl [Huninit]; · iexact Huninit
  isplitl [Hval]; · iexact Hval
  iintro Hpts
  isplitr; · ipureintro; rfl
  cases hre : Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iapply Hafter $$ Hpts
  · simp only [↓reduceIte]
    icases Hafter with ⟨%D, %hD, HD, Hafter0⟩
    isplitl [HD Hpts Hafter0]
    · iexists p, ty_dst, v, D
      isplitr; · ipureintro; exact ⟨hwf, hD⟩
      isplitl [HD]; · iexact HD
      isplitl [Hpts]; · iexact Hpts
      iexact Hafter0
    · isplit
      · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨%p0, %ty0, %v0, %D0, %⟨hwf0, hD0⟩, HD0, Hpts0, Hafter0⟩
        rcases hsameV with ⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩
        have hstkV : thV.stack = cV ++ [frV] := by rw [hthV_eq]
        iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (F₁ := F) (F₂ := F) thV mmDestV false _ _ BI.entails_refl)
        ihave Hafter_all := Hafter0 $$ Hpts0 HD0
        ihave Hafter_l := BI.and_elim_l $$ Hafter_all
        ihave HlocV := Hafter_l $$ %thV %mmDestV []
        · ipureintro; exact ⟨⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩, hpiV⟩
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] HlocV
        iintro %p' %ty' ⟨%⟨hp', hty'⟩, Hpts0', HD0', Hcont0⟩
        subst hp' hty'
        iexists v0, D0
        isplitr; · ipureintro; exact ⟨hwf0, ctx.hwide, ⟨cV, frV, hstkV⟩, hD0⟩
        isplitl [Hpts0']; · iexact Hpts0'
        isplitl [HD0']; · iexact HD0'
        iintro ⟨Hpts0'', HD0''⟩
        isplitr; · ipureintro; rfl
        iapply Hcont0 $$ Hpts0'' HD0''
      · iintro %lid %lty %hl ⟨%p0, %ty0, %v0, %D0, _, HD0, Hpts0, Hafter0⟩
        ihave Hafter_all := Hafter0 $$ Hpts0 HD0
        ihave Hafter_r := BI.and_elim_r $$ Hafter_all
        iapply Hafter_r $$ %lid %lty []
        ipureintro; exact hl

/-- General initialized destination `Assign` rule (handling optional `withRetag` with general
    deref witness `D`). -/
theorem last_assign_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hsimple :
      (∀ (op : MiniRust.LLBC.Operand), rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ (ref : MiniRust.LLBC.TypeDeclRef) (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand),
          rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun p ty_dst =>
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
              (fun v ty_src => ∃ v_old,
                iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                  live_place_pts T pc.env p (.own 1) v_old ty_dst ∗
                  val_valid T pc.env v ty_dst ∗
                  (if Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
                    iprop(∃ D : IProp GF,
                      ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v ty_dst).run) @>
                        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                      D ∗
                      (live_place_pts T pc.env p (.own 1) v ty_dst -∗ D -∗
                        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                            ⌜Thread.SameRuntime st.th thV ∧
                              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                                live_place_pts T pc.env p' (.own 1) v ty' ∗ D ∗
                                (live_place_pts T pc.env p' (.own 1) v ty' -∗ D -∗
                                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                    LAstWP ctx ci TermPost F rest post st')))) ∧
                          (∀ lid lty,
                            ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                              (!tyHasSafePtr lty) = true⌝ -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st'))))
                   else
                    iprop(live_place_pts T pc.env p (.own 1) v ty_dst -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st := by
  let Q : PolyPlaceExpr → IProp GF := fun mDestQ =>
    iprop(∃ (p : MrPlace) (ty_dst : Ty) (v : MrValue) (D : IProp GF),
      ⌜ty_dst.Wf T pc.env.prog ∧
        (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v ty_dst).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
      D ∗
      live_place_pts T pc.env p (.own 1) v ty_dst ∗
      (live_place_pts T pc.env p (.own 1) v ty_dst -∗ D -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDestQ mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                live_place_pts T pc.env p' (.own 1) v ty' ∗ D ∗
                (live_place_pts T pc.env p' (.own 1) v ty' -∗ D -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                    LAstWP ctx ci TermPost F rest post st')))) ∧
          (∀ lid lty,
            ⌜mDestQ = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st'))))
  refine last_assign_simple hsimple P Q ?_
  iintro HP %mDest %mRval %mmDest %mmRval %hp
  ihave Hpl := hstep $$ HP %mDest %mRval %mmDest %mmRval []
  · ipureintro; exact hp
  iapply (lstmt_assign_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) (F₃ := F) st.th mmDest mmRval _ _ BI.entails_refl)
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
  iintro %p %ty_dst Hvl
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hvl
  iintro %v %ty_src ⟨%v_old, %⟨heq, hwide, hwf⟩, Hlive_old, Hval, Hafter⟩
  iexists v_old
  isplitr; · ipureintro; exact ⟨heq, hwide, hwf⟩
  isplitl [Hlive_old]; · iexact Hlive_old
  isplitl [Hval]; · iexact Hval
  iintro Hpts
  isplitr; · ipureintro; rfl
  cases hre : Bool.and (rvalueNeedsRetag rval) (!tyDefinitelyNoRetag ctx.krate dest.ty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iapply Hafter $$ Hpts
  · simp only [↓reduceIte]
    icases Hafter with ⟨%D, %hD, HD, Hafter0⟩
    isplitl [HD Hpts Hafter0]
    · iexists p, ty_dst, v, D
      isplitr; · ipureintro; exact ⟨hwf, hD⟩
      isplitl [HD]; · iexact HD
      isplitl [Hpts]; · iexact Hpts
      iexact Hafter0
    · isplit
      · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨%p0, %ty0, %v0, %D0, %⟨hwf0, hD0⟩, HD0, Hpts0, Hafter0⟩
        rcases hsameV with ⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩
        have hstkV : thV.stack = cV ++ [frV] := by rw [hthV_eq]
        iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (F₁ := F) (F₂ := F) thV mmDestV false _ _ BI.entails_refl)
        ihave Hafter_all := Hafter0 $$ Hpts0 HD0
        ihave Hafter_l := BI.and_elim_l $$ Hafter_all
        ihave HlocV := Hafter_l $$ %thV %mmDestV []
        · ipureintro; exact ⟨⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩, hpiV⟩
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] HlocV
        iintro %p' %ty' ⟨%⟨hp', hty'⟩, Hpts0', HD0', Hcont0⟩
        subst hp' hty'
        iexists v0, D0
        isplitr; · ipureintro; exact ⟨hwf0, ctx.hwide, ⟨cV, frV, hstkV⟩, hD0⟩
        isplitl [Hpts0']; · iexact Hpts0'
        isplitl [HD0']; · iexact HD0'
        iintro ⟨Hpts0'', HD0''⟩
        isplitr; · ipureintro; rfl
        iapply Hcont0 $$ Hpts0'' HD0''
      · iintro %lid %lty %hl ⟨%p0, %ty0, %v0, %D0, _, HD0, Hpts0, Hafter0⟩
        ihave Hafter_all := Hafter0 $$ Hpts0 HD0
        ihave Hafter_r := BI.and_elim_r $$ Hafter_all
        iapply Hafter_r $$ %lid %lty []
        ipureintro; exact hl

/-- Assignment rule for `BoxDerefTransmute` (`Box::deref` / `*box_place` lowered as `.Transmute`),
    exposing the full `srcPlace`/`boxPlace`/`elem` lowering constraints on `innerVal`. -/
theorem last_assign_boxDerefTransmute {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {op : MiniRust.LLBC.Operand}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (srcPlace boxPlace : MiniRust.LLBC.Place) (elem : MiniRust.LLBC.ProjectionElem)
        (mDest : PolyPlaceExpr) (tgt : PolyTyId) (innerVal : PolyValueExpr)
        (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜(op = .Copy srcPlace ∨ op = .Move srcPlace) ∧
          srcPlace.kind = .Projection boxPlace elem ∧
          ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty = true ∧
              PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
            OperandLowers ctx.krate ctx.ptrSize pc.bundle op innerVal) ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty tgt ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
            (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Assign mmDest mmRval) (fun th1 => iprop(
            ⌜th1 = st.th⌝ ∗
            (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st')))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_assign_inv (by simpa using pos.hlower) with
    ⟨_, _, _, _, hat, _, hrv, _⟩ |
    ⟨op', srcPlace, boxPlace, elem, mDest, tgt, innerVal, heq_rv, hop, hsrc, hat, hpl, hty, hinner, hrest⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq_rv, _⟩
  · cases hrv
  · cases heq_rv
    obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
      astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
    cases hinst with
    | assign _ _ mmDest mmRval hpli hvli =>
      conv => rhs; rw [pos.hth_eq]
      iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
        (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.Assign mmDest mmRval) hbb_fr hne hstmt_at)
      inext
      ihave Hstep := hstep $$ HP %srcPlace %boxPlace %elem %mDest %tgt %innerVal %mmDest %mmRval []
      · ipureintro; exact ⟨hop, hsrc, hinner, hpl, hty, hpli, hvli⟩
      rw [← pos.hth_eq]
      iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
        $$ [HRf Htail] Hstep
      iintro %th1 ⟨%hth1, Hcont⟩
      subst th1
      let fr' : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
      let pos' : AstPos T ctx ci
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
          (rest ++ tail) :=
        astPos_step_stmt_same_locals pos hdrop0 hlt0
          (.assign mDest (.UnOp (.Cast (.Transmute tgt)) innerVal) mmDest mmRval hpli hvli)
          hmsuff hrest_inst pos.hret_none hrest
      let st' : AstState T ctx ci rest :=
        ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
         ⟨tail, ⟨pos'⟩⟩⟩
      have hsame : Thread.SameRuntime st.th st'.th := by
        rw [pos.hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr', ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ihave Hwp := Hcont $$ %st' []
      · ipureintro; exact hsame
      conv => rhs; rw [pos.hth_eq]
      iexists (ci.callers ++ [ci.caller_fr]), pos.fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only [fr'] at pos' st'
      iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf Hexits Htail
  · cases heq_rv

/-- Computable check whether `pf` contains any direct `.Assign mDest mRval` lowering
    `(dest, rval)`, used by `last_assign_boxAdt` (`by decide`) to rule out `assignSimple`. -/
def polyFunHasDirectAssign (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (pf : PolyFunction)
    (dest : MiniRust.LLBC.Place) (rval : MiniRust.LLBC.Rvalue) : Bool :=
  pf.blocks.any fun (_, blk) =>
    blk.statements.any fun s =>
      match s with
      | .Assign md mr =>
        checkPlaceLowers krate ptrSize bundle dest md &&
        checkRvalueLowers krate ptrSize bundle rval dest.ty mr
      | _ => false

private theorem lookupBlock?_mem {blocks : PolyBlockMap} {bb : Nat} {blk : PolyBasicBlock}
    (h : lookupBlock? blocks bb = some blk) : (bb, blk) ∈ blocks := by
  induction blocks with
  | nil => simp [lookupBlock?] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold lookupBlock? at h
    rw [Option.map_eq_some_iff] at h
    rcases h with ⟨⟨k', v'⟩, hfind, hkv⟩
    simp only [List.find?_cons] at hfind
    by_cases hkb : (k == bb)
    · simp only [hkb] at hfind; cases hfind
      cases hkv
      have hk : k = bb := by simpa using hkb
      subst hk; exact List.mem_cons_self ..
    · simp only [hkb] at hfind
      cases hkv
      exact List.mem_cons_of_mem _ (ih (by simp [lookupBlock?, hfind]))

private theorem polyFunHasDirectAssign_of_astAssign {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {curBb stmtIdx : Nat} {expectedKind : BbKind}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {mDest : PolyPlaceExpr} {mRval : PolyValueExpr}
    (hat : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.Assign mDest mRval))
    (hpl : PlaceLowers krate ptrSize bundle dest mDest)
    (hrv : RvalueLowers krate ptrSize bundle rval dest.ty mRval) :
    polyFunHasDirectAssign krate ptrSize bundle pf dest rval = true := by
  unfold polyBlockStmtAtKind? at hat
  cases hblk : lookupBlock? pf.blocks curBb with
  | none => simp [hblk] at hat
  | some blk =>
    simp only [hblk, Option.bind_some] at hat
    split at hat
    · rename_i hk
      have hmem_blk := lookupBlock?_mem hblk
      have hmem_st := List.mem_of_getElem? hat
      refine List.any_eq_true.mpr ⟨(curBb, blk), hmem_blk, ?_⟩
      refine List.any_eq_true.mpr ⟨.Assign mDest mRval, hmem_st, ?_⟩
      exact Bool.and_eq_true _ _ |>.mpr ⟨hpl, hrv⟩
    · cases hat

private theorem stmtListInst_storageLive_head
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {monoEnv : MonoEnv} {locals : SpecMap LocalName Ty}
    {loc : Nat} {rest : List PolyStatement} {mStmts : List Statement}
    (hinst : StmtListInst T bundle prog tbl monoEnv locals (.StorageLive loc :: rest) mStmts) :
    ∃ mRest, mStmts = .StorageLive ⟨mkName loc⟩ :: mRest := by
  cases hinst with
  | cons _ _ _ _ hs _ =>
    cases hs with
    | storageLive => exact ⟨_, rfl⟩

private theorem astBoxAdtOpsLower_cons_head {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {locals : List (Nat × PolyTyId)} {userLocals : List Nat}
    {ptrOp : MiniRust.LLBC.Operand} {extraOps : List MiniRust.LLBC.Operand}
    {ptrTmp : Nat} {extraTmps : List Nat} {initStmts : List PolyStatement}
    (hops : AstBoxAdtOpsLower krate ptrSize bundle locals userLocals
      (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts) :
    ∃ restInit, initStmts = .StorageLive ptrTmp :: restInit := by
  cases hops with
  | cons _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨_, rfl⟩

private theorem astPos_assignBoxAdt_step {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {ref : MiniRust.LLBC.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Operand} {extraOps : List MiniRust.LLBC.Operand}
    {rest tail : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest)}
    (pos : AstPos T ctx ci st.th (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest ++ tail))
    (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (Rf P : IProp GF)
    {ptrTmp : Nat} {extraTmps : List Nat} {mDest : PolyPlaceExpr} {destTyId : PolyTyId}
    {withRetag : Bool} {initStmts boxSlice fullSs : List PolyStatement} {term : PolyTerminator}
    (hbox : isLoweredBoxTy ctx.krate dest.ty = true)
    (hwt : withRetag = !tyDefinitelyNoRetag ctx.krate dest.ty)
    (hnodup : (ptrTmp :: extraTmps).Nodup)
    (hops : AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
      (ctx.sb.locals.map (·.index)) (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty destTyId)
    (hslice : boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
      ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++
      (if withRetag then [.Validate mDest false] else []))
    (hblk : lookupBlock? ctx.pf.blocks pos.curBb = some { statements := fullSs, terminator := term, kind := pos.expectedKind })
    (hle : pos.stmtIdx + boxSlice.length ≤ fullSs.length)
    (htake : (fullSs.drop pos.stmtIdx).take boxSlice.length = boxSlice)
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) pos.allowEmpty pos.inCleanup pos.canReturn
      pos.expectedKind pos.disabledBrks pos.curBb (pos.stmtIdx + boxSlice.length) pos.exits (rest ++ tail))
    (hstep : P ⊢@{IProp GF}
      ∀ (ptrTmp' : Nat) (extraTmps' : List Nat) (mDest' : PolyPlaceExpr) (destTyId' : PolyTyId)
        (withRetag' : Bool) (initStmts' boxSlice' : List PolyStatement) (mRestBox : List Statement),
        ⌜isLoweredBoxTy ctx.krate dest.ty = true ∧
          withRetag' = (!tyDefinitelyNoRetag ctx.krate dest.ty) ∧
          (ptrTmp' :: extraTmps').Nodup ∧
          AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
            (ctx.sb.locals.map (·.index)) (ptrOp :: extraOps) (ptrTmp' :: extraTmps') initStmts' ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest' ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty destTyId' ∧
          boxSlice' = initStmts' ++ [.Assign mDest' (.UnOp (.Cast (.Transmute destTyId')) (.Load (.Local ptrTmp')))] ++
            ((ptrTmp' :: extraTmps').map PolyStatement.StorageDead) ++
            (if withRetag' then [.Validate mDest' false] else []) ∧
          StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
            boxSlice' (.StorageLive ⟨mkName ptrTmp'⟩ :: mRestBox)⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.StorageLive ⟨mkName ptrTmp'⟩) (fun th1 => iprop(
            ∃ callers1 fr1 callers0 fr0,
              ⌜st.th.stack = callers0 ++ [fr0] ∧
                th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
                fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
              MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid F
                { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
                mRestBox (fun th_end => iprop(
                  ∃ fr_end st',
                    ⌜Thread.SameRuntime st.th th_end ∧
                      th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                                 state := .Enabled, unwind_payloads := ci.up } ∧
                      st'.th = th_end ∧
                      fr_end.func = ctx.mfn ∧
                      fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
                      fr_end.extra = () ∧
                      LLBC.IrisExt.specMapSorted fr_end.locals ∧
                      (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
                    LAstWP ctx ci TermPost F rest post st'))))) :
    iprop(▷ P ∗ Rf ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits ∗
      (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧
          pos'.inCleanup = pos.inCleanup ∧
          pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧
          pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')) ⊢@{IProp GF}
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits st.th := by
  iintro ⟨HP, HRf, #Hexits, Htail⟩
  have hpbb_eq : pos.pbb = { statements := fullSs, terminator := term, kind := pos.expectedKind } :=
    Option.some.inj (pos.hpbb.symm.trans hblk)
  have hle' : pos.stmtIdx + boxSlice.length ≤ pos.pbb.statements.length := by
    rw [hpbb_eq]; exact hle
  have htake' : (pos.pbb.statements.drop pos.stmtIdx).take boxSlice.length = boxSlice := by
    rw [hpbb_eq]; exact htake
  obtain ⟨htake_eq, hdrop_eq⟩ := list_take_add_drop_slice htake'
  obtain ⟨mBoxSlice, mRest, hsplit_suff, hmbox_inst, hmrest_inst⟩ :=
    StmtListInst.split_append (hdrop_eq ▸ pos.hsuff_inst)
  obtain ⟨restInit, hinit_head⟩ := astBoxAdtOpsLower_cons_head hops
  have hbox_head : ∃ polyRest, boxSlice = .StorageLive ptrTmp :: polyRest := by
    refine ⟨restInit ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
      ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++
      (if withRetag then [.Validate mDest false] else []), ?_⟩
    rw [hslice, hinit_head]; simp [List.append_assoc]
  obtain ⟨polyRest, hpoly_head⟩ := hbox_head
  have hmbox_head_inst : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      (.StorageLive ptrTmp :: polyRest) mBoxSlice := hpoly_head ▸ hmbox_inst
  obtain ⟨mRestBox, hmBox_eq⟩ := stmtListInst_storageLive_head hmbox_head_inst
  have hmBox_inst' : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      boxSlice (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox) := hmBox_eq ▸ hmbox_inst
  have hmbb_split : pos.mbb.statements = pos.mPref ++ ((.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox) ++ (mRest ++ pos.mTail)) := by
    rw [pos.hprefix_eq, pos.hsplit, hsplit_suff, hmBox_eq]; simp [List.append_assoc]
  have hbb_fr : pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb := by
    rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  conv => rhs; rw [pos.hth_eq]
  let ContUser : Thread (BasicMem T) → IProp GF := fun th_end => iprop(
    ∃ fr_end st',
      ⌜Thread.SameRuntime st.th th_end ∧
        th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                   state := .Enabled, unwind_payloads := ci.up } ∧
        st'.th = th_end ∧
        fr_end.func = ctx.mfn ∧
        fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr_end.extra = () ∧
        LLBC.IrisExt.specMapSorted fr_end.locals ∧
        (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
      LAstWP ctx ci TermPost F rest post st')
  let Cont : Thread (BasicMem T) → IProp GF := fun th_end => iprop(
    Rf ∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits ∗
    (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧
        pos'.inCleanup = pos.inCleanup ∧
        pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧
        pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
    ContUser th_end)
  iapply (lcfg_monoStmtsPrefix_step ctx.κ ci.γt ci.γf TermPost ci.tid outerExits pos.mbb Cont
    (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox) pos.mPref (mRest ++ pos.mTail) (ci.callers ++ [ci.caller_fr]) pos.fr ci.up
    hmbb_split hbb_fr pos.hfr_stmt ?_)
  · intro callers' fr' up' hfn' hnb' hns'
    iintro ⟨HRf_c, #Hexits_c, Htail_c, %fr_end, ⟨%st', %⟨_, hth_eq, hst'_th, hfn_end, hpop_end, hex_end, hsort_end, hlocs_end⟩, Hwp⟩⟩
    have hstk_rev := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) hth_eq
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hstk_rev
    have hfr_eq : fr' = fr_end := hstk_rev.1
    have hup_eq : up' = ci.up := (Thread.mk.inj hth_eq).2.2
    have hc_eq : callers' = ci.callers ++ [ci.caller_fr] := by
      have := congrArg List.reverse hstk_rev.2; simpa using this
    subst hfr_eq hup_eq hc_eq
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      { allowEmpty := pos.allowEmpty
        inCleanup := pos.inCleanup
        canReturn := pos.canReturn
        expectedKind := pos.expectedKind
        disabledBrks := pos.disabledBrks
        curBb := pos.curBb
        stmtIdx := pos.stmtIdx + boxSlice.length
        exits := pos.exits
        pbb := pos.pbb
        mbb := pos.mbb
        stmtPrefix := pos.stmtPrefix
        mTail := pos.mTail
        mPref := pos.mPref ++ (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox)
        mSuff := mRest
        fr := fr'
        hpbb := pos.hpbb
        hmbb := pos.hmbb
        hbi := pos.hbi
        hbi_split := pos.hbi_split
        hprefix_eq := pos.hprefix_eq
        hlist_inst := pos.hlist_inst
        hsplit := by rw [pos.hsplit, hsplit_suff, hmBox_eq]; simp [List.append_assoc]
        hstmt_le := hle'
        hpref_inst := by rw [htake_eq]; exact StmtListInst.append pos.hpref_inst hmBox_inst'
        hsuff_inst := hmrest_inst
        hth_eq := rfl
        hfr_func := hfn_end
        hfr_pop := hpop_end
        hfr_bb := by rw [hnb', pos.hfr_bb]
        hfr_stmt := by rw [hns']; simp [List.length_append]
        hfr_extra := hex_end
        hfr_sorted := hsort_end
        hlocals_pf := hlocs_end
        hreg := pos.hreg
        hret_none := pos.hret_none
        hnormal_blk := pos.hnormal_blk
        hlower := hrest }
    rw [← hth_eq]
    iapply (last_wp_elim Rf tail pos' outerExits (hst'_th.trans hth_eq) ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf_c Hexits_c Htail_c
  · unfold MonoStmtsWP
    inext
    rw [← pos.hth_eq]
    ihave Hstep := hstep $$ HP %ptrTmp %extraTmps %mDest %destTyId %withRetag %initStmts %boxSlice %mRestBox []
    · ipureintro; exact ⟨hbox, hwt, hnodup, hops, hpl, hty, hslice, hmBox_inst'⟩
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [HRf Htail] Hstep
    iintro %th1 ⟨%callers1, %fr1, %callers0, %fr0, %hp1, Hmrest⟩
    iexists callers1, fr1, callers0, fr0
    isplitr; · ipureintro; exact hp1
    iapply (monoStmtsWP_wand mRestBox _ ContUser Cont) $$ [HRf Htail] Hmrest
    iintro %th_e Hcu
    isplitl [HRf]; · iexact HRf
    isplitr; · iexact Hexits
    isplitl [Htail]; · iexact Htail
    iexact Hcu

/-- Two-branch `Box` ADT aggregate construction rule (`assignBoxAdt` or `assignSimple`),
    using `▷ P ⊢ LAstWP ...`. -/
theorem last_assign_boxAdt_either {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {ref : MiniRust.LLBC.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Operand} {extraOps : List MiniRust.LLBC.Operand}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest)}
    (P : IProp GF) (Q : PolyPlaceExpr → IProp GF)
    (hstep :
      (P ⊢@{IProp GF}
        ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
          ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
            RvalueLowers ctx.krate ctx.ptrSize pc.bundle
              (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) dest.ty mRval ∧
            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
            ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
            (.Assign mmDest mmRval) (fun th1 => iprop(
              ⌜th1 = st.th⌝ ∗
              (if Bool.and (rvalueNeedsRetag (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
                    (!tyDefinitelyNoRetag ctx.krate dest.ty) then
                (Q mDest ∗
                  ((∀ (mmDestV : PlaceExpr) (thV : Thread (BasicMem T)),
                      ⌜PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV ∧
                        Thread.SameRuntime st.th thV⌝ -∗
                      Q mDest -∗
                      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                        (.Validate mmDestV false) (fun th2 => iprop(
                          ⌜th2 = thV⌝ ∗
                          (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st')))) ∧
                    (∀ lid lty,
                      ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                        (!tyHasSafePtr lty) = true⌝ -∗
                      Q mDest -∗
                      (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st'))))
               else
                (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st'))))) ∧
      (P ⊢@{IProp GF}
        ∀ (ptrTmp : Nat) (extraTmps : List Nat) (mDest : PolyPlaceExpr) (destTyId : PolyTyId)
          (withRetag : Bool) (initStmts boxSlice : List PolyStatement) (mRestBox : List Statement),
          ⌜isLoweredBoxTy ctx.krate dest.ty = true ∧
            withRetag = (!tyDefinitelyNoRetag ctx.krate dest.ty) ∧
            (ptrTmp :: extraTmps).Nodup ∧
            AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
              (ctx.sb.locals.map (·.index)) (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts ∧
            PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
            TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty destTyId ∧
            boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
              ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++
              (if withRetag then [.Validate mDest false] else []) ∧
            StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
              boxSlice (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox)⌝ -∗
          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
            (.StorageLive ⟨mkName ptrTmp⟩) (fun th1 => iprop(
              ∃ callers1 fr1 callers0 fr0,
                ⌜st.th.stack = callers0 ++ [fr0] ∧
                  th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
                  fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
                MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid F
                  { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
                  mRestBox (fun th_end => iprop(
                    ∃ fr_end st',
                      ⌜Thread.SameRuntime st.th th_end ∧
                        th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                                   state := .Enabled, unwind_payloads := ci.up } ∧
                        st'.th = th_end ∧
                        fr_end.func = ctx.mfn ∧
                        fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
                        fr_end.extra = () ∧
                        LLBC.IrisExt.specMapSorted fr_end.locals ∧
                        (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
                      LAstWP ctx ci TermPost F rest post st')))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_assign_inv (by simpa using pos.hlower) with
    ⟨mDest, mRval, withRetag, hwt, hat, hpl, hrv, hval, hrest⟩ |
    ⟨_, _, _, _, _, _, _, heq_rv, _⟩ |
    ⟨ref', ptrOp', extraOps', ptrTmp, extraTmps, mDest, destTyId, withRetag, initStmts, boxSlice,
      fullSs, term, heq_rv, hbox, hwt, hnodup, hops, hpl, hty, hslice, hblk, hle, htake, hrest⟩
  · iapply (astPos_assignSimple_step pos hwt hat hpl hrv hval hrest Q)
    isplitl [HRf]; · iexact HRf
    isplitr; · iexact Hexits
    isplitl [Htail]; · iexact Htail
    inext
    iapply hstep.1 $$ HP
  · cases heq_rv
  · cases heq_rv
    iapply (astPos_assignBoxAdt_step pos outerExits Rf P hbox hwt hnodup hops hpl hty hslice hblk hle htake hrest hstep.2)
    isplitl [HP]; · iexact HP
    isplitl [HRf]; · iexact HRf
    isplitr; · iexact Hexits
    iexact Htail

/-- Single-branch `Box` ADT aggregate construction rule (`assignBoxAdt`), using
    `polyFunHasDirectAssign ... = false` (discharged by `decide`) to rule out `assignSimple`. -/
theorem last_assign_boxAdt {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {ref : MiniRust.LLBC.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Operand} {extraOps : List MiniRust.LLBC.Operand}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest)}
    (hnoDirect : polyFunHasDirectAssign ctx.krate ctx.ptrSize pc.bundle ctx.pf dest
      (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) = false := by decide)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (ptrTmp : Nat) (extraTmps : List Nat) (mDest : PolyPlaceExpr) (destTyId : PolyTyId)
        (withRetag : Bool) (initStmts boxSlice : List PolyStatement) (mRestBox : List Statement),
        ⌜isLoweredBoxTy ctx.krate dest.ty = true ∧
          withRetag = (!tyDefinitelyNoRetag ctx.krate dest.ty) ∧
          (ptrTmp :: extraTmps).Nodup ∧
          AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
            (ctx.sb.locals.map (·.index)) (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty destTyId ∧
          boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
            ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++
            (if withRetag then [.Validate mDest false] else []) ∧
          StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
            boxSlice (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox)⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.StorageLive ⟨mkName ptrTmp⟩) (fun th1 => iprop(
            ∃ callers1 fr1 callers0 fr0,
              ⌜st.th.stack = callers0 ++ [fr0] ∧
                th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
                fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
              MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid F
                { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
                mRestBox (fun th_end => iprop(
                  ∃ fr_end st',
                    ⌜Thread.SameRuntime st.th th_end ∧
                      th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                                 state := .Enabled, unwind_payloads := ci.up } ∧
                      st'.th = th_end ∧
                      fr_end.func = ctx.mfn ∧
                      fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
                      fr_end.extra = () ∧
                      LLBC.IrisExt.specMapSorted fr_end.locals ∧
                      (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
                    LAstWP ctx ci TermPost F rest post st'))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest) post st := by
  unfold LAstWP
  iintro HP %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_assign_inv (by simpa using pos.hlower) with
    ⟨mDest, mRval, _, _, hat, hpl, hrv, _, _⟩ |
    ⟨_, _, _, _, _, _, _, heq_rv, _⟩ |
    ⟨ref', ptrOp', extraOps', ptrTmp, extraTmps, mDest, destTyId, withRetag, initStmts, boxSlice,
      fullSs, term, heq_rv, hbox, hwt, hnodup, hops, hpl, hty, hslice, hblk, hle, htake, hrest⟩
  · exfalso
    have hdir := polyFunHasDirectAssign_of_astAssign hat hpl hrv
    rw [hnoDirect] at hdir
    cases hdir
  · cases heq_rv
  · cases heq_rv
    iapply (astPos_assignBoxAdt_step pos outerExits Rf P hbox hwt hnodup hops hpl hty hslice hblk hle htake hrest hstep)
    isplitl [HP]; · iexact HP
    isplitl [HRf]; · iexact HRf
    isplitr; · iexact Hexits
    iexact Htail

end AstWPStmtsAndAssign

