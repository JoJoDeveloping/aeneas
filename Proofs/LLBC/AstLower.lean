import Proofs.LLBC.AstLowerExpr

/-!
# Structured LLBC AST → `PolyFunction` Lowering & Translation Validator (`AstLower`)

Pure (Iris-free) relational lowering judgment (`AstStmtsLower`, `AstFunLowered`), decidable
translation-validation checker (`checkAstFunLowers`), kernel-checked soundness proof
(`checkAstFunLowers_sound`), bridge into `StructLowering.PolyStructuredAux`
(`AstStmtsLower_to_PolyStructuredAux`, `AstFunLowered_to_PolyStructured`), total fuel-bounded
certificate synthesizer (`buildAstFunCert?`), and kernel-verified unit tests.
-/

namespace LLBC

open Specr
open MiniRust (CallingConvention BbKind IntType)
open MiniRust.Poly

/-! ## Section 1: Certificates, `AstStmtsLower`, & `AstFunLowered` -/

section AstLowerRelations

mutual
  /-- Syntax-directed certificate for a single `MiniRust.LLBC.Statement`. -/
  inductive AstStepCert where
    | nop
    | storageLive (skipped : Bool)
    | storageDead (skipped : Bool)
    | placeMention
    | setDiscriminant
    | assignSimple (withRetag : Bool)
    | assignBoxDerefTransmute
    | assignBoxAdt (tmps : List Nat) (withRetag : Bool)
    | returnStmt
    | breakStmt (depth target : Nat)
    | continueStmt (depth target : Nat)
    | unreachableStmt
    | unwindResumeStmt
    | unwindTerminateStmt
    | panicStmt
    | assertStmt (okTgt abortBb nextOut : Nat) (hasOkWrap : Bool)
    | loopStmt (headerBb : Nat) (afterBb? : Option Nat) (bodyCert : AstBlockCert)
    | switchStmt (cases : List (Nat × Option Nat × AstBlockCert))
        (fallback : Nat × Option Nat × AstBlockCert) (joinBb? : Option Nat)
    | callStmt (nextW nextOut : Nat) (uwW? uwOut? : Option Nat)
        (isPackedDest : Bool) (uwCert? : Option AstBlockCert)
    | dropConditional (nextOut : Nat)
    | dropPrecise (nextOut : Nat) (uwOut? : Option Nat) (uwCert? : Option AstBlockCert)
    deriving Repr

  /-- Syntax-directed certificate for a `List MiniRust.LLBC.Statement`. -/
  inductive AstBlockCert where
    | nilEmpty
    | nilGoto (next : Nat)
    | nilReturn
    | nilRetGoto (retBb : Nat)
    | nilResumeUnwind
    | nilAbort
    | step (s : AstStepCert) (rest : AstBlockCert)
    | deadTerm (s : AstStepCert)
    deriving Repr
end

instance : Inhabited AstStepCert := ⟨.nop⟩
instance : Inhabited AstBlockCert := ⟨.nilReturn⟩

/-- Top-level certificate witnessing lowering of `fd : MiniRust.LLBC.FunDecl` to `pf : PolyFunction`. -/
structure AstFunCert where
  bodyCert : AstBlockCert
  fuel : Nat := 1024
  deriving Repr, Inhabited

/-- Specification of a switch target `tgtBb`: either `tgtBb = branchEntry` directly, or `tgtBb` is
    a synth-temp `StorageDead`-only wrapper block of kind `expectedKind` jumping `.Goto branchEntry`. -/
inductive AstSwitchTarget (blocks : PolyBlockMap) (userLocals : List Nat) (expectedKind : BbKind) :
    Nat → Nat → Option Nat → Prop where
  | direct (branchEntry : Nat) :
      AstSwitchTarget blocks userLocals expectedKind branchEntry branchEntry none
  | wrapped (branchEntry wrapBb : Nat) (deadStmts : List PolyStatement) :
      allTempStorageDeads userLocals deadStmts = true →
      lookupBlock? blocks wrapBb =
        some { statements := deadStmts, terminator := .Goto branchEntry, kind := expectedKind } →
      AstSwitchTarget blocks userLocals expectedKind wrapBb branchEntry (some wrapBb)

def checkAstSwitchTarget (blocks : PolyBlockMap) (userLocals : List Nat) (expectedKind : BbKind)
    (tgtBb branchEntry : Nat) : Option Nat → Bool
  | none => tgtBb == branchEntry
  | some wrapBb =>
    tgtBb == wrapBb &&
    match lookupBlock? blocks wrapBb with
    | some { statements := ds, terminator := .Goto br, kind } =>
      (kind == expectedKind) && allTempStorageDeads userLocals ds && br == branchEntry
    | _ => false

theorem checkAstSwitchTarget_sound {blocks : PolyBlockMap} {userLocals : List Nat}
    {expectedKind : BbKind} {tgtBb branchEntry : Nat} {wrap? : Option Nat}
    (h : checkAstSwitchTarget blocks userLocals expectedKind tgtBb branchEntry wrap? = true) :
    AstSwitchTarget blocks userLocals expectedKind tgtBb branchEntry wrap? := by
  cases wrap? with
  | none =>
    simp only [checkAstSwitchTarget, beq_iff_eq] at h
    subst h
    exact .direct tgtBb
  | some wrapBb =>
    simp only [checkAstSwitchTarget, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hblk_match⟩
    cases hblk : lookupBlock? blocks tgtBb with
    | none => rw [hblk] at hblk_match; simp at hblk_match
    | some blk =>
      rw [hblk] at hblk_match
      rcases blk with ⟨ds, term, kind⟩
      cases term <;> simp only [Bool.and_eq_true, beq_iff_eq] at hblk_match
      case Goto br =>
        rcases hblk_match with ⟨⟨hk, hds⟩, rfl⟩
        have hkeq : kind = expectedKind := by cases kind <;> cases expectedKind <;> first | rfl | cases hk
        subst hkeq
        exact .wrapped _ tgtBb ds hds hblk
      all_goals cases hblk_match

/-- Exact statement-prefix judgment for `Box` ADT aggregate operand temporaries (`Lower.lean:3983-3998`). -/
inductive AstBoxAdtOpsLower (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (locals : List (Nat × PolyTyId)) (userLocals : List Nat) :
    List MiniRust.LLBC.Operand → List Nat → List PolyStatement → Prop where
  | nil : AstBoxAdtOpsLower krate ptrSize bundle locals userLocals [] [] []
  | cons (op : MiniRust.LLBC.Operand) (ops : List MiniRust.LLBC.Operand)
      (tmp : Nat) (tmps : List Nat) (ptyId : PolyTyId) (mOp : PolyValueExpr)
      (restSs : List PolyStatement) :
      tmp ∉ userLocals →
      lookupLocal? locals tmp = some ptyId →
      TyLowers krate ptrSize bundle (operandTy op) ptyId →
      OperandLowers krate ptrSize bundle op mOp →
      AstBoxAdtOpsLower krate ptrSize bundle locals userLocals ops tmps restSs →
      AstBoxAdtOpsLower krate ptrSize bundle locals userLocals (op :: ops) (tmp :: tmps)
        (.StorageLive tmp :: .Assign (.Local tmp) mOp :: restSs)

/-- Exact calling-convention validation for `Statement.Call` with `.Regular fp` (`Lower.lean:4380-4412`). -/
def checkCallRegularAbi (krate : MiniRust.LLBC.Crate) (fp : MiniRust.LLBC.FnPtr)
    (cc : CallingConvention) : Bool :=
  match fp.kind with
  | .Fun fid =>
    match getFunDecl? krate fid with
    | some f =>
      !f.signature.isVariadic &&
      lowerAbiToCallingConv? f.signature.abi (isFnTraitFunDeclPure krate f) == some cc
    | none => cc == .Rust
  | .Trait tr mid =>
    match (getTraitDecl? krate tr.traitDeclId).bind (fun td => (td.methodSigs[mid]?).join) with
    | some msig =>
      !msig.isVariadic &&
      lowerAbiToCallingConv? msig.abi (isFnTraitDeclPure krate tr.traitDeclId) == some cc
    | none => cc == .Rust
  | .Builtin _ => false

/-- Exact calling-convention validation for `Statement.Call` with `.Move`/`.Const` (`Lower.lean:4413-4447`). -/
def checkCallIndirectAbi (argCount : Nat)
    (fnFunc : MiniRust.LLBC.FnOperand) (cc : CallingConvention) : Bool :=
  match fnFunc with
  | .Move place =>
    let allowRc := match place.kind with
      | .Local lid => lid > argCount
      | _ => false
    match place.ty with
    | .FnPtr abi _ isVar =>
      !isVar && lowerAbiToCallingConv? abi allowRc == some cc
    | _ => cc == .Rust
  | .Const c =>
    match c.ty with
    | .FnPtr abi _ isVar =>
      !isVar && lowerAbiToCallingConv? abi false == some cc
    | _ => cc == .Rust
  | .Regular _ => false

-- Inductive lowering relation for `List MiniRust.LLBC.Statement` starting at `(curBb, stmtIdx)`
-- in `pf.blocks`, under `(allowEmpty, inCleanup, canReturn, expectedKind, disabledBrks, exits)`.
-- Every constructor constrains the exact `PolyStatement` slice and `PolyTerminator` / wrapper
-- blocks so `AstWP.lean` can prove a sound WP rule for every constructor.
mutual
  inductive AstStmtsLower (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat) :
      Bool → Bool → Bool → BbKind → List Nat → Nat → Nat → PolyStructuredExits →
      List MiniRust.LLBC.Statement → Prop where
    | nilEmpty (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb : Nat) (exits : PolyStructuredExits) :
        exits.normal = some curBb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks curBb 0 exits []
    | nilGoto (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb stmtIdx next : Nat) (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto next, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] → exits.normal = some next →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits []
    | nilReturn (allowEmpty : Bool) (disabledBrks : List Nat) (curBb stmtIdx : Nat) (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        exits.normal = none →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Return, kind := .Regular } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty false true .Regular disabledBrks curBb stmtIdx exits []
    | nilRetGoto (allowEmpty : Bool) (disabledBrks : List Nat) (curBb stmtIdx retBb : Nat) (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        exits.normal = none →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto retBb, kind := .Regular } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] → exits.ret = some retBb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty false true .Regular disabledBrks curBb stmtIdx exits []
    | nilResumeUnwind (allowEmpty canReturn : Bool) (disabledBrks : List Nat) (curBb stmtIdx : Nat) (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        exits.normal = none →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .ResumeUnwind, kind := .Cleanup } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty true canReturn .Cleanup disabledBrks curBb stmtIdx exits []
    | nilAbort (allowEmpty canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (fullSs : List PolyStatement) (retPlace : PolyPlaceExpr) (exits : PolyStructuredExits) :
        exits.normal = none → expectedKind ≠ .Cleanup →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Intrinsic .Abort [] retPlace none, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty true canReturn expectedKind disabledBrks curBb stmtIdx exits []
    | nop (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Nop :: rest)
    | storageLiveSkip (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = true →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.StorageLive loc :: rest)
    | storageLiveEmit (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = false →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.StorageLive loc) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.StorageLive loc :: rest)
    | storageDeadSkip (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = true →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.StorageDead loc :: rest)
    | storageDeadEmit (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = false →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.StorageDead loc) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.StorageDead loc :: rest)
    | placeMention (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (exits : PolyStructuredExits) (place : MiniRust.LLBC.Place) (mPlace : PolyPlaceExpr) (rest : List MiniRust.LLBC.Statement) :
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.PlaceMention mPlace) →
        PlaceLowers krate ptrSize bundle place mPlace →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.PlaceMention place :: rest)
    | setDiscriminant (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (exits : PolyStructuredExits) (dest : MiniRust.LLBC.Place) (ref : MiniRust.LLBC.TypeDeclRef)
        (vid : MiniRust.LLBC.VariantId) (mDest : PolyPlaceExpr) (rest : List MiniRust.LLBC.Statement) :
        dest.ty = .Adt ref →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.SetDiscriminant mDest ref.id vid) →
        PlaceLowers krate ptrSize bundle dest mDest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.SetDiscriminant dest vid :: rest)
    | assignSimple (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (exits : PolyStructuredExits) (dest : MiniRust.LLBC.Place) (rval : MiniRust.LLBC.Rvalue)
        (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (withRetag : Bool) (rest : List MiniRust.LLBC.Statement) :
        withRetag = (rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty) →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.Assign mDest mRval) →
        PlaceLowers krate ptrSize bundle dest mDest →
        RvalueLowers krate ptrSize bundle rval dest.ty mRval →
        (withRetag = true → polyBlockStmtAtKind? pf.blocks curBb (stmtIdx + 1) expectedKind = some (.Validate mDest false)) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + (if withRetag then 2 else 1)) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Assign dest rval :: rest)
    | assignBoxDerefTransmute (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (exits : PolyStructuredExits) (dest : MiniRust.LLBC.Place) (op : MiniRust.LLBC.Operand)
        (srcPlace boxPlace : MiniRust.LLBC.Place) (elem : MiniRust.LLBC.ProjectionElem)
        (mDest : PolyPlaceExpr) (tgt : PolyTyId) (innerVal : PolyValueExpr) (rest : List MiniRust.LLBC.Statement) :
        (op = .Copy srcPlace ∨ op = .Move srcPlace) → srcPlace.kind = .Projection boxPlace elem →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.Assign mDest (.UnOp (.Cast (.Transmute tgt)) innerVal)) →
        PlaceLowers krate ptrSize bundle dest mDest → TyLowers krate ptrSize bundle dest.ty tgt →
        ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy krate boxPlace.ty = true ∧ PlaceLowers krate ptrSize bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
         OperandLowers krate ptrSize bundle op innerVal) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
          (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest)
    | assignBoxAdt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (exits : PolyStructuredExits) (dest : MiniRust.LLBC.Place) (ref : MiniRust.LLBC.TypeDeclRef)
        (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand) (ptrTmp : Nat) (extraTmps : List Nat)
        (mDest : PolyPlaceExpr) (destTyId : PolyTyId) (withRetag : Bool) (initStmts boxSlice fullSs : List PolyStatement)
        (term : PolyTerminator) (rest : List MiniRust.LLBC.Statement) :
        isLoweredBoxTy krate dest.ty = true → withRetag = (!tyDefinitelyNoRetag krate dest.ty) → (ptrTmp :: extraTmps).Nodup →
        AstBoxAdtOpsLower krate ptrSize bundle pf.locals userLocals (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts →
        PlaceLowers krate ptrSize bundle dest mDest → TyLowers krate ptrSize bundle dest.ty destTyId →
        boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
          ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++ (if withRetag then [.Validate mDest false] else []) →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx + boxSlice.length ≤ fullSs.length → (fullSs.drop stmtIdx).take boxSlice.length = boxSlice →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + boxSlice.length) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
          (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest)
    | returnStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (fullSs : List PolyStatement) (term : PolyTerminator) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        ((expectedKind = .Regular ∧ term = .Return) ∨ (expectedKind ≠ .Regular ∧ ∃ rp, term = .Intrinsic .Abort [] rp none) ∨
         (∃ retBb, term = .Goto retBb ∧ exits.ret = some retBb)) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Return :: rest)
    | breakStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx depth target : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        depth ∉ disabledBrks → exits.brk[depth]? = some target →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto target, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Break depth :: rest)
    | continueStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx depth target : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        exits.cont[depth]? = some target →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto target, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Continue depth :: rest)
    | unreachableStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Unreachable, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.UndefinedBehavior :: rest)
    | unwindResumeStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (fullSs : List PolyStatement) (term : PolyTerminator) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        ((expectedKind = .Cleanup ∧ term = .ResumeUnwind) ∨ (expectedKind ≠ .Cleanup ∧ ∃ rp, term = .Intrinsic .Abort [] rp none)) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.UnwindResume :: rest)
    | unwindTerminateStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (funId : MiniRust.LLBC.FunDeclId) (fullSs : List PolyStatement) (retPlace : PolyPlaceExpr)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Intrinsic .Abort [] retPlace none, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.UnwindTerminate funId :: rest)
    | panicStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (call : MiniRust.LLBC.Call) (onUnwind : MiniRust.LLBC.Block) (fullSs : List PolyStatement) (retPlace : PolyPlaceExpr)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Intrinsic .Abort [] retPlace none, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Panic call onUnwind :: rest)
    | assertStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (okTgt abortBb nextOut : Nat) (hasOkWrap : Bool) (data : MiniRust.LLBC.AssertData) (onUnwind : MiniRust.LLBC.Block)
        (fullSs failSs : List PolyStatement) (u8Id : PolyTyId) (mCond : PolyValueExpr) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Switch (.UnOp (.Cast (.Transmute u8Id)) mCond) [(if data.expected then 1 else 0, okTgt)] abortBb, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        OperandLowers krate ptrSize bundle data.cond mCond → bundle.polyTypes[u8Id]? = some (.Int u8IntTy) →
        allTempStorageDeads userLocals failSs = true →
        lookupBlock? pf.blocks abortBb = some { statements := failSs, terminator := if data.onFailureIsUb then .Unreachable else .Intrinsic .Abort [] (.Local 0) none, kind := expectedKind } →
        ((hasOkWrap = false ∧ okTgt = nextOut) ∨
         (hasOkWrap = true ∧ ∃ wSs, allTempStorageDeads userLocals wSs = true ∧ lookupBlock? pf.blocks okTgt = some { statements := wSs, terminator := .Goto nextOut, kind := expectedKind })) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Assert data onUnwind :: rest)
    | loopStmtCont (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (headerBb afterBb : Nat) (fullSs : List PolyStatement) (body : MiniRust.LLBC.Block) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto headerBb, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals false inCleanup false expectedKind (disabledBrks.map (· + 1)) headerBb 0 (exits.enterLoop afterBb headerBb) body.statements →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks afterBb 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Loop body :: rest)
    | loopStmtDiv (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (headerBb : Nat) (fullSs : List PolyStatement) (body : MiniRust.LLBC.Block) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto headerBb, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals false inCleanup false expectedKind (0 :: disabledBrks.map (· + 1)) headerBb 0 ((exits.withNormal none).enterLoop headerBb headerBb) body.statements →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Loop body :: rest)
    | switchStmtJoin (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (joinBb : Nat) (data : MiniRust.LLBC.SwitchData) (branches : List MiniRust.LLBC.Block) (fullSs : List PolyStatement)
        (mScrut : PolyValueExpr) (mCases : List (Int × Nat)) (mFb : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Switch mScrut mCases mFb, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        SwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut → (mCases.map Prod.fst).Nodup →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind disabledBrks (exits.withNormal (some joinBb)) branches data.branches mCases →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind disabledBrks (exits.withNormal (some joinBb)) branches data.fallback mFb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks joinBb 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Switch data branches :: rest)
    | switchStmtDiv (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (data : MiniRust.LLBC.SwitchData) (branches : List MiniRust.LLBC.Block) (fullSs : List PolyStatement)
        (mScrut : PolyValueExpr) (mCases : List (Int × Nat)) (mFb : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Switch mScrut mCases mFb, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        SwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut → (mCases.map Prod.fst).Nodup →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind disabledBrks (exits.withNormal none) branches data.branches mCases →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup false expectedKind disabledBrks (exits.withNormal none) branches data.fallback mFb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Switch data branches :: rest)
    | dropConditional (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (nextOut : Nat) (place : MiniRust.LLBC.Place) (fnPtr : MiniRust.LLBC.FnPtr) (onUnwind : MiniRust.LLBC.Block)
        (fullSs deads : List PolyStatement) (mPlace : PolyPlaceExpr) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        isNoopDestructFnPtr fnPtr = true → PlaceLowers krate ptrSize bundle place mPlace → allTempStorageDeads userLocals deads = true →
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Goto nextOut, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = .PlaceMention mPlace :: deads →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Drop place fnPtr .Conditional onUnwind :: rest)
    | callStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (nextW nextOut : Nat) (uwTgt? : Option Nat) (isPackedDest : Bool) (call : MiniRust.LLBC.Call) (dest : MiniRust.LLBC.Place)
        (onUnwind : MiniRust.LLBC.Block) (fullSs nextStmts deads : List PolyStatement) (term : PolyTerminator)
        (mDest callDest : PolyPlaceExpr) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] → PlaceLowers krate ptrSize bundle dest mDest →
        ((∃ callee cc cargs fp, term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧ call.func = .Regular fp ∧
            FnPtrLowers krate ptrSize bundle fp callee ∧ checkCallRegularAbi krate fp cc = true ∧ CallArgsLowers krate ptrSize bundle call.args cargs) ∨
         (∃ fnVal cc cargs, term = .CallIndirect fnVal cc cargs callDest (some nextW) uwTgt? ∧
            ((∃ p mp, call.func = .Move p ∧ PlaceLowers krate ptrSize bundle p mp ∧ fnVal = .Load mp) ∨
             (∃ c, call.func = .Const c ∧ OperandLowers krate ptrSize bundle (.Const c) fnVal)) ∧
            checkCallIndirectAbi argCount call.func cc = true ∧ CallArgsLowers krate ptrSize bundle call.args cargs)) →
        allTempStorageDeads userLocals deads = true →
        ((isPackedDest = false ∧ callDest = mDest ∧ nextStmts = .Validate mDest false :: deads) ∨
         (isPackedDest = true ∧ ∃ retTmp ptyId, retTmp ∉ userLocals ∧ lookupLocal? pf.locals retTmp = some ptyId ∧
            TyLowers krate ptrSize bundle dest.ty ptyId ∧ callDest = .Local retTmp ∧
            nextStmts = .Validate (.Local retTmp) false :: .Assign mDest (.Load (.Local retTmp)) :: .StorageDead retTmp :: deads)) →
        lookupBlock? pf.blocks nextW = some { statements := nextStmts, terminator := .Goto nextOut, kind := expectedKind } →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals expectedKind disabledBrks exits uwTgt? onUnwind →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Call call dest onUnwind :: rest)
    | dropPrecise (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (nextOut : Nat) (uwOpt : Option Nat) (place : MiniRust.LLBC.Place) (fnPtr : MiniRust.LLBC.FnPtr)
        (onUnwind : MiniRust.LLBC.Block) (fullSs : List PolyStatement) (mPlace : PolyPlaceExpr) (pt : PolyTyId)
        (callee : PolyCallee) (packAlign? : Option Nat) (packedSub? : Option (PolyPlaceExpr × Nat × Nat))
        (placeDeads : List Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb = some { statements := fullSs, terminator := .Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? placeDeads, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] → PlaceLowers krate ptrSize bundle place mPlace →
        TyLowers krate ptrSize bundle place.ty pt → FnPtrLowers krate ptrSize bundle fnPtr callee →
        packAlign? = placePackedMinAlignAny? krate place →
        (packAlign? = none ∧ packedSub? = none) ∨
        (∃ pa, packAlign? = some pa ∧ tyIsKnownUnsizedPure krate place.ty = false ∧
          ((packedSubsliceInfoAny? krate place = none ∧ packedSub? = none) ∨
           (∃ base fromIdx count mBase, packedSubsliceInfoAny? krate place = some (base, fromIdx, count) ∧
              PlaceLowers krate ptrSize bundle base mBase ∧ packedSub? = some (mBase, fromIdx, count)))) →
        (∀ loc ∈ placeDeads, loc ∉ userLocals) →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals expectedKind disabledBrks exits uwOpt onUnwind →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Drop place fnPtr .Precise onUnwind :: rest)

  inductive AstUnwindLower (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat) :
      BbKind → List Nat → PolyStructuredExits → Option Nat → MiniRust.LLBC.Block → Prop where
    | empty (callerKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits) (onUnwind : MiniRust.LLBC.Block) :
        onUnwind.statements.isEmpty = true →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals callerKind disabledBrks exits none onUnwind
    | direct (callerKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits) (uwBb : Nat) (onUnwind : MiniRust.LLBC.Block) :
        onUnwind.statements.isEmpty = false →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true true false (uwKind callerKind) disabledBrks uwBb 0 (exits.withNormal none) onUnwind.statements →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals callerKind disabledBrks exits (some uwBb) onUnwind
    | wrapped (callerKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits)
        (uwBb uOut : Nat) (uSs : List PolyStatement) (onUnwind : MiniRust.LLBC.Block) :
        onUnwind.statements.isEmpty = false → allTempStorageDeads userLocals uSs = true →
        lookupBlock? pf.blocks uwBb = some { statements := uSs, terminator := .Goto uOut, kind := uwKind callerKind } →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true true false (uwKind callerKind) disabledBrks uOut 0 (exits.withNormal none) onUnwind.statements →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals callerKind disabledBrks exits (some uwBb) onUnwind

  inductive AstSwitchBranchLower (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat) :
      Bool → Bool → BbKind → List Nat → PolyStructuredExits → List MiniRust.LLBC.Block → Nat → Nat → Prop where
    | mk (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits)
        (branches : List MiniRust.LLBC.Block) (idx tgtBb branchEntry : Nat) (wrap? : Option Nat) (br : MiniRust.LLBC.Block) :
        branches[idx]? = some br → AstSwitchTarget pf.blocks userLocals expectedKind tgtBb branchEntry wrap? →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks branchEntry 0 exits br.statements →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn expectedKind disabledBrks exits branches idx tgtBb

  inductive AstSwitchCasesLower (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat) :
      Bool → Bool → BbKind → List Nat → PolyStructuredExits → List MiniRust.LLBC.Block →
      List (MiniRust.LLBC.ConstExpr × Nat) → List (Int × Nat) → Prop where
    | nil (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits) (branches : List MiniRust.LLBC.Block) :
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn expectedKind disabledBrks exits branches [] []
    | cons (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits)
        (branches : List MiniRust.LLBC.Block) (c : MiniRust.LLBC.ConstExpr) (idx : Nat) (iv : Int) (tgtBb : Nat)
        (cs : List (MiniRust.LLBC.ConstExpr × Nat)) (mcs : List (Int × Nat)) :
        constSwitchInt? krate c = some iv →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn expectedKind disabledBrks exits branches idx tgtBb →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn expectedKind disabledBrks exits branches cs mcs →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn expectedKind disabledBrks exits branches ((c, idx) :: cs) ((iv, tgtBb) :: mcs)
end

/-- Half-UInt32 bound + `Nodup` check for `pf.blocks` (`P2-1`), implying `blockIdsValid`. -/
def blockIdsHalfValid (blocks : PolyBlockMap) : Bool :=
  (blocks.all fun p => Nat.blt p.1 (UInt32.size / 2)) && natListNodup (blocks.map Prod.fst)

theorem blockIdsHalfValid_sound {blocks : PolyBlockMap} (h : blockIdsHalfValid blocks = true) :
    blockIdsValid blocks = true ∧
    (∀ p ∈ blocks, p.1 < UInt32.size / 2) ∧ (blocks.map Prod.fst).Nodup := by
  simp only [blockIdsHalfValid, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  have hb : blockIdsValid blocks = true := by
    simp only [blockIdsValid, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq]
    refine ⟨fun p hp => Nat.lt_trans (h.1 p hp) (by decide), h.2⟩
  exact ⟨hb, h.1, natListNodup_sound h.2⟩

/-- Half-UInt32 bound + `Nodup` check for `pf.locals` and referenced local IDs (`P2-1`),
    implying `localIdsValid`. -/
def localIdsHalfValid (locals : List (Nat × PolyTyId)) (blocks : PolyBlockMap) : Bool :=
  (locals.all fun p => Nat.blt p.1 (UInt32.size / 2)) &&
  natListNodup (locals.map Prod.fst) &&
  ((polyBlocksLocalIds blocks).all fun lid => Nat.blt lid (UInt32.size / 2))

theorem localIdsHalfValid_sound {locals : List (Nat × PolyTyId)} {blocks : PolyBlockMap}
    (h : localIdsHalfValid locals blocks = true) :
    localIdsValid locals blocks = true ∧
    (∀ p ∈ locals, p.1 < UInt32.size / 2) ∧ (locals.map Prod.fst).Nodup ∧
    (∀ lid ∈ polyBlocksLocalIds blocks, lid < UInt32.size / 2) := by
  simp only [localIdsHalfValid, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  have hl : localIdsValid locals blocks = true := by
    simp only [localIdsValid, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq]
    exact ⟨⟨fun p hp => Nat.lt_trans (h.1.1 p hp) (by decide), h.1.2⟩,
      fun lid hlid => Nat.lt_trans (h.2 lid hlid) (by decide)⟩
  exact ⟨hl, h.1.1, natListNodup_sound h.1.2, h.2⟩

/-- Check that every `ld ∈ sbLocals` has a lowering in `pfLocals` (`P0-6`). -/
def checkSbLocalsLower (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (sbLocals : List MiniRust.LLBC.LocalDecl) (pfLocals : List (Nat × PolyTyId)) : Bool :=
  sbLocals.all fun ld =>
    match lookupLocal? pfLocals ld.index with
    | some pty => checkTyLowers krate ptrSize bundle ld.ty pty
    | none => false

theorem checkSbLocalsLower_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {sbLocals : List MiniRust.LLBC.LocalDecl}
    {pfLocals : List (Nat × PolyTyId)}
    (h : checkSbLocalsLower krate ptrSize bundle sbLocals pfLocals = true) :
    ∀ ld ∈ sbLocals, ∃ pty, lookupLocal? pfLocals ld.index = some pty ∧
      TyLowers krate ptrSize bundle ld.ty pty := by
  simp only [checkSbLocalsLower, List.all_eq_true] at h
  intro ld hmem
  have hld := h ld hmem
  cases hlk : lookupLocal? pfLocals ld.index with
  | none => rw [hlk] at hld; simp at hld
  | some pty =>
    rw [hlk] at hld
    exact ⟨pty, rfl, hld⟩

def checkSigInputsMatchLocals (sbLocals : List MiniRust.LLBC.LocalDecl)
    (inputs : List MiniRust.LLBC.Ty) (idx : Nat := 1) : Bool :=
  match inputs with
  | [] => true
  | argTy :: rest =>
    (match sbLocals.find? (·.index == idx) with
     | some ld => llbcTyEq ld.ty argTy
     | none => false) &&
    checkSigInputsMatchLocals sbLocals rest (idx + 1)

theorem checkSigInputsMatchLocals_sound :
    ∀ {sbLocals : List MiniRust.LLBC.LocalDecl} {inputs : List MiniRust.LLBC.Ty} {idx i : Nat}
      {argTy : MiniRust.LLBC.Ty},
      checkSigInputsMatchLocals sbLocals inputs idx = true →
      inputs[i]? = some argTy →
      ∃ ldi ∈ sbLocals, ldi.index = idx + i ∧ LLBCTyEq ldi.ty argTy
  | _, [], _, _, _, _, hget => by simp at hget
  | sbLocals, a :: rest, idx, 0, argTy, h, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [checkSigInputsMatchLocals, Bool.and_eq_true] at h
    cases hf : sbLocals.find? (·.index == idx) with
    | none => rw [hf] at h; simp at h
    | some ldi =>
      rw [hf] at h
      have hmem := List.mem_of_find?_eq_some hf
      have heq : ldi.index = idx := beq_iff_eq.mp (by simpa using List.find?_some hf)
      exact ⟨ldi, hmem, heq, h.1⟩
  | sbLocals, _ :: rest, idx, i + 1, argTy, h, hget => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [checkSigInputsMatchLocals, Bool.and_eq_true] at h
    have ih := checkSigInputsMatchLocals_sound h.2 hget
    rcases ih with ⟨ldi, hmem, hidx, hty⟩
    exact ⟨ldi, hmem, hidx.trans (Nat.add_right_comm idx 1 i), hty⟩

/-- Top-level inductive judgment that `pf` is a valid AST lowering of `fd` (`P0-6`, `P2-1`). -/
structure AstFunLowered (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (fd : MiniRust.LLBC.FunDecl) (pf : PolyFunction) : Prop where
  lowered : ∃ sb blk0,
    fd.body = some sb ∧
    pf.id = fd.id ∧
    pf.start = 0 ∧
    pf.ret = 0 ∧
    pf.specialOp? = none ∧
    pf.constInitKind = .None ∧
    pf.promotedLocals = [] ∧
    pf.safety = (if fd.signature.isUnsafe then .Unsafe else .Safe) ∧
    pf.numTypeVars = fd.generics.numTypes ∧
    pf.numConstVars = fd.generics.numConsts ∧
    pf.numTraitClauses = fd.generics.numTraitClauses ∧
    fd.signature.isVariadic = false ∧
    lowerAbiToCallingConv? fd.signature.abi (isFnTraitFunDeclPure krate fd) = some pf.callingConvention ∧
    pf.implicitWrites = (!fd.itemMeta.noWritable && !fd.isVTableShim) ∧
    pf.args = (List.range sb.argCount).map (· + 1) ∧
    blockIdsValid pf.blocks = true ∧
    (∀ p ∈ pf.blocks, p.1 < UInt32.size / 2) ∧
    localIdsValid pf.locals pf.blocks = true ∧
    (∀ p ∈ pf.locals, p.1 < UInt32.size / 2) ∧
    (∀ lid ∈ polyBlocksLocalIds pf.blocks, lid < UInt32.size / 2) ∧
    fd.signature.inputs.length = sb.argCount ∧
    (sb.locals.map (·.index)).Nodup ∧
    (∀ ld ∈ sb.locals, ∃ pty, lookupLocal? pf.locals ld.index = some pty ∧
      TyLowers krate ptrSize bundle ld.ty pty) ∧
    (∃ ld0 ∈ sb.locals, ld0.index = 0 ∧ LLBCTyEq ld0.ty fd.signature.output) ∧
    (∀ (i : Nat) (argTy : MiniRust.LLBC.Ty), fd.signature.inputs[i]? = some argTy →
      ∃ ldi ∈ sb.locals, ldi.index = i + 1 ∧ LLBCTyEq ldi.ty argTy) ∧
    lookupBlock? pf.blocks 0 = some blk0 ∧
    blk0.kind = .Regular ∧
    blk0.statements.take sb.argCount = pf.args.map (fun lid => .Validate (.Local lid) true) ∧
    AstStmtsLower krate ptrSize bundle pf sb.argCount (sb.locals.map (·.index))
      true false true .Regular [] 0 sb.argCount PolyStructuredExits.empty sb.body.statements

end AstLowerRelations

/-! ## Section 2: Decidable Translation-Validation Checker & Soundness -/

section Checker

def checkCallNextWrapper (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (blocks : PolyBlockMap) (locals : List (Nat × PolyTyId)) (userLocals : List Nat)
    (expectedKind : BbKind) (dest : MiniRust.LLBC.Place) (callDest : PolyPlaceExpr)
    (nextW nextOut : Nat) (isPackedDest : Bool) : Bool :=
  match lookupBlock? blocks nextW with
  | some { statements := nextStmts, terminator := .Goto tgt, kind } =>
    (kind == expectedKind) &&
    (tgt == nextOut) &&
    if !isPackedDest then
      match nextStmts with
      | .Validate d false :: deads =>
        polyPlaceEq d callDest &&
        checkPlaceLowers krate ptrSize bundle dest d &&
        allTempStorageDeads userLocals deads
      | _ => false
    else
      match nextStmts with
      | .Validate (.Local retTmp1) false ::
        .Assign d (.Load (.Local retTmp2)) ::
        .StorageDead retTmp3 :: deads =>
        (retTmp1 == retTmp2) && (retTmp2 == retTmp3) &&
        !userLocals.contains retTmp1 &&
        (match lookupLocal? locals retTmp1 with
         | some ptyId => checkTyLowers krate ptrSize bundle dest.ty ptyId
         | none => false) &&
        polyPlaceEq callDest (.Local retTmp1) &&
        checkPlaceLowers krate ptrSize bundle dest d &&
        allTempStorageDeads userLocals deads
      | _ => false
  | _ => false

theorem checkCallNextWrapper_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {blocks : PolyBlockMap} {locals : List (Nat × PolyTyId)}
    {userLocals : List Nat} {expectedKind : BbKind} {dest : MiniRust.LLBC.Place}
    {callDest : PolyPlaceExpr} {nextW nextOut : Nat} {isPackedDest : Bool}
    (h : checkCallNextWrapper krate ptrSize bundle blocks locals userLocals
      expectedKind dest callDest nextW nextOut isPackedDest = true) :
    ∃ nextStmts deads mDest,
      lookupBlock? blocks nextW =
        some { statements := nextStmts, terminator := .Goto nextOut, kind := expectedKind } ∧
      PlaceLowers krate ptrSize bundle dest mDest ∧
      allTempStorageDeads userLocals deads = true ∧
      ((isPackedDest = false ∧ callDest = mDest ∧
          nextStmts = .Validate mDest false :: deads) ∨
       (isPackedDest = true ∧ ∃ retTmp ptyId,
          retTmp ∉ userLocals ∧
          lookupLocal? locals retTmp = some ptyId ∧
          TyLowers krate ptrSize bundle dest.ty ptyId ∧
          callDest = .Local retTmp ∧
          nextStmts = .Validate (.Local retTmp) false ::
            .Assign mDest (.Load (.Local retTmp)) :: .StorageDead retTmp :: deads)) := by
  simp only [checkCallNextWrapper] at h
  cases hblk : lookupBlock? blocks nextW with
  | none => rw [hblk] at h; simp at h
  | some blk =>
    rw [hblk] at h
    rcases blk with ⟨nextStmts, term, kind⟩
    cases term <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
    case Goto tgt =>
      rcases h with ⟨⟨hk, rfl⟩, hrest⟩
      have hkeq : kind = expectedKind := by cases kind <;> cases expectedKind <;> first | rfl | cases hk
      subst hkeq
      cases isPackedDest with
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hrest
        cases nextStmts with
        | nil => simp at hrest
        | cons s deads =>
          cases s with
          | Validate d fnE =>
            cases fnE with
            | true => simp at hrest
            | false =>
              simp only [Bool.and_eq_true] at hrest
              rcases hrest with ⟨⟨hd, hpl⟩, hdeads⟩
              exact ⟨_, deads, d, rfl, hpl, hdeads, Or.inl ⟨rfl, (polyPlaceEq_sound hd).symm, rfl⟩⟩
          | _ => simp at hrest
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        cases nextStmts with
        | nil => simp at hrest
        | cons s0 ss0 =>
          cases s0 with
          | Validate p0 b0 =>
            cases p0 <;> try simp at hrest
            case Local retTmp1 =>
              cases b0 <;> try simp at hrest
              cases ss0 with
              | nil => simp at hrest
              | cons s1 ss1 =>
                cases s1 with
                | Assign d1 v1 =>
                  cases v1 with
                  | Load pv1 =>
                    cases pv1 with
                    | Local retTmp2 =>
                      cases ss1 with
                      | nil => simp at hrest
                      | cons s2 deads =>
                        cases s2 with
                        | StorageDead retTmp3 =>
                          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrest
                          rcases hrest with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hnu⟩, hty⟩, hcd⟩, hpl⟩, hdeads⟩
                          have hnot : retTmp1 ∉ userLocals := fun hm => absurd hm (of_decide_eq_false hnu)
                          cases hlk : lookupLocal? locals retTmp1 with
                          | none => rw [hlk] at hty; simp at hty
                          | some ptyId =>
                            rw [hlk] at hty
                            exact ⟨_, deads, d1, rfl, hpl, hdeads,
                              Or.inr ⟨rfl, retTmp1, ptyId, hnot, hlk, hty, polyPlaceEq_sound hcd, rfl⟩⟩
                        | _ => simp at hrest
                    | _ => simp at hrest
                  | _ => simp at hrest
                | _ => simp at hrest
          | _ => simp at hrest
    all_goals cases h

def checkBoxAdtOps (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (locals : List (Nat × PolyTyId)) (userLocals : List Nat) :
    List MiniRust.LLBC.Operand → List Nat → List PolyStatement → Bool
  | [], [], [] => true
  | op :: ops, tmp :: tmps, .StorageLive t1 :: .Assign (.Local t2) mOp :: restSs =>
    t1 == tmp && t2 == tmp &&
    !userLocals.contains tmp &&
    (match lookupLocal? locals tmp with
     | some ptyId => checkTyLowers krate ptrSize bundle (operandTy op) ptyId
     | none => false) &&
    checkOperandLowers krate ptrSize bundle op mOp &&
    checkBoxAdtOps krate ptrSize bundle locals userLocals ops tmps restSs
  | _, _, _ => false

theorem checkBoxAdtOps_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {locals : List (Nat × PolyTyId)} {userLocals : List Nat} :
    ∀ {ops : List MiniRust.LLBC.Operand} {tmps : List Nat} {initStmts : List PolyStatement},
      checkBoxAdtOps krate ptrSize bundle locals userLocals ops tmps initStmts = true →
      AstBoxAdtOpsLower krate ptrSize bundle locals userLocals ops tmps initStmts
  | [], [], [], _ => .nil
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h
  | _ :: _, _ :: _, [_], h => by simp [checkBoxAdtOps] at h
  | op :: ops, tmp :: tmps, s0 :: s1 :: restSs, h => by
    cases s0 <;> try (simp [checkBoxAdtOps] at h; done)
    cases s1 with
    | Assign lhs mOp =>
      cases lhs with
      | Local t2 =>
        rename_i t1
        simp only [checkBoxAdtOps, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        rcases h with ⟨⟨⟨⟨⟨ht1, ht2⟩, hnu⟩, hty⟩, hop⟩, hrest⟩
        subst t1; subst t2
        have hnot : tmp ∉ userLocals := fun hm => absurd hm (of_decide_eq_false hnu)
        cases hlk : lookupLocal? locals tmp with
        | none => rw [hlk] at hty; simp at hty
        | some ptyId => rw [hlk] at hty; exact .cons op ops tmp tmps ptyId mOp restSs hnot hlk hty hop (checkBoxAdtOps_sound hrest)
      | _ => simp [checkBoxAdtOps] at h
    | _ => simp [checkBoxAdtOps] at h

def checkCallFuncAndArgs (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (argCount : Nat) (call : MiniRust.LLBC.Call) (term : PolyTerminator)
    (nextW : Nat) (uwW? : Option Nat) (callDest : PolyPlaceExpr) : Bool :=
  match term with
  | .Call callee cc cargs cdest (some nw) uwTgt? =>
    nw == nextW && uwTgt? == uwW? && polyPlaceEq cdest callDest &&
    match call.func with
    | .Regular fp =>
      checkFnPtrLowers krate ptrSize bundle fp callee &&
      checkCallRegularAbi krate fp cc &&
      checkCallArgsLowers krate ptrSize bundle call.args cargs
    | _ => false
  | .CallIndirect fnVal cc cargs cdest (some nw) uwTgt? =>
    nw == nextW && uwTgt? == uwW? && polyPlaceEq cdest callDest &&
    (match call.func with
     | .Move p =>
       match fnVal with
       | .Load mp => checkPlaceLowers krate ptrSize bundle p mp
       | _ => false
     | .Const c => checkOperandLowers krate ptrSize bundle (.Const c) fnVal
     | .Regular _ => false) &&
    checkCallIndirectAbi argCount call.func cc &&
    checkCallArgsLowers krate ptrSize bundle call.args cargs
  | _ => false

theorem checkCallFuncAndArgs_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {argCount : Nat} {call : MiniRust.LLBC.Call}
    {term : PolyTerminator} {nextW : Nat} {uwW? : Option Nat} {callDest : PolyPlaceExpr}
    (h : checkCallFuncAndArgs krate ptrSize bundle argCount call term nextW uwW? callDest = true) :
    (∃ callee cc cargs fp,
        term = .Call callee cc cargs callDest (some nextW) uwW? ∧
        call.func = .Regular fp ∧
        FnPtrLowers krate ptrSize bundle fp callee ∧
        checkCallRegularAbi krate fp cc = true ∧
        CallArgsLowers krate ptrSize bundle call.args cargs) ∨
     (∃ fnVal cc cargs,
        term = .CallIndirect fnVal cc cargs callDest (some nextW) uwW? ∧
        ((∃ p mp, call.func = .Move p ∧ PlaceLowers krate ptrSize bundle p mp ∧ fnVal = .Load mp) ∨
         (∃ c, call.func = .Const c ∧ OperandLowers krate ptrSize bundle (.Const c) fnVal)) ∧
        checkCallIndirectAbi argCount call.func cc = true ∧
        CallArgsLowers krate ptrSize bundle call.args cargs) := by
  cases term with
  | Call callee cc cargs cdest nextOpt uwOpt =>
    cases nextOpt with
    | none => simp [checkCallFuncAndArgs] at h
    | some nw =>
      simp only [checkCallFuncAndArgs, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hcd⟩, hfn⟩; rw [polyPlaceEq_sound hcd]
      cases hfnC : call.func <;> rw [hfnC] at hfn <;> dsimp only at hfn
      · simp only [Bool.and_eq_true] at hfn
        exact Or.inl ⟨callee, cc, cargs, _, rfl, rfl, hfn.1.1, hfn.1.2, hfn.2⟩
      all_goals simp at hfn
  | CallIndirect fnVal cc cargs cdest nextOpt uwOpt =>
    cases nextOpt with
    | none => simp [checkCallFuncAndArgs] at h
    | some nw =>
      simp only [checkCallFuncAndArgs, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, hcd⟩, hfnOk⟩, habi⟩, hargs⟩; rw [polyPlaceEq_sound hcd]
      refine Or.inr ⟨fnVal, cc, cargs, rfl, ?_, habi, hargs⟩
      cases hfnC : call.func <;> rw [hfnC] at hfnOk <;> try simp at hfnOk
      · cases fnVal with | Load mp => exact Or.inl ⟨_, mp, rfl, hfnOk, rfl⟩ | _ => simp at hfnOk
      · exact Or.inr ⟨_, rfl, hfnOk⟩
  | _ => simp [checkCallFuncAndArgs] at h

def checkDropPrecisePacked (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (place : MiniRust.LLBC.Place) (packAlign? : Option Nat) (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) : Bool :=
  (packAlign? == placePackedMinAlignAny? krate place) &&
  match packAlign? with
  | none => packedSub?.isNone
  | some _ =>
    !tyIsKnownUnsizedPure krate place.ty &&
    match packedSubsliceInfoAny? krate place, packedSub? with
    | none, none => true
    | some (base, fromIdx, count), some (mBase, mFrom, mCount) =>
      fromIdx == mFrom && count == mCount && checkPlaceLowers krate ptrSize bundle base mBase
    | _, _ => false

theorem checkDropPrecisePacked_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {place : MiniRust.LLBC.Place} {packAlign? : Option Nat}
    {packedSub? : Option (PolyPlaceExpr × Nat × Nat)}
    (h : checkDropPrecisePacked krate ptrSize bundle place packAlign? packedSub? = true) :
    packAlign? = placePackedMinAlignAny? krate place ∧
    ((packAlign? = none ∧ packedSub? = none) ∨
     (∃ pa, packAlign? = some pa ∧ tyIsKnownUnsizedPure krate place.ty = false ∧
       ((packedSubsliceInfoAny? krate place = none ∧ packedSub? = none) ∨
        (∃ base fromIdx count mBase, packedSubsliceInfoAny? krate place = some (base, fromIdx, count) ∧
           PlaceLowers krate ptrSize bundle base mBase ∧ packedSub? = some (mBase, fromIdx, count))))) := by
  simp only [checkDropPrecisePacked, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hpa, hsub⟩; refine ⟨hpa, ?_⟩
  cases packAlign? with
  | none => simp only [Option.isNone_iff_eq_none] at hsub; exact Or.inl ⟨rfl, hsub⟩
  | some pa =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsub; rcases hsub with ⟨hunsz, hps⟩
    refine Or.inr ⟨pa, rfl, hunsz, ?_⟩
    cases hinfo : packedSubsliceInfoAny? krate place with
    | none => rw [hinfo] at hps; cases packedSub? with | none => exact Or.inl ⟨rfl, rfl⟩ | some _ => simp at hps
    | some info =>
      rw [hinfo] at hps; rcases info with ⟨base, fromIdx, count⟩
      cases packedSub? with
      | none => simp at hps
      | some ps =>
        rcases ps with ⟨mBase, mFrom, mCount⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hps
        rcases hps with ⟨⟨rfl, rfl⟩, hpl⟩; exact Or.inr ⟨base, fromIdx, count, mBase, rfl, hpl, rfl⟩

mutual
  /-- Kernel-reducible validator checking that `stmts` lowers to `pf.blocks` at `(curBb, stmtIdx)`
      under `(allowEmpty, inCleanup, canReturn, expectedKind, disabledBrks, exits)`. -/
  def checkAstBlockLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
      (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (curBb stmtIdx : Nat)
      (exits : PolyStructuredExits) (stmts : List MiniRust.LLBC.Statement)
      (cert : AstBlockCert) : Nat → Bool
    | 0 => false
    | fuel' + 1 =>
      match stmts, cert with
      | [], .nilEmpty => allowEmpty && stmtIdx == 0 && exits.normal == some curBb
      | [], .nilGoto next =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto tgt, kind) =>
          (kind == expectedKind) && (tgt == next) && (exits.normal == some next)
        | _ => false
      | [], .nilReturn =>
        !inCleanup && canReturn && (expectedKind == .Regular) && (exits.normal.isNone) &&
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Return, kind) => kind == .Regular
        | _ => false
      | [], .nilRetGoto retBb =>
        !inCleanup && canReturn && (expectedKind == .Regular) && (exits.normal.isNone) &&
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto tgt, kind) => (kind == .Regular) && (tgt == retBb) && (exits.ret == some retBb)
        | _ => false
      | [], .nilResumeUnwind =>
        inCleanup && (expectedKind == .Cleanup) && (exits.normal.isNone) &&
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .ResumeUnwind, kind) => kind == .Cleanup
        | _ => false
      | [], .nilAbort =>
        inCleanup && (expectedKind != .Cleanup) && (exits.normal.isNone) &&
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Intrinsic .Abort [] _ none, kind) => kind == expectedKind
        | _ => false
      | stmt :: rest, .step scert rcert =>
        checkAstStepCont krate ptrSize bundle pf argCount userLocals
          allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
          stmt rest scert rcert fuel'
      | stmt :: _, .deadTerm scert =>
        checkAstStepDead krate ptrSize bundle pf argCount userLocals
          inCleanup expectedKind disabledBrks curBb stmtIdx exits stmt scert fuel'
      | _, _ => false
  termination_by structural fuel => fuel

  def checkAstStepCont (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
      (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (curBb stmtIdx : Nat)
      (exits : PolyStructuredExits) (stmt : MiniRust.LLBC.Statement)
      (rest : List MiniRust.LLBC.Statement) (scert : AstStepCert) (rcert : AstBlockCert) :
      Nat → Bool
    | 0 => false
    | fuel' + 1 =>
      match stmt, scert with
      | .Nop, .nop =>
        checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
          allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest rcert fuel'
      | .StorageLive loc, .storageLive skipped =>
        if skipped then
          (loc == 0 || loc ≤ argCount) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest rcert fuel'
        else
          !(loc == 0 || loc ≤ argCount) &&
          (match polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
           | some (.StorageLive l) => l == loc
           | _ => false) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel'
      | .StorageDead loc, .storageDead skipped =>
        if skipped then
          (loc == 0 || loc ≤ argCount) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest rcert fuel'
        else
          !(loc == 0 || loc ≤ argCount) &&
          (match polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
           | some (.StorageDead l) => l == loc
           | _ => false) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel'
      | .PlaceMention place, .placeMention =>
        match polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
        | some (.PlaceMention mPlace) =>
          checkPlaceLowers krate ptrSize bundle place mPlace &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel'
        | _ => false
      | .SetDiscriminant dest vid, .setDiscriminant =>
        match dest.ty, polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
        | .Adt ref, some (.SetDiscriminant mDest adtId mvid) =>
          ref.id == adtId && vid == mvid &&
          checkPlaceLowers krate ptrSize bundle dest mDest &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel'
        | _, _ => false
      | .Assign dest rval, .assignSimple withRetag =>
        let expRetag := rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty
        (withRetag == expRetag) &&
        match polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
        | some (.Assign mDest mRval) =>
          checkPlaceLowers krate ptrSize bundle dest mDest &&
          checkRvalueLowers krate ptrSize bundle rval dest.ty mRval &&
          (if withRetag then
            match polyBlockStmtAtKind? pf.blocks curBb (stmtIdx + 1) expectedKind with
            | some (.Validate vDest false) => polyPlaceEq mDest vDest
            | _ => false
          else true) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            allowEmpty inCleanup canReturn expectedKind disabledBrks curBb
            (stmtIdx + (if withRetag then 2 else 1)) exits rest rcert fuel'
        | _ => false
      | .Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op), .assignBoxDerefTransmute =>
        match op with
        | .Copy _srcPlace@({ kind := .Projection boxPlace elem, .. })
        | .Move _srcPlace@({ kind := .Projection boxPlace elem, .. }) =>
          match polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
          | some (.Assign mDest (.UnOp (.Cast (.Transmute tgt)) innerVal)) =>
            checkPlaceLowers krate ptrSize bundle dest mDest &&
            checkTyLowers krate ptrSize bundle dest.ty tgt &&
            (let boxOk := match elem, innerVal with
              | .Field none 0, .Load mBox =>
                isLoweredBoxTy krate boxPlace.ty && checkPlaceLowers krate ptrSize bundle boxPlace mBox
              | _, _ => false
            boxOk || checkOperandLowers krate ptrSize bundle op innerVal) &&
            checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
              allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel'
          | _ => false
        | _ => false
      | .Assign dest (.Aggregate (.Adt _ none none) (ptrOp :: extraOps)),
        .assignBoxAdt (ptrTmp :: extraTmps) withRetag =>
        let ops := ptrOp :: extraOps
        let tmps := ptrTmp :: extraTmps
        let k := tmps.length
        let initLen := 2 * k
        let boxLen := initLen + 1 + k + (if withRetag then 1 else 0)
        isLoweredBoxTy krate dest.ty &&
        (withRetag == !tyDefinitelyNoRetag krate dest.ty) &&
        (ops.length == k) &&
        natListNodup tmps &&
        match lookupBlock? pf.blocks curBb with
        | some { statements := fullSs, kind, .. } =>
          (kind == expectedKind) &&
          (stmtIdx + boxLen ≤ fullSs.length) &&
          let suffix := fullSs.drop stmtIdx
          let initStmts := suffix.take initLen
          checkBoxAdtOps krate ptrSize bundle pf.locals userLocals ops tmps initStmts &&
          match suffix.drop initLen with
          | .Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local pTmp))) :: rest1 =>
            (pTmp == ptrTmp) &&
            checkPlaceLowers krate ptrSize bundle dest mDest &&
            checkTyLowers krate ptrSize bundle dest.ty destTyId &&
            polyStmtListEq (rest1.take k) (tmps.map PolyStatement.StorageDead) &&
            (if withRetag then
              match rest1.drop k with
              | .Validate vDest false :: _ => polyPlaceEq mDest vDest
              | _ => false
            else true) &&
            checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
              allowEmpty inCleanup canReturn expectedKind disabledBrks curBb
              (stmtIdx + boxLen) exits rest rcert fuel'
          | _ => false
        | none => false
      | .Assert data _, .assertStmt okTgt abortBb nextOut hasOkWrap =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Switch (.UnOp (.Cast (.Transmute u8Id)) mCond) [(okTag, tgt)] fb, kind) =>
          (kind == expectedKind) &&
          checkOperandLowers krate ptrSize bundle data.cond mCond &&
          isU8PolyTy bundle u8Id &&
          (okTag == (if data.expected then 1 else 0)) &&
          (tgt == okTgt) &&
          (fb == abortBb) &&
          (match lookupBlock? pf.blocks abortBb with
           | some { statements := failSs, terminator := fterm, kind := fkind } =>
             (fkind == expectedKind) &&
             allTempStorageDeads userLocals failSs &&
             (if data.onFailureIsUb then match fterm with | .Unreachable => true | _ => false
              else match fterm with | .Intrinsic .Abort [] (.Local 0) none => true | _ => false)
           | none => false) &&
          (if !hasOkWrap then okTgt == nextOut
           else match lookupBlock? pf.blocks okTgt with
             | some { statements := wSs, terminator := .Goto wOut, kind := wKind } =>
               (wKind == expectedKind) && allTempStorageDeads userLocals wSs && wOut == nextOut
             | _ => false) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest rcert fuel'
        | _ => false
      | .Loop body, .loopStmt headerBb (some afterBb) bodyCert =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto tgt, kind) =>
          (kind == expectedKind) &&
          (tgt == headerBb) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            false inCleanup false expectedKind
            (disabledBrks.map (· + 1)) headerBb 0 (exits.enterLoop afterBb headerBb) body.statements bodyCert fuel' &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            true inCleanup canReturn expectedKind disabledBrks afterBb 0 exits rest rcert fuel'
        | _ => false
      | .Switch data branches, .switchStmt caseCerts fbInfo (some joinBb) =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Switch mScrut mCases mFb, kind) =>
          (kind == expectedKind) &&
          checkSwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut &&
          intListNodup (mCases.map Prod.fst) &&
          checkAstSwitchCases krate ptrSize bundle pf argCount userLocals
            inCleanup false expectedKind disabledBrks
            (exits.withNormal (some joinBb)) branches data.branches mCases caseCerts fuel' &&
          checkAstSwitchBranch krate ptrSize bundle pf argCount userLocals
            inCleanup false expectedKind disabledBrks
            (exits.withNormal (some joinBb)) branches data.fallback mFb fbInfo fuel' &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            true inCleanup canReturn expectedKind disabledBrks joinBb 0 exits rest rcert fuel'
        | _ => false
      | .Call call dest onUnwind, .callStmt nextW nextOut uwW? uwOut? isPackedDest uwCert? =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], term, kind) =>
          (kind == expectedKind) &&
          let callDestOpt : Option PolyPlaceExpr := match term with
            | .Call _ _ _ cd _ _ | .CallIndirect _ _ _ cd _ _ => some cd
            | _ => none
          (match callDestOpt with
           | some callDest =>
             checkCallFuncAndArgs krate ptrSize bundle argCount call term nextW uwW? callDest &&
             checkCallNextWrapper krate ptrSize bundle pf.blocks pf.locals userLocals
               expectedKind dest callDest nextW nextOut isPackedDest
           | none => false) &&
          (if onUnwind.statements.isEmpty then uwW?.isNone && uwOut?.isNone && uwCert?.isNone
           else match uwW?, uwOut?, uwCert? with
             | some uwBb, some uOut, some uc =>
               (if uwBb == uOut then true
                else match lookupBlock? pf.blocks uwBb with
                  | some { statements := uSs, terminator := .Goto gt, kind := uKind } =>
                    (uKind == uwKind expectedKind) && allTempStorageDeads userLocals uSs && gt == uOut
                  | _ => false) &&
               checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
                 true true false (uwKind expectedKind) disabledBrks uOut 0
                 (exits.withNormal none) onUnwind.statements uc fuel'
             | _, _, _ => false) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest rcert fuel'
        | _ => false
      | .Drop place fnPtr .Conditional _, .dropConditional nextOut =>
        isNoopDestructFnPtr fnPtr &&
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some (.PlaceMention mPlace :: deads, .Goto tgt, kind) =>
          (kind == expectedKind) &&
          (tgt == nextOut) &&
          checkPlaceLowers krate ptrSize bundle place mPlace &&
          allTempStorageDeads userLocals deads &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest rcert fuel'
        | _ => false
      | .Drop place fnPtr .Precise onUnwind, .dropPrecise nextOut uwOut? uwCert? =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Drop mPlace pt callee nOut uwOpt packAlign? packedSub? placeDeads, kind) =>
          (kind == expectedKind) &&
          (nOut == nextOut) &&
          (uwOpt == uwOut?) &&
          checkPlaceLowers krate ptrSize bundle place mPlace &&
          checkTyLowers krate ptrSize bundle place.ty pt &&
          checkFnPtrLowers krate ptrSize bundle fnPtr callee &&
          checkDropPrecisePacked krate ptrSize bundle place packAlign? packedSub? &&
          (placeDeads.all fun loc => !userLocals.contains loc) &&
          (if onUnwind.statements.isEmpty then uwOut?.isNone && uwCert?.isNone
           else match uwOut?, uwCert? with
             | some uwBb, some uc =>
               checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
                 true true false (uwKind expectedKind) disabledBrks uwBb 0
                 (exits.withNormal none) onUnwind.statements uc fuel'
             | _, _ => false) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest rcert fuel'
        | _ => false
      | _, _ => false
  termination_by structural fuel => fuel

  def checkAstStepDead (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
      (inCleanup : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (curBb stmtIdx : Nat)
      (exits : PolyStructuredExits) (stmt : MiniRust.LLBC.Statement) (scert : AstStepCert) :
      Nat → Bool
    | 0 => false
    | fuel' + 1 =>
      match stmt, scert with
      | .Return, .returnStmt =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Return, kind) => (kind == expectedKind) && (expectedKind == .Regular)
        | some ([], .Intrinsic .Abort [] _ none, kind) =>
          (kind == expectedKind) && (expectedKind != .Regular)
        | some ([], .Goto retBb, kind) => (kind == expectedKind) && (exits.ret == some retBb)
        | _ => false
      | .Break depth, .breakStmt d tgt =>
        (depth == d) && !(disabledBrks.contains depth) && (exits.brk[depth]? == some tgt) &&
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto bTgt, kind) => (kind == expectedKind) && (bTgt == tgt)
        | _ => false
      | .Continue depth, .continueStmt d tgt =>
        (depth == d) && (exits.cont[depth]? == some tgt) &&
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto cTgt, kind) => (kind == expectedKind) && (cTgt == tgt)
        | _ => false
      | .UndefinedBehavior, .unreachableStmt =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Unreachable, kind) => kind == expectedKind
        | _ => false
      | .UnwindResume, .unwindResumeStmt =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .ResumeUnwind, kind) => (kind == expectedKind) && (expectedKind == .Cleanup)
        | some ([], .Intrinsic .Abort [] _ none, kind) =>
          (kind == expectedKind) && (expectedKind != .Cleanup)
        | _ => false
      | .UnwindTerminate _, .unwindTerminateStmt =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Intrinsic .Abort [] _ none, kind) => kind == expectedKind
        | _ => false
      | .Panic _ _, .panicStmt =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Intrinsic .Abort [] _ none, kind) => kind == expectedKind
        | _ => false
      | .Loop body, .loopStmt headerBb none bodyCert =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto tgt, kind) =>
          (kind == expectedKind) &&
          (tgt == headerBb) &&
          checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
            false inCleanup false expectedKind
            (0 :: disabledBrks.map (· + 1)) headerBb 0
            ((exits.withNormal none).enterLoop headerBb headerBb) body.statements bodyCert fuel'
        | _ => false
      | .Switch data branches, .switchStmt caseCerts fbInfo none =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Switch mScrut mCases mFb, kind) =>
          (kind == expectedKind) &&
          checkSwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut &&
          intListNodup (mCases.map Prod.fst) &&
          checkAstSwitchCases krate ptrSize bundle pf argCount userLocals
            inCleanup false expectedKind disabledBrks
            (exits.withNormal none) branches data.branches mCases caseCerts fuel' &&
          checkAstSwitchBranch krate ptrSize bundle pf argCount userLocals
            inCleanup false expectedKind disabledBrks
            (exits.withNormal none) branches data.fallback mFb fbInfo fuel'
        | _ => false
      | _, _ => false
  termination_by structural fuel => fuel

  def checkAstSwitchBranch (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
      (inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (exits : PolyStructuredExits)
      (branches : List MiniRust.LLBC.Block) (idx tgtBb : Nat)
      (info : Nat × Option Nat × AstBlockCert) : Nat → Bool
    | 0 => false
    | fuel' + 1 =>
      let (branchEntry, wrap?, brCert) := info
      match branches[idx]? with
      | none => false
      | some br =>
        checkAstSwitchTarget pf.blocks userLocals expectedKind tgtBb branchEntry wrap? &&
        checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
          true inCleanup canReturn expectedKind disabledBrks branchEntry 0 exits br.statements brCert fuel'
  termination_by structural fuel => fuel

  def checkAstSwitchCases (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
      (inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (exits : PolyStructuredExits)
      (branches : List MiniRust.LLBC.Block)
      (cs : List (MiniRust.LLBC.ConstExpr × Nat)) (mcs : List (Int × Nat))
      (infos : List (Nat × Option Nat × AstBlockCert)) : Nat → Bool
    | 0 => false
    | fuel' + 1 =>
      match cs, mcs, infos with
      | [], [], [] => true
      | (c, idx) :: cs, (iv, tgtBb) :: mcs, info :: infos =>
        (constSwitchInt? krate c == some iv) &&
        checkAstSwitchBranch krate ptrSize bundle pf argCount userLocals
          inCleanup canReturn expectedKind disabledBrks exits branches idx tgtBb info fuel' &&
        checkAstSwitchCases krate ptrSize bundle pf argCount userLocals
          inCleanup canReturn expectedKind disabledBrks exits branches cs mcs infos fuel'
      | _, _, _ => false
  termination_by structural fuel => fuel
end

/-- Top-level kernel-reducible validator checking that `pf` is a valid AST lowering of `fd`. -/
def checkAstFunLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (fd : MiniRust.LLBC.FunDecl) (pf : PolyFunction)
    (cert : AstFunCert) : Bool :=
  match fd.body with
  | none => false
  | some sb =>
    let expSafety : SafetyKind := if fd.signature.isUnsafe then .Unsafe else .Safe
    let expSafetyOk : Bool := match pf.safety, expSafety with
      | .Safe, .Safe | .Unsafe, .Unsafe | .Unknown, .Unknown => true
      | _, _ => false
    let constInitNone : Bool := match pf.constInitKind with | .None => true | _ => false
    (pf.id == fd.id) &&
    (pf.start == 0) &&
    (pf.ret == 0) &&
    (pf.specialOp?.isNone) &&
    constInitNone &&
    pf.promotedLocals.isEmpty &&
    expSafetyOk &&
    (pf.numTypeVars == fd.generics.numTypes) &&
    (pf.numConstVars == fd.generics.numConsts) &&
    (pf.numTraitClauses == fd.generics.numTraitClauses) &&
    (!fd.signature.isVariadic) &&
    (lowerAbiToCallingConv? fd.signature.abi (isFnTraitFunDeclPure krate fd) == some pf.callingConvention) &&
    (pf.implicitWrites == (!fd.itemMeta.noWritable && !fd.isVTableShim)) &&
    (pf.args == (List.range sb.argCount).map (· + 1)) &&
    blockIdsHalfValid pf.blocks &&
    localIdsHalfValid pf.locals pf.blocks &&
    (fd.signature.inputs.length == sb.argCount) &&
    natListNodup (sb.locals.map (·.index)) &&
    checkSbLocalsLower krate ptrSize bundle sb.locals pf.locals &&
    (match sb.locals.find? (·.index == 0) with
     | some ld0 => llbcTyEq ld0.ty fd.signature.output
     | none => false) &&
    checkSigInputsMatchLocals sb.locals fd.signature.inputs &&
    match lookupBlock? pf.blocks 0 with
    | none => false
    | some blk0 =>
      (match blk0.kind with | .Regular => true | _ => false) &&
      polyStmtListEq (blk0.statements.take sb.argCount)
        (pf.args.map fun lid => .Validate (.Local lid) true) &&
      checkAstBlockLowers krate ptrSize bundle pf sb.argCount (sb.locals.map (·.index))
        true false true .Regular [] 0 sb.argCount PolyStructuredExits.empty sb.body.statements
        cert.bodyCert cert.fuel

/-! ### Kernel Soundness Proofs for `checkAstFunLowers` -/

private theorem bbKind_eq_of_beq' {a b : BbKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bbKind_ne_of_bne {a b : BbKind} (h : (a != b) = true) : a ≠ b := by
  cases a <;> cases b <;> revert h <;> decide

private theorem callingConv_eq_of_beq {a b : CallingConvention} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem polyBlockDrop?_eq_fullSs {blocks : PolyBlockMap} {bb idx : Nat}
    {ss : List PolyStatement} {term : PolyTerminator} {kind : BbKind}
    (h : polyBlockDrop? blocks bb idx = some (ss, term, kind)) :
    ∃ fullSs,
      lookupBlock? blocks bb = some { statements := fullSs, terminator := term, kind } ∧
      idx ≤ fullSs.length ∧ fullSs.drop idx = ss :=
  polyBlockDrop?_some_lookup h

private theorem checkAssignBoxAdtStep_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {dest : MiniRust.LLBC.Place} {ref : MiniRust.LLBC.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Operand} {extraOps : List MiniRust.LLBC.Operand}
    {ptrTmp : Nat} {extraTmps : List Nat} {withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {rcert : AstBlockCert} {fuel' : Nat}
    (h : checkAstStepCont krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps))) rest
      (.assignBoxAdt (ptrTmp :: extraTmps) withRetag) rcert (fuel' + 1) = true)
    (hcontSound : checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb
      (stmtIdx + (2 * (ptrTmp :: extraTmps).length + 1 + (ptrTmp :: extraTmps).length +
        (if withRetag then 1 else 0))) exits rest rcert fuel' = true →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb
        (stmtIdx + (2 * (ptrTmp :: extraTmps).length + 1 + (ptrTmp :: extraTmps).length +
          (if withRetag then 1 else 0))) exits rest) :
    AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest) := by
  unfold checkAstStepCont at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hbox, hret⟩, _⟩, hnodup⟩, hblkM⟩
  cases hblk : lookupBlock? pf.blocks curBb with
  | none => rw [hblk] at hblkM; simp at hblkM
  | some blk =>
    rw [hblk] at hblkM
    rcases blk with ⟨fullSs, term, kind⟩
    simp only [Bool.and_eq_true] at hblkM
    rcases hblkM with ⟨⟨hk, hle⟩, ⟨hinit, htail⟩⟩
    obtain rfl : kind = expectedKind := bbKind_eq_of_beq' hk
    have hle' : stmtIdx + (2 * (ptrTmp :: extraTmps).length + 1 +
        (ptrTmp :: extraTmps).length + (if withRetag then 1 else 0)) ≤ fullSs.length :=
      of_decide_eq_true hle
    cases hdrop : (fullSs.drop stmtIdx).drop (2 * (ptrTmp :: extraTmps).length) with
    | nil => rw [hdrop] at htail; simp at htail
    | cons s0 rest1 =>
      rw [hdrop] at htail
      cases s0 <;> try (simp at htail; done)
      case Assign mDest mVal =>
        cases mVal <;> try (simp at htail; done)
        case UnOp muop mLoad =>
          cases muop <;> try (simp at htail; done)
          case Cast mck =>
            cases mck <;> try (simp at htail; done)
            case Transmute destTyId =>
              cases mLoad <;> try (simp at htail; done)
              case Load mpLoad =>
                cases mpLoad <;> try (simp at htail; done)
                case Local pTmp =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at htail
                  rcases htail with ⟨⟨⟨⟨⟨rfl, hpl⟩, hty⟩, hdeads⟩, hval⟩, hcont⟩
                  have hdeadsEq := polyStmtListEq_sound hdeads
                  have hinitSound := checkBoxAdtOps_sound hinit
                  have hnodup' := natListNodup_sound hnodup
                  have hlenInit : ((fullSs.drop stmtIdx).take (2 * (pTmp :: extraTmps).length)).length =
                      2 * (pTmp :: extraTmps).length := by rw [List.length_take, List.length_drop]; omega
                  let initStmts := (fullSs.drop stmtIdx).take (2 * (pTmp :: extraTmps).length)
                  let boxSlice := initStmts ++
                    [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local pTmp)))] ++
                    ((pTmp :: extraTmps).map PolyStatement.StorageDead) ++
                    (if withRetag then [.Validate mDest false] else [])
                  have hboxSliceLen : boxSlice.length =
                      2 * (pTmp :: extraTmps).length + 1 + (pTmp :: extraTmps).length + (if withRetag then 1 else 0) := by
                    simp only [boxSlice, List.length_append, List.length_cons, List.length_nil, List.length_map]
                    cases withRetag <;> simp <;> omega
                  have htake : (fullSs.drop stmtIdx).take boxSlice.length = boxSlice := by
                    have hsplit1 := (List.take_append_drop (2 * (pTmp :: extraTmps).length) (fullSs.drop stmtIdx)).symm
                    rw [hdrop] at hsplit1
                    have hdeadsLen : (rest1.take (pTmp :: extraTmps).length).length = (pTmp :: extraTmps).length := by
                      rw [hdeadsEq, List.length_map]
                    have hsplit2 := (List.take_append_drop (pTmp :: extraTmps).length rest1).symm
                    rw [hdeadsEq] at hsplit2
                    cases hw : withRetag with
                    | false =>
                      have hbs : boxSlice = initStmts ++ (.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local pTmp))) ::
                          (pTmp :: extraTmps).map PolyStatement.StorageDead) := by simp [boxSlice, hw, List.append_assoc]
                      have hlen1 : boxSlice.length = initStmts.length + (1 + (pTmp :: extraTmps).length) := by
                        dsimp only [initStmts]; rw [hboxSliceLen, hw, hlenInit]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                      rw [hlen1, hbs, hsplit1, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                      congr 1; rw [Nat.add_comm 1 _, List.take_succ_cons, hsplit2, List.take_append_of_le_length (by simp)]
                      simp [List.take_of_length_le]
                    | true =>
                      subst hw
                      cases hdropK : rest1.drop (pTmp :: extraTmps).length with
                      | nil => rw [hdropK] at hval; simp at hval
                      | cons sv tailRest =>
                        rw [hdropK] at hval
                        cases sv <;> try (simp at hval; done)
                        case Validate vDest fnE =>
                          cases fnE <;> try (simp at hval; done)
                          have hvEq : vDest = mDest := (polyPlaceEq_sound hval).symm; rw [hvEq] at hdropK
                          have hbs : boxSlice = initStmts ++ (.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local pTmp))) ::
                              ((pTmp :: extraTmps).map PolyStatement.StorageDead ++ [.Validate mDest false])) := by simp [boxSlice, List.append_assoc]
                          have hlen1 : boxSlice.length = initStmts.length + (1 + ((pTmp :: extraTmps).length + 1)) := by
                            dsimp only [initStmts]; rw [hboxSliceLen, hlenInit]; simp; omega
                          rw [hlen1, hbs, hsplit1, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                          congr 1; rw [Nat.add_comm 1 _, List.take_succ_cons, hsplit2, hdropK, List.take_append,
                            List.take_of_length_le (by simp), List.length_map, Nat.add_sub_cancel_left]; simp
                  have hleBox : stmtIdx + boxSlice.length ≤ fullSs.length := by rw [hboxSliceLen]; exact hle'
                  have hcont' : AstStmtsLower krate ptrSize bundle pf argCount userLocals
                      allowEmpty inCleanup canReturn kind disabledBrks curBb (stmtIdx + boxSlice.length) exits rest := by
                    rw [hboxSliceLen]; exact hcontSound hcont
                  exact .assignBoxAdt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx exits
                    dest ref ptrOp extraOps pTmp extraTmps mDest destTyId withRetag
                    initStmts boxSlice fullSs term rest hbox hret hnodup' hinitSound hpl hty rfl hblk hleBox htake hcont'

private theorem checkAssertStmtStep_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat} {allowEmpty inCleanup canReturn : Bool}
    {expectedKind : BbKind} {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement}
    {okTgt abortBb nextOut : Nat} {hasOkWrap : Bool} {rcert : AstBlockCert} {fuel' : Nat}
    (h : checkAstStepCont krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
      expectedKind disabledBrks curBb stmtIdx exits (.Assert data onUnwind) rest
      (.assertStmt okTgt abortBb nextOut hasOkWrap) rcert (fuel' + 1) = true)
    (hcontSound : checkAstBlockLowers krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
      expectedKind disabledBrks nextOut 0 exits rest rcert fuel' = true →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest) :
    AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Assert data onUnwind :: rest) := by
  simp only [checkAstStepCont] at h
  cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
  | none => rw [hdrop] at h; simp at h
  | some res =>
    rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
    cases ss with
    | cons => simp at h
    | nil =>
      cases term with
      | Switch scrut cases fb =>
        cases scrut with
        | UnOp uop mCond =>
          cases uop with
          | Cast ck =>
            cases ck with
            | Transmute u8Id =>
              cases cases with
              | nil => simp at h
              | cons p0 ps =>
                cases ps with
                | cons => simp at h
                | nil =>
                  rcases p0 with ⟨okTag, tgt⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at h
                  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hk, hcond⟩, hu8⟩, rfl⟩, rfl⟩, rfl⟩, hfb⟩, hwrap⟩, hcont⟩
                  obtain rfl : expectedKind = kind := (bbKind_eq_of_beq' hk).symm
                  obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                  cases hfbBlk : lookupBlock? pf.blocks fb with
                  | none => rw [hfbBlk] at hfb; simp at hfb
                  | some fblk =>
                    rw [hfbBlk] at hfb; rcases fblk with ⟨failSs, fterm, failKind⟩
                    simp only [Bool.and_eq_true] at hfb; rcases hfb with ⟨⟨hfk, hfailDs⟩, hft⟩
                    obtain rfl : expectedKind = failKind := (bbKind_eq_of_beq' hfk).symm
                    have hfailTerm : fterm = if data.onFailureIsUb then .Unreachable else .Intrinsic .Abort [] (.Local 0) none := by
                      cases hob : data.onFailureIsUb
                      · rw [hob] at hft; simp at hft
                        cases fterm with
                        | Intrinsic op args ret nxt =>
                          cases op <;> try simp at hft
                          cases args <;> try simp at hft
                          cases ret with
                          | Local rp =>
                            cases rp with
                            | succ _ => simp at hft
                            | zero => cases nxt with | none => rfl | some _ => simp at hft
                          | _ => simp at hft
                        | _ => simp at hft
                      · rw [hob] at hft; simp at hft; cases fterm <;> simp at hft; rfl
                    subst hfailTerm
                    refine .assertStmt allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx tgt fb nextOut hasOkWrap data onUnwind fullSs failSs u8Id mCond exits rest hblk hle hfd hcond (isU8PolyTy_sound hu8) hfailDs hfbBlk ?_ (hcontSound hcont)
                    cases hasOkWrap with
                    | false => simp only [Bool.not_false, ↓reduceIte, beq_iff_eq] at hwrap; exact Or.inl ⟨rfl, hwrap⟩
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwrap
                      cases hwBlk : lookupBlock? pf.blocks tgt with
                      | none => rw [hwBlk] at hwrap; simp at hwrap
                      | some wblk =>
                        rw [hwBlk] at hwrap; rcases wblk with ⟨wSs, wTerm, wKind⟩
                        cases wTerm with
                        | Goto wOut =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hwrap
                          rcases hwrap with ⟨⟨hwk, hwDs⟩, rfl⟩
                          obtain rfl : expectedKind = wKind := (bbKind_eq_of_beq' hwk).symm
                          exact Or.inr ⟨rfl, wSs, hwDs, rfl⟩
                        | _ => simp at hwrap
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h

private theorem checkCallStmtStep_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat} {allowEmpty inCleanup canReturn : Bool}
    {expectedKind : BbKind} {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {nextW nextOut : Nat} {uwW? uwOut? : Option Nat}
    {isPackedDest : Bool} {uwCert? : Option AstBlockCert} {rcert : AstBlockCert} {fuel' : Nat}
    (h : checkAstStepCont krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
      expectedKind disabledBrks curBb stmtIdx exits (.Call call dest onUnwind) rest
      (.callStmt nextW nextOut uwW? uwOut? isPackedDest uwCert?) rcert (fuel' + 1) = true)
    (huwSound : ∀ uOut uc, uwOut? = some uOut → uwCert? = some uc →
      checkAstBlockLowers krate ptrSize bundle pf argCount userLocals true true false (uwKind expectedKind)
        disabledBrks uOut 0 (exits.withNormal none) onUnwind.statements uc fuel' = true →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals true true false (uwKind expectedKind) disabledBrks uOut 0 (exits.withNormal none) onUnwind.statements)
    (hcontSound : checkAstBlockLowers krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
      expectedKind disabledBrks nextOut 0 exits rest rcert fuel' = true →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest) :
    AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Call call dest onUnwind :: rest) := by
  unfold checkAstStepCont at h
  cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
  | none => rw [hdrop] at h; simp at h
  | some res =>
    rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
    cases ss with
    | cons => simp at h
    | nil =>
      dsimp only at h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hk, ⟨hcallM, huwOk⟩, hcont⟩
      obtain rfl : expectedKind = kind := (bbKind_eq_of_beq' hk).symm
      obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
      have hrest := hcontSound hcont
      have huwSpec : AstUnwindLower krate ptrSize bundle pf argCount userLocals expectedKind disabledBrks exits uwW? onUnwind := by
        cases he : onUnwind.statements.isEmpty with
        | true =>
          rw [he] at huwOk; simp only [↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none] at huwOk
          rw [huwOk.1.1]; exact .empty expectedKind disabledBrks exits onUnwind he
        | false =>
          rw [he] at huwOk; simp only [Bool.false_eq_true, ↓reduceIte] at huwOk
          cases huwW : uwW? with
          | none => rw [huwW] at huwOk; simp at huwOk
          | some uwBb =>
            rw [huwW] at huwOk
            cases huwOut : uwOut? with
            | none => rw [huwOut] at huwOk; simp at huwOk
            | some uOut =>
              rw [huwOut] at huwOk
              cases huwC : uwCert? with
              | none => rw [huwC] at huwOk; simp at huwOk
              | some uc =>
                rw [huwC] at huwOk; simp only [Bool.and_eq_true] at huwOk; rcases huwOk with ⟨hwrap, huc⟩
                have hucSound := huwSound uOut uc huwOut huwC huc
                by_cases heq : uwBb == uOut
                · have heq' := beq_iff_eq.mp heq; subst heq'; exact .direct expectedKind disabledBrks exits uwBb onUnwind he hucSound
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hwrap
                  cases hblkU : lookupBlock? pf.blocks uwBb with
                  | none => rw [hblkU] at hwrap; simp at hwrap
                  | some ublk =>
                    rw [hblkU] at hwrap; rcases ublk with ⟨uSs, uTerm, uKind⟩
                    cases uTerm with
                    | Goto gt =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hwrap; rcases hwrap with ⟨⟨huk, huDs⟩, rfl⟩
                      obtain rfl : uKind = uwKind expectedKind := bbKind_eq_of_beq' huk
                      exact .wrapped expectedKind disabledBrks exits uwBb gt uSs onUnwind he huDs hblkU hucSound
                    | _ => simp at hwrap
      cases term with
      | Call callee cc cargs cdest nextOpt uwOpt =>
        dsimp only at hcallM; simp only [Bool.and_eq_true] at hcallM
        obtain ⟨nextStmts, deads, mDest, hnextW, hmDest, hdeads, hpack⟩ := checkCallNextWrapper_sound hcallM.2
        exact .callStmt allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx nextW nextOut uwW? isPackedDest call dest onUnwind fullSs nextStmts deads (.Call callee cc cargs cdest nextOpt uwOpt) mDest cdest exits rest hblk hle hfd hmDest (checkCallFuncAndArgs_sound hcallM.1) hdeads hpack hnextW huwSpec hrest
      | CallIndirect fnVal cc cargs cdest nextOpt uwOpt =>
        dsimp only at hcallM; simp only [Bool.and_eq_true] at hcallM
        obtain ⟨nextStmts, deads, mDest, hnextW, hmDest, hdeads, hpack⟩ := checkCallNextWrapper_sound hcallM.2
        exact .callStmt allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx nextW nextOut uwW? isPackedDest call dest onUnwind fullSs nextStmts deads (.CallIndirect fnVal cc cargs cdest nextOpt uwOpt) mDest cdest exits rest hblk hle hfd hmDest (checkCallFuncAndArgs_sound hcallM.1) hdeads hpack hnextW huwSpec hrest
      | _ => simp at hcallM

private theorem checkDropPreciseStep_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat} {allowEmpty inCleanup canReturn : Bool}
    {expectedKind : BbKind} {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {nextOut : Nat} {uwOut? : Option Nat}
    {uwCert? : Option AstBlockCert} {rcert : AstBlockCert} {fuel' : Nat}
    (h : checkAstStepCont krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
      expectedKind disabledBrks curBb stmtIdx exits (.Drop place fnPtr .Precise onUnwind) rest
      (.dropPrecise nextOut uwOut? uwCert?) rcert (fuel' + 1) = true)
    (huwSound : ∀ uwBb uc, uwOut? = some uwBb → uwCert? = some uc →
      checkAstBlockLowers krate ptrSize bundle pf argCount userLocals true true false (uwKind expectedKind)
        disabledBrks uwBb 0 (exits.withNormal none) onUnwind.statements uc fuel' = true →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals true true false (uwKind expectedKind) disabledBrks uwBb 0 (exits.withNormal none) onUnwind.statements)
    (hcontSound : checkAstBlockLowers krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
      expectedKind disabledBrks nextOut 0 exits rest rcert fuel' = true →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest) :
    AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (.Drop place fnPtr .Precise onUnwind :: rest) := by
  unfold checkAstStepCont at h
  cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
  | none => rw [hdrop] at h; simp at h
  | some res =>
    rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
    cases ss with
    | cons => simp at h
    | nil =>
      cases term with
      | Drop mPlace pt callee nOut uwOpt packAlign? packedSub? placeDeads =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, rfl⟩, rfl⟩, hpl⟩, hty⟩, hfp⟩, hpk⟩, hpds⟩, huwOk⟩, hcont⟩
        obtain rfl : expectedKind = kind := (bbKind_eq_of_beq' hk).symm
        obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
        obtain ⟨hpa, hps⟩ := checkDropPrecisePacked_sound hpk
        have hpds' : ∀ loc ∈ placeDeads, loc ∉ userLocals := fun loc hmem hm => absurd hm (of_decide_eq_false (hpds loc hmem))
        refine .dropPrecise allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx nOut uwOpt place fnPtr onUnwind fullSs mPlace pt callee packAlign? packedSub? placeDeads exits rest hblk hle hfd hpl hty hfp hpa hps hpds' ?_ (hcontSound hcont)
        cases he : onUnwind.statements.isEmpty with
        | true => rw [he] at huwOk; simp only [↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none] at huwOk; rw [huwOk.1]; exact .empty expectedKind disabledBrks exits onUnwind he
        | false =>
          rw [he] at huwOk; simp only [Bool.false_eq_true, ↓reduceIte] at huwOk
          cases huwO : uwOpt with
          | none => rw [huwO] at huwOk; simp at huwOk
          | some uwBb =>
            rw [huwO] at huwOk
            cases huwC : uwCert? with
            | none => rw [huwC] at huwOk; simp at huwOk
            | some uc => rw [huwC] at huwOk; dsimp only at huwOk; exact .direct expectedKind disabledBrks exits uwBb onUnwind he (huwSound uwBb uc huwO huwC huwOk)
      | _ => simp at h

private theorem checkBoxDerefTransmuteStep_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {dest : MiniRust.LLBC.Place} {op : MiniRust.LLBC.Operand}
    {rest : List MiniRust.LLBC.Statement} {rcert : AstBlockCert} {fuel' : Nat}
    (h : checkAstStepCont krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op)) rest
      .assignBoxDerefTransmute rcert (fuel' + 1) = true)
    (hcontSound : checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel' = true →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest) :
    AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
      (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest) := by
  have handleOp : ∀ (srcPlace : MiniRust.LLBC.Place), (op = .Copy srcPlace ∨ op = .Move srcPlace) →
      AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
        (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest) := by
    intro srcPlace hopEq
    rcases srcPlace with ⟨pk, sty⟩
    cases pk with
    | Local _ | Global _ _ =>
      rcases hopEq with rfl | rfl <;> (simp only [checkAstStepCont] at h; simp at h)
    | Projection boxPlace elem =>
      rcases hopEq with rfl | rfl <;> (
        simp only [checkAstStepCont] at h
        cases hst : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
        | none => rw [hst] at h; simp at h
        | some s =>
          rw [hst] at h
          cases s <;> try (simp only at h; cases h; done)
          case Assign mDest mVal =>
            cases mVal <;> try (simp only at h; cases h; done)
            case UnOp muop innerVal =>
              cases muop <;> try (simp only at h; cases h; done)
              case Cast mck =>
                cases mck <;> try (simp only at h; cases h; done)
                case Transmute tgt =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
                  rcases h with ⟨⟨⟨hp, ht⟩, hboxOrOp⟩, hcont⟩
                  refine .assignBoxDerefTransmute allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits
                    dest _ { kind := .Projection boxPlace elem, ty := sty } boxPlace elem mDest tgt innerVal rest
                    (by simp) rfl hst hp ht ?_ (hcontSound hcont)
                  rcases hboxOrOp with hbox | hopLow
                  · left
                    cases elem with
                    | Field varOpt fid =>
                      cases varOpt with
                      | some _ => simp at hbox
                      | none =>
                        cases fid with
                        | succ _ => simp at hbox
                        | zero =>
                          cases innerVal with
                          | Load mBox => simp only [Bool.and_eq_true] at hbox; exact ⟨mBox, rfl, hbox.1, hbox.2, rfl⟩
                          | _ => simp at hbox
                    | _ => simp at hbox
                  · exact Or.inr hopLow)
  cases op with
  | Copy sp => exact handleOp sp (Or.inl rfl)
  | Move sp => exact handleOp sp (Or.inr rfl)
  | Const _ => simp only [checkAstStepCont] at h; cases h

mutual
  theorem checkAstBlockLowers_sound (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
      (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (curBb stmtIdx : Nat)
      (exits : PolyStructuredExits) (stmts : List MiniRust.LLBC.Statement)
      (cert : AstBlockCert) (fuel : Nat)
      (h : checkAstBlockLowers krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmts cert fuel = true) :
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmts := by
    cases fuel with
    | zero => simp [checkAstBlockLowers] at h
    | succ fuel' =>
      cases stmts with
      | nil =>
        cases cert with
        | nilEmpty =>
          simp only [checkAstBlockLowers, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, rfl⟩, hn⟩
          exact .nilEmpty inCleanup canReturn expectedKind disabledBrks curBb exits hn
        | nilGoto next =>
          simp only [checkAstBlockLowers] at h
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at h; simp at h
          | some res =>
            rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
            cases ss with | cons => simp at h | nil =>
            cases term with
            | Goto tgt =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hk, rfl⟩, hnorm⟩
              have hkeq := bbKind_eq_of_beq' hk; subst hkeq
              obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
              exact .nilGoto allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx _ fullSs exits hblk hle hfd hnorm
            | _ => simp at h
        | nilReturn =>
          simp only [checkAstBlockLowers, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
          rcases h with ⟨⟨⟨⟨hinC, hcanR⟩, hke⟩, hnorm⟩, hdropM⟩; subst hinC; subst hcanR
          have hkeq := bbKind_eq_of_beq' hke; subst hkeq
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at hdropM; simp at hdropM
          | some res =>
            rw [hdrop] at hdropM; rcases res with ⟨ss, term, kind⟩
            cases ss with | cons => simp at hdropM | nil =>
            cases term with
            | Return =>
              have hkeq2 := bbKind_eq_of_beq' hdropM; subst hkeq2
              obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
              exact .nilReturn allowEmpty disabledBrks curBb stmtIdx fullSs exits hnorm hblk hle hfd
            | _ => simp at hdropM
        | nilRetGoto retBb =>
          simp only [checkAstBlockLowers, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
          rcases h with ⟨⟨⟨⟨hinC, hcanR⟩, hke⟩, hnorm⟩, hdropM⟩; subst hinC; subst hcanR
          have hkeq := bbKind_eq_of_beq' hke; subst hkeq
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at hdropM; simp at hdropM
          | some res =>
            rw [hdrop] at hdropM; rcases res with ⟨ss, term, kind⟩
            cases ss with | cons => simp at hdropM | nil =>
            cases term with
            | Goto tgt =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hdropM; rcases hdropM with ⟨⟨hk, rfl⟩, hret⟩
              have hkeq2 := bbKind_eq_of_beq' hk; subst hkeq2
              obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
              exact .nilRetGoto allowEmpty disabledBrks curBb stmtIdx _ fullSs exits hnorm hblk hle hfd hret
            | _ => simp at hdropM
        | nilResumeUnwind =>
          simp only [checkAstBlockLowers, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
          rcases h with ⟨⟨⟨hinC, hke⟩, hnorm⟩, hdropM⟩; subst hinC
          have hkeq := bbKind_eq_of_beq' hke; subst hkeq
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at hdropM; simp at hdropM
          | some res =>
            rw [hdrop] at hdropM; rcases res with ⟨ss, term, kind⟩
            cases ss with | cons => simp at hdropM | nil =>
            cases term with
            | ResumeUnwind =>
              have hkeq2 := bbKind_eq_of_beq' hdropM; subst hkeq2
              obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
              exact .nilResumeUnwind allowEmpty canReturn disabledBrks curBb stmtIdx fullSs exits hnorm hblk hle hfd
            | _ => simp at hdropM
        | nilAbort =>
          simp only [checkAstBlockLowers, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
          rcases h with ⟨⟨⟨hinC, hne⟩, hnorm⟩, hdropM⟩; subst hinC
          have hne' := bbKind_ne_of_bne hne
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at hdropM; simp at hdropM
          | some res =>
            rw [hdrop] at hdropM; rcases res with ⟨ss, term, kind⟩
            cases ss with | cons => simp at hdropM | nil =>
            cases term <;> try simp at hdropM
            case Intrinsic op args rp nxt =>
              cases op <;> try simp at hdropM
              cases args <;> cases nxt <;> try simp at hdropM
              have hkeq2 := bbKind_eq_of_beq' hdropM; subst hkeq2
              obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
              exact .nilAbort allowEmpty canReturn kind disabledBrks curBb stmtIdx fullSs rp exits hnorm hne' hblk hle hfd
        | step _ _ | deadTerm _ => simp [checkAstBlockLowers] at h
      | cons stmt rest =>
        cases cert with
        | step scert rcert =>
          simp only [checkAstBlockLowers] at h
          exact checkAstStepCont_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmt rest scert rcert fuel' h
        | deadTerm scert =>
          simp only [checkAstBlockLowers] at h
          exact checkAstStepDead_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmt rest scert fuel' h
        | nilEmpty | nilGoto _ | nilReturn | nilRetGoto _ | nilResumeUnwind | nilAbort => simp [checkAstBlockLowers] at h
  termination_by fuel

  theorem checkAstStepCont_sound (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle) (pf : PolyFunction)
      (argCount : Nat) (userLocals : List Nat) (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (curBb stmtIdx : Nat) (exits : PolyStructuredExits) (stmt : MiniRust.LLBC.Statement)
      (rest : List MiniRust.LLBC.Statement) (scert : AstStepCert) (rcert : AstBlockCert) (fuel : Nat)
      (h : checkAstStepCont krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind
        disabledBrks curBb stmtIdx exits stmt rest scert rcert fuel = true) :
      AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (stmt :: rest) := by
    cases fuel with
    | zero => simp [checkAstStepCont] at h
    | succ fuel' =>
      cases stmt with
      | Nop =>
        cases scert with
        | nop => simp only [checkAstStepCont] at h; exact .nop allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest rcert fuel' h)
        | _ => simp [checkAstStepCont] at h
      | StorageLive loc =>
        cases scert with
        | storageLive skipped =>
          simp only [checkAstStepCont] at h
          cases skipped with
          | true =>
            simp only [↓reduceIte, Bool.and_eq_true] at h
            exact .storageLiveSkip allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx loc exits rest h.1 (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest rcert fuel' h.2)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h; rcases h with ⟨⟨hskip, hst⟩, hrest⟩
            cases hblk : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
            | none => rw [hblk] at hst; simp at hst
            | some s =>
              rw [hblk] at hst; cases s <;> simp at hst; subst hst
              exact .storageLiveEmit allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx _ exits rest hskip hblk (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel' hrest)
        | _ => simp [checkAstStepCont] at h
      | StorageDead loc =>
        cases scert with
        | storageDead skipped =>
          simp only [checkAstStepCont] at h
          cases skipped with
          | true =>
            simp only [↓reduceIte, Bool.and_eq_true] at h
            exact .storageDeadSkip allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx loc exits rest h.1 (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits rest rcert fuel' h.2)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h; rcases h with ⟨⟨hskip, hst⟩, hrest⟩
            cases hblk : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
            | none => rw [hblk] at hst; simp at hst
            | some s =>
              rw [hblk] at hst; cases s <;> simp at hst; subst hst
              exact .storageDeadEmit allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx _ exits rest hskip hblk (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel' hrest)
        | _ => simp [checkAstStepCont] at h
      | PlaceMention place =>
        cases scert with
        | placeMention =>
          simp only [checkAstStepCont] at h
          cases hst : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
          | none => rw [hst] at h; simp at h
          | some s =>
            rw [hst] at h; cases s <;> simp at h; rcases h with ⟨hp, hrest⟩
            exact .placeMention allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits place _ rest hst hp (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel' hrest)
        | _ => simp [checkAstStepCont] at h
      | SetDiscriminant dest vid =>
        cases scert with
        | setDiscriminant =>
          simp only [checkAstStepCont] at h
          cases hty : dest.ty with
          | Adt ref =>
            rw [hty] at h
            cases hst : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
            | none => rw [hst] at h; simp at h
            | some s =>
              rw [hst] at h; cases s <;> simp at h; rcases h with ⟨⟨⟨rfl, rfl⟩, hp⟩, hrest⟩
              exact .setDiscriminant allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits dest ref vid _ rest hty hst hp (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel' hrest)
          | _ => rw [hty] at h; simp at h
        | _ => simp [checkAstStepCont] at h
      | Assign dest rval =>
        cases scert with
        | assignSimple withRetag =>
          simp only [checkAstStepCont, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨hw, hrest⟩
          cases hst : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind with
          | none => rw [hst] at hrest; simp at hrest
          | some s =>
            rw [hst] at hrest
            cases s with
            | Assign mDest mRval =>
              simp only [Bool.and_eq_true] at hrest; rcases hrest with ⟨⟨⟨hp, hr⟩, hv⟩, hcont⟩
              refine .assignSimple allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits dest rval mDest mRval withRetag rest hw hst hp hr ?_ (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + (if withRetag then 2 else 1)) exits rest rcert fuel' hcont)
              intro hwt; subst hwt; simp only [↓reduceIte] at hv
              cases hst1 : polyBlockStmtAtKind? pf.blocks curBb (stmtIdx + 1) expectedKind with
              | none => rw [hst1] at hv; simp at hv
              | some s1 =>
                rw [hst1] at hv
                cases s1 with
                | Validate vDest fnE => cases fnE with | true => simp at hv | false => rw [polyPlaceEq_sound hv]
                | _ => simp at hv
            | _ => simp at hrest
        | assignBoxDerefTransmute =>
          cases rval with
          | UnaryOp uop op =>
            cases uop with
            | Cast ck =>
              cases ck with
              | Other tag =>
                by_cases htag : tag = "BoxDerefTransmute"
                · subst htag; exact checkBoxDerefTransmuteStep_sound h (fun hc => checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb (stmtIdx + 1) exits rest rcert fuel' hc)
                · simp only [checkAstStepCont] at h; simp [htag] at h
              | _ => simp only [checkAstStepCont] at h; cases h
            | _ => simp only [checkAstStepCont] at h; cases h
          | _ => simp only [checkAstStepCont] at h; cases h
        | assignBoxAdt tmps withRetag =>
          cases tmps with
          | nil =>
            cases rval with
            | Aggregate ak ops =>
              cases ak with
              | Adt ref vid? fid? => cases vid? <;> cases fid? <;> cases ops <;> simp [checkAstStepCont] at h
              | _ => simp [checkAstStepCont] at h
            | _ => simp [checkAstStepCont] at h
          | cons ptrTmp extraTmps =>
            cases rval with
            | Aggregate ak ops =>
              cases ak with
              | Adt ref vid? fid? =>
                cases vid? with
                | some _ => simp [checkAstStepCont] at h
                | none =>
                  cases fid? with
                  | some _ => simp [checkAstStepCont] at h
                  | none =>
                    cases ops with
                    | nil => simp [checkAstStepCont] at h
                    | cons ptrOp extraOps => exact checkAssignBoxAdtStep_sound h (fun hc => checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb _ exits rest rcert fuel' hc)
              | _ => simp [checkAstStepCont] at h
            | _ => simp [checkAstStepCont] at h
        | _ => simp [checkAstStepCont] at h
      | Assert data onUnwind =>
        cases scert with
        | assertStmt okTgt abortBb nextOut hasOkWrap => exact checkAssertStmtStep_sound h (fun hc => checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest rcert fuel' hc)
        | _ => simp [checkAstStepCont] at h
      | Loop body =>
        cases scert with
        | loopStmt headerBb afterBb? bodyCert =>
          cases afterBb? with
          | none => simp [checkAstStepCont] at h
          | some afterBb =>
            simp only [checkAstStepCont] at h
            cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
            | none => rw [hdrop] at h; simp at h
            | some res =>
              rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
              cases ss with
              | cons => simp at h
              | nil =>
                cases term with
                | Goto tgt =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨hk, rfl⟩, hbody⟩, hcont⟩
                  have hkeq := bbKind_eq_of_beq' hk; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                  have hbody' := checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals false inCleanup false kind (disabledBrks.map (· + 1)) tgt 0 (exits.enterLoop afterBb tgt) body.statements bodyCert fuel' hbody
                  have hrest' := checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true inCleanup canReturn kind disabledBrks afterBb 0 exits rest rcert fuel' hcont
                  exact .loopStmtCont allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx tgt afterBb fullSs body exits rest hblk hle hfd hbody' hrest'
                | _ => simp at h
        | _ => simp [checkAstStepCont] at h
      | Switch data branches =>
        cases scert with
        | switchStmt caseCerts fbInfo joinBb? =>
          cases joinBb? with
          | none => simp [checkAstStepCont] at h
          | some joinBb =>
            simp only [checkAstStepCont] at h
            cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
            | none => rw [hdrop] at h; simp at h
            | some res =>
              rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
              cases ss with
              | cons => simp at h
              | nil =>
                cases term with
                | Switch mScrut mCases mFb =>
                  simp only [Bool.and_eq_true] at h; rcases h with ⟨⟨⟨⟨⟨hk, hsc⟩, hnd⟩, hcs⟩, hfb⟩, hcont⟩
                  have hkeq := bbKind_eq_of_beq' hk; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                  have hcs' := checkAstSwitchCases_sound krate ptrSize bundle pf argCount userLocals inCleanup false kind disabledBrks (exits.withNormal (some joinBb)) branches data.branches mCases caseCerts fuel' hcs
                  have hfb' := checkAstSwitchBranch_sound krate ptrSize bundle pf argCount userLocals inCleanup false kind disabledBrks (exits.withNormal (some joinBb)) branches data.fallback mFb fbInfo fuel' hfb
                  have hrest' := checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true inCleanup canReturn kind disabledBrks joinBb 0 exits rest rcert fuel' hcont
                  exact .switchStmtJoin allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx joinBb data branches fullSs mScrut mCases mFb exits rest hblk hle hfd (checkSwitchScrutLowers_sound hsc) (intListNodup_sound hnd) hcs' hfb' hrest'
                | _ => simp at h
        | _ => simp [checkAstStepCont] at h
      | Call call dest onUnwind =>
        cases scert with
        | callStmt nextW nextOut uwW? uwOut? isPackedDest uwCert? =>
          exact checkCallStmtStep_sound h (fun uOut uc _ _ hc => checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true true false (uwKind expectedKind) disabledBrks uOut 0 (exits.withNormal none) onUnwind.statements uc fuel' hc) (fun hc => checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest rcert fuel' hc)
        | _ => simp [checkAstStepCont] at h
      | Drop place fnPtr dropKind onUnwind =>
        cases dropKind with
        | Conditional =>
          cases scert with
          | dropConditional nextOut =>
            simp only [checkAstStepCont, Bool.and_eq_true] at h; rcases h with ⟨hnoop, hdropM⟩
            cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
            | none => rw [hdrop] at hdropM; simp at hdropM
            | some res =>
              rw [hdrop] at hdropM; rcases res with ⟨ss, term, kind⟩
              cases ss with
              | nil => simp at hdropM
              | cons s0 deads =>
                cases s0 with
                | PlaceMention mPlace =>
                  cases term with
                  | Goto tgt =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hdropM; rcases hdropM with ⟨⟨⟨⟨hk, rfl⟩, hpl⟩, hdeads⟩, hcont⟩
                    have hkeq := bbKind_eq_of_beq' hk; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                    have hrest' := checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true inCleanup canReturn kind disabledBrks tgt 0 exits rest rcert fuel' hcont
                    exact .dropConditional allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx tgt place fnPtr onUnwind fullSs deads mPlace exits rest hnoop hpl hdeads hblk hle hfd hrest'
                  | _ => simp at hdropM
                | _ => simp at hdropM
          | _ => simp [checkAstStepCont] at h
        | Precise =>
          cases scert with
          | dropPrecise nextOut uwOut? uwCert? =>
            exact checkDropPreciseStep_sound h (fun uwBb uc _ _ hc => checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true true false (uwKind expectedKind) disabledBrks uwBb 0 (exits.withNormal none) onUnwind.statements uc fuel' hc) (fun hc => checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals true inCleanup canReturn expectedKind disabledBrks nextOut 0 exits rest rcert fuel' hc)
          | _ => simp [checkAstStepCont] at h
      | _ => cases scert <;> simp [checkAstStepCont] at h
  termination_by fuel

  theorem checkAstStepDead_sound (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle) (pf : PolyFunction)
      (argCount : Nat) (userLocals : List Nat) (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (curBb stmtIdx : Nat) (exits : PolyStructuredExits) (stmt : MiniRust.LLBC.Statement)
      (rest : List MiniRust.LLBC.Statement) (scert : AstStepCert) (fuel : Nat)
      (h : checkAstStepDead krate ptrSize bundle pf argCount userLocals inCleanup expectedKind disabledBrks curBb stmtIdx exits stmt scert fuel = true) :
      AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits (stmt :: rest) := by
    cases fuel with
    | zero => simp [checkAstStepDead] at h
    | succ fuel' =>
      cases stmt with
      | Return =>
        cases scert with
        | returnStmt =>
          simp only [checkAstStepDead] at h
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at h; simp at h
          | some res =>
            rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
            cases ss with
            | cons => simp at h
            | nil =>
              obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
              cases term with
              | Return =>
                simp only [Bool.and_eq_true] at h
                have hkeq := bbKind_eq_of_beq' h.1; have hreg := bbKind_eq_of_beq' h.2; subst hkeq; subst hreg
                exact .returnStmt allowEmpty inCleanup canReturn .Regular disabledBrks curBb stmtIdx fullSs .Return exits rest hblk hle hfd (Or.inl ⟨rfl, rfl⟩)
              | Intrinsic op args rp nxt =>
                cases op <;> try simp at h
                cases args <;> cases nxt <;> try simp at h
                have hkeq := bbKind_eq_of_beq' h.1; subst hkeq
                exact .returnStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx fullSs (.Intrinsic .Abort [] rp none) exits rest hblk hle hfd (Or.inr (Or.inl ⟨bbKind_ne_of_bne h.2, rp, rfl⟩))
              | Goto retBb =>
                simp only [Bool.and_eq_true, beq_iff_eq] at h; have hkeq := bbKind_eq_of_beq' h.1; subst hkeq
                exact .returnStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx fullSs (.Goto retBb) exits rest hblk hle hfd (Or.inr (Or.inr ⟨retBb, rfl, h.2⟩))
              | _ => simp at h
        | _ => simp [checkAstStepDead] at h
      | Break depth =>
        cases scert with
        | breakStmt d tgt =>
          simp only [checkAstStepDead, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h; rcases h with ⟨⟨⟨rfl, hnd⟩, hbrk⟩, hrest⟩
          have hnd' : depth ∉ disabledBrks := fun hm => by rw [List.contains_iff_mem.mpr hm] at hnd; cases hnd
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at hrest; simp at hrest
          | some res =>
            rw [hdrop] at hrest; rcases res with ⟨ss, term, kind⟩
            cases ss with
            | cons => simp at hrest
            | nil =>
              cases term with
              | Goto bTgt =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hrest; rcases hrest with ⟨hk, rfl⟩
                have hkeq := bbKind_eq_of_beq' hk; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                exact .breakStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx depth _ fullSs exits rest hnd' hbrk hblk hle hfd
              | _ => simp at hrest
        | _ => simp [checkAstStepDead] at h
      | Continue depth =>
        cases scert with
        | continueStmt d tgt =>
          simp only [checkAstStepDead, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨rfl, hcont⟩, hrest⟩
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at hrest; simp at hrest
          | some res =>
            rw [hdrop] at hrest; rcases res with ⟨ss, term, kind⟩
            cases ss with
            | cons => simp at hrest
            | nil =>
              cases term with
              | Goto cTgt =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hrest; rcases hrest with ⟨hk, rfl⟩
                have hkeq := bbKind_eq_of_beq' hk; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                exact .continueStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx depth _ fullSs exits rest hcont hblk hle hfd
              | _ => simp at hrest
        | _ => simp [checkAstStepDead] at h
      | UndefinedBehavior =>
        cases scert with
        | unreachableStmt =>
          simp only [checkAstStepDead] at h
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at h; simp at h
          | some res =>
            rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
            cases ss with
            | cons => simp at h
            | nil =>
              cases term with
              | Unreachable =>
                have hkeq := bbKind_eq_of_beq' h; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                exact .unreachableStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx fullSs exits rest hblk hle hfd
              | _ => simp at h
        | _ => simp [checkAstStepDead] at h
      | UnwindResume =>
        cases scert with
        | unwindResumeStmt =>
          simp only [checkAstStepDead] at h
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at h; simp at h
          | some res =>
            rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
            cases ss with
            | cons => simp at h
            | nil =>
              obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
              cases term with
              | ResumeUnwind =>
                simp only [Bool.and_eq_true] at h; have hkeq := bbKind_eq_of_beq' h.1; have hcl := bbKind_eq_of_beq' h.2; subst hkeq; subst hcl
                exact .unwindResumeStmt allowEmpty inCleanup canReturn .Cleanup disabledBrks curBb stmtIdx fullSs .ResumeUnwind exits rest hblk hle hfd (Or.inl ⟨rfl, rfl⟩)
              | Intrinsic op args rp nxt =>
                cases op <;> try simp at h
                cases args <;> cases nxt <;> try simp at h
                have hkeq := bbKind_eq_of_beq' h.1; subst hkeq
                exact .unwindResumeStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx fullSs (.Intrinsic .Abort [] rp none) exits rest hblk hle hfd (Or.inr ⟨bbKind_ne_of_bne h.2, rp, rfl⟩)
              | _ => simp at h
        | _ => simp [checkAstStepDead] at h
      | UnwindTerminate funId =>
        cases scert with
        | unwindTerminateStmt =>
          simp only [checkAstStepDead] at h
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at h; simp at h
          | some res =>
            rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
            cases ss with
            | cons => simp at h
            | nil =>
              cases term with
              | Intrinsic op args rp nxt =>
                cases op <;> try simp at h
                cases args <;> cases nxt <;> try simp at h
                have hkeq := bbKind_eq_of_beq' h; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                exact .unwindTerminateStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx funId fullSs rp exits rest hblk hle hfd
              | _ => simp at h
        | _ => simp [checkAstStepDead] at h
      | Panic call onUnwind =>
        cases scert with
        | panicStmt =>
          simp only [checkAstStepDead] at h
          cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
          | none => rw [hdrop] at h; simp at h
          | some res =>
            rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
            cases ss with
            | cons => simp at h
            | nil =>
              cases term with
              | Intrinsic op args rp nxt =>
                cases op <;> try simp at h
                cases args <;> cases nxt <;> try simp at h
                have hkeq := bbKind_eq_of_beq' h; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                exact .panicStmt allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx call onUnwind fullSs rp exits rest hblk hle hfd
              | _ => simp at h
        | _ => simp [checkAstStepDead] at h
      | Loop body =>
        cases scert with
        | loopStmt headerBb afterBb? bodyCert =>
          cases afterBb? with
          | some _ => simp [checkAstStepDead] at h
          | none =>
            simp only [checkAstStepDead] at h
            cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
            | none => rw [hdrop] at h; simp at h
            | some res =>
              rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
              cases ss with
              | cons => simp at h
              | nil =>
                cases term with
                | Goto tgt =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hk, rfl⟩, hbody⟩
                  have hkeq := bbKind_eq_of_beq' hk; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                  have hbody' := checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals false inCleanup false kind (0 :: disabledBrks.map (· + 1)) tgt 0 ((exits.withNormal none).enterLoop tgt tgt) body.statements bodyCert fuel' hbody
                  exact .loopStmtDiv allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx tgt fullSs body exits rest hblk hle hfd hbody'
                | _ => simp at h
        | _ => simp [checkAstStepDead] at h
      | Switch data branches =>
        cases scert with
        | switchStmt caseCerts fbInfo joinBb? =>
          cases joinBb? with
          | some _ => simp [checkAstStepDead] at h
          | none =>
            simp only [checkAstStepDead] at h
            cases hdrop : polyBlockDrop? pf.blocks curBb stmtIdx with
            | none => rw [hdrop] at h; simp at h
            | some res =>
              rw [hdrop] at h; rcases res with ⟨ss, term, kind⟩
              cases ss with
              | cons => simp at h
              | nil =>
                cases term with
                | Switch mScrut mCases mFb =>
                  simp only [Bool.and_eq_true] at h; rcases h with ⟨⟨⟨⟨hk, hsc⟩, hnd⟩, hcs⟩, hfb⟩
                  have hkeq := bbKind_eq_of_beq' hk; subst hkeq; obtain ⟨fullSs, hblk, hle, hfd⟩ := polyBlockDrop?_eq_fullSs hdrop
                  have hcs' := checkAstSwitchCases_sound krate ptrSize bundle pf argCount userLocals inCleanup false kind disabledBrks (exits.withNormal none) branches data.branches mCases caseCerts fuel' hcs
                  have hfb' := checkAstSwitchBranch_sound krate ptrSize bundle pf argCount userLocals inCleanup false kind disabledBrks (exits.withNormal none) branches data.fallback mFb fbInfo fuel' hfb
                  exact .switchStmtDiv allowEmpty inCleanup canReturn kind disabledBrks curBb stmtIdx data branches fullSs mScrut mCases mFb exits rest hblk hle hfd (checkSwitchScrutLowers_sound hsc) (intListNodup_sound hnd) hcs' hfb'
                | _ => simp at h
        | _ => simp [checkAstStepDead] at h
      | _ => cases scert <;> simp [checkAstStepDead] at h
  termination_by fuel

  theorem checkAstSwitchBranch_sound (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle) (pf : PolyFunction)
      (argCount : Nat) (userLocals : List Nat) (inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (exits : PolyStructuredExits) (branches : List MiniRust.LLBC.Block)
      (idx tgtBb : Nat) (info : Nat × Option Nat × AstBlockCert) (fuel : Nat)
      (h : checkAstSwitchBranch krate ptrSize bundle pf argCount userLocals inCleanup canReturn expectedKind disabledBrks exits branches idx tgtBb info fuel = true) :
      AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn expectedKind disabledBrks exits branches idx tgtBb := by
    cases fuel with
    | zero => simp [checkAstSwitchBranch] at h
    | succ fuel' =>
      rcases info with ⟨branchEntry, wrap?, brCert⟩; simp only [checkAstSwitchBranch] at h
      cases hbr : branches[idx]? with
      | none => rw [hbr] at h; simp at h
      | some br =>
        rw [hbr] at h; simp only [Bool.and_eq_true] at h
        exact .mk inCleanup canReturn expectedKind disabledBrks exits branches idx tgtBb branchEntry wrap? br hbr
          (checkAstSwitchTarget_sound h.1)
          (checkAstBlockLowers_sound krate ptrSize bundle pf argCount userLocals
            true inCleanup canReturn expectedKind disabledBrks branchEntry 0 exits br.statements brCert fuel' h.2)
  termination_by fuel

  theorem checkAstSwitchCases_sound (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
      (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
      (inCleanup canReturn : Bool) (expectedKind : BbKind)
      (disabledBrks : List Nat) (exits : PolyStructuredExits)
      (branches : List MiniRust.LLBC.Block)
      (cs : List (MiniRust.LLBC.ConstExpr × Nat)) (mcs : List (Int × Nat))
      (infos : List (Nat × Option Nat × AstBlockCert)) (fuel : Nat)
      (h : checkAstSwitchCases krate ptrSize bundle pf argCount userLocals
        inCleanup canReturn expectedKind disabledBrks exits branches cs mcs infos fuel = true) :
      AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals
        inCleanup canReturn expectedKind disabledBrks exits branches cs mcs := by
    cases fuel with
    | zero => simp [checkAstSwitchCases] at h
    | succ fuel' =>
      cases cs with
      | nil =>
        cases mcs <;> cases infos <;> simp [checkAstSwitchCases] at h
        exact .nil inCleanup canReturn expectedKind disabledBrks exits branches
      | cons hd cs' =>
        cases mcs with
        | nil => cases infos <;> simp [checkAstSwitchCases] at h
        | cons mhd mcs' =>
          cases infos with
          | nil => simp [checkAstSwitchCases] at h
          | cons info infos' =>
            rcases hd with ⟨c, idx⟩
            rcases mhd with ⟨iv, tgtBb⟩
            simp only [checkAstSwitchCases, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨hc, hbr⟩, hrest⟩
            exact .cons inCleanup canReturn expectedKind disabledBrks exits branches c idx iv tgtBb cs' mcs' hc
              (checkAstSwitchBranch_sound krate ptrSize bundle pf argCount userLocals
                inCleanup canReturn expectedKind disabledBrks exits branches idx tgtBb info fuel' hbr)
              (checkAstSwitchCases_sound krate ptrSize bundle pf argCount userLocals
                inCleanup canReturn expectedKind disabledBrks exits branches cs' mcs' infos' fuel' hrest)
  termination_by fuel
end

/-- Kernel-checked soundness theorem for `checkAstFunLowers`. -/
theorem checkAstFunLowers_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {fd : MiniRust.LLBC.FunDecl} {pf : PolyFunction} {cert : AstFunCert}
    (h : checkAstFunLowers krate ptrSize bundle fd pf cert = true) :
    AstFunLowered krate ptrSize bundle fd pf := by
  simp only [checkAstFunLowers] at h
  cases hbody : fd.body with
  | none => rw [hbody] at h; simp at h
  | some sb =>
    rw [hbody] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff,
      Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hid, hstart⟩, hret⟩, hsop⟩, hci⟩, hprom⟩, hsaf⟩, hntv⟩, hncv⟩, hntc⟩,
      hnvar⟩, habi⟩, himpw⟩, hargs⟩, hbids⟩, hlids⟩, hilen⟩, hsbnodup⟩, hsbtys⟩, hld0⟩, hinputs⟩, hblkRest⟩
    have hci' : pf.constInitKind = .None := by
      cases hcik : pf.constInitKind <;> rw [hcik] at hci <;> simp at hci <;> rfl
    have hsaf' : pf.safety = (if fd.signature.isUnsafe then .Unsafe else .Safe) := by
      cases hs : pf.safety <;> cases hu : fd.signature.isUnsafe <;> rw [hs, hu] at hsaf <;> simp at hsaf <;> rfl
    have habi' : lowerAbiToCallingConv? fd.signature.abi (isFnTraitFunDeclPure krate fd) =
        some pf.callingConvention := by
      cases hcc : lowerAbiToCallingConv? fd.signature.abi (isFnTraitFunDeclPure krate fd) with
      | none => rw [hcc] at habi; simp at habi
      | some cc => rw [hcc] at habi; simp at habi; rw [callingConv_eq_of_beq habi]
    obtain ⟨hbids', hblt, _⟩ := blockIdsHalfValid_sound hbids
    obtain ⟨hlids', hllt, _, hblt2⟩ := localIdsHalfValid_sound hlids
    have hsbtys' := checkSbLocalsLower_sound hsbtys
    have hld0' : ∃ ld0 ∈ sb.locals, ld0.index = 0 ∧ LLBCTyEq ld0.ty fd.signature.output := by
      cases hf : sb.locals.find? (·.index == 0) with
      | none => rw [hf] at hld0; simp at hld0
      | some ld0 =>
        rw [hf] at hld0
        exact ⟨ld0, List.mem_of_find?_eq_some hf, beq_iff_eq.mp (by simpa using List.find?_some hf), hld0⟩
    have hinputs' : ∀ (i : Nat) (argTy : MiniRust.LLBC.Ty), fd.signature.inputs[i]? = some argTy →
        ∃ ldi ∈ sb.locals, ldi.index = i + 1 ∧ LLBCTyEq ldi.ty argTy :=
      fun i argTy hget => by
        simpa [Nat.add_comm] using checkSigInputsMatchLocals_sound hinputs hget
    cases hblk0 : lookupBlock? pf.blocks 0 with
    | none => rw [hblk0] at hblkRest; simp at hblkRest
    | some blk0 =>
      rw [hblk0] at hblkRest
      simp only [Bool.and_eq_true] at hblkRest
      have hk0 : blk0.kind = .Regular := by
        cases hbk : blk0.kind <;> rw [hbk] at hblkRest <;> simp at hblkRest <;> rfl
      refine ⟨⟨sb, blk0, hbody, hid, hstart, hret, hsop, hci', hprom, hsaf', hntv, hncv, hntc,
        hnvar, habi', himpw, hargs, hbids', hblt, hlids', hllt, hblt2, hilen, natListNodup_sound hsbnodup,
        hsbtys', hld0', hinputs', hblk0, hk0, polyStmtListEq_sound hblkRest.1.2, ?_⟩⟩
      exact checkAstBlockLowers_sound krate ptrSize bundle pf sb.argCount (sb.locals.map (·.index))
        true false true .Regular [] 0 sb.argCount PolyStructuredExits.empty sb.body.statements
        cert.bodyCert cert.fuel hblkRest.2

end Checker

/-! ## Section 3: Bridge into `StructLowering.PolyStructuredAux` & `buildAstFunCert?` -/

section PolyStructuredBridge

theorem polyStructuredAux_congr_exits {blocks : PolyBlockMap} {a : Bool}
    {db : List Nat} {entry : Nat} {ex1 ex2 : PolyStructuredExits}
    (h : PolyStructuredAux blocks a db entry ex1)
    (hnorm : ex1.normal = ex2.normal) (hret : ex1.ret = ex2.ret)
    (habort : ex1.abort = ex2.abort) (hcont : ex1.cont = ex2.cont)
    (hbrk : ∀ i, i ∉ db → ex1.brk[i]? = ex2.brk[i]?) :
    PolyStructuredAux blocks a db entry ex2 := by
  induction h generalizing ex2 with
  | empty _ bb _ hn => exact .empty _ bb ex2 (hnorm ▸ hn)
  | stmts a _ e nxt ss k _ hblk hn => exact .stmts a _ e nxt ss k ex2 hblk (hnorm ▸ hn)
  | seq a _ e m _ _ _ ih1 ih2 =>
    exact .seq a _ e m ex2 (ih1 rfl hret habort hcont hbrk) (ih2 hnorm hret habort hcont hbrk)
  | switch a _ e ss k sc cs fb _ hblk _ _ ihcs ihfb =>
    exact .switch a _ e ss k sc cs fb ex2 hblk
      (fun p hp => ihcs p hp hnorm hret habort hcont hbrk) (ihfb hnorm hret habort hcont hbrk)
  | loop a dbLoop hd brkBb ex1_loop hnorm1 _ ih =>
    have hnorm2 : ∀ n, ex2.normal = some n → brkBb = n := fun n hn => hnorm1 n (hnorm.trans hn)
    have hnone : ex1_loop.normal.isNone = ex2.normal.isNone := by rw [hnorm]
    refine .loop a _ hd brkBb ex2 hnorm2 ?_
    rw [← hnone]
    refine ih rfl (by simp [hret]) (by simp [habort]) (by simp [hcont]) ?_
    intro i hi; cases i with | zero => rfl | succ k => exact hbrk k fun hm => hi (by simp [hm])
  | brk a _ e ss k d tgt _ hnd hblk hg => exact .brk a _ e ss k d tgt ex2 hnd hblk (hbrk d hnd ▸ hg)
  | cont a _ e ss k d tgt _ hblk hg => exact .cont a _ e ss k d tgt ex2 hblk (hcont ▸ hg)
  | ret a _ e ss k _ hblk => exact .ret a _ e ss k ex2 hblk
  | retGoto a _ e rbb ss k _ hblk hr => exact .retGoto a _ e rbb ss k ex2 hblk (hret ▸ hr)
  | abort a _ e ss k rp _ hblk => exact .abort a _ e ss k rp ex2 hblk
  | abortGoto a _ e abb ss k _ hblk ha => exact .abortGoto a _ e abb ss k ex2 hblk (habort ▸ ha)
  | unreachable a _ e ss k _ hblk => exact .unreachable a _ e ss k ex2 hblk
  | resumeUnwind a _ e ss k _ hblk => exact .resumeUnwind a _ e ss k ex2 hblk
  | call a _ e ss k cal cc args rp no uo _ hblk _ _ ihn ihu =>
    exact .call a _ e ss k cal cc args rp no uo ex2 hblk
      (fun b hb => ihn b hb hnorm hret habort hcont hbrk) (fun b hb => ihu b hb rfl hret habort hcont hbrk)
  | callIndirect a _ e ss k fv cc args rp no uo _ hblk _ _ ihn ihu =>
    exact .callIndirect a _ e ss k fv cc args rp no uo ex2 hblk
      (fun b hb => ihn b hb hnorm hret habort hcont hbrk) (fun b hb => ihu b hb rfl hret habort hcont hbrk)
  | intrinsic a _ e ss k op args rp no _ hblk _ ihn =>
    exact .intrinsic a _ e ss k op args rp no ex2 hblk (fun b hb => ihn b hb hnorm hret habort hcont hbrk)
  | drop a _ e ss k pl ty cal nb uo pa ps pds _ hblk _ _ ihn ihu =>
    exact .drop a _ e ss k pl ty cal nb uo pa ps pds ex2 hblk
      (ihn hnorm hret habort hcont hbrk) (fun b hb => ihu b hb rfl hret habort hcont hbrk)
  | assert a _ e ok fb ss k cond exp fss fk fret _ hblk hfb _ ih =>
    exact .assert a _ e ok fb ss k cond exp fss fk fret ex2 hblk hfb (ih hnorm hret habort hcont hbrk)

/-- Drop the `normal = none` restriction in `PolyStructuredAux`. -/
theorem polyStructuredAux_of_withNormal_none {blocks : PolyBlockMap} {a : Bool}
    {db : List Nat} {entry : Nat} {exits : PolyStructuredExits}
    (h : PolyStructuredAux blocks a db entry (exits.withNormal none)) :
    PolyStructuredAux blocks a db entry exits := by
  generalize hex : exits.withNormal none = ex0 at h
  induction h generalizing exits with
  | empty _ bb _ hn =>
    subst hex; simp at hn
  | stmts _ _ _ _ _ _ _ _ hn =>
    subst hex; simp at hn
  | seq a db e m _ _ _ ih1 ih2 =>
    subst hex
    have h1' : PolyStructuredAux blocks a db e (exits.withNormal (some m)) := ‹_›
    exact .seq a db e m exits h1' (ih2 rfl)
  | switch a db e ss k sc cs fb _ hblk _ _ ihcs ihfb =>
    subst hex
    exact .switch a db e ss k sc cs fb exits hblk
      (fun p hp => ihcs p hp rfl) (ihfb rfl)
  | loop a db hd brkBb _ _ hbody _ =>
    subst hex
    simp only [Option.isNone_none, ↓reduceIte, List.singleton_append] at hbody
    rw [enterLoop_withNormal] at hbody
    let brkBb' := exits.normal.getD brkBb
    have hnorm' : ∀ n, exits.normal = some n → brkBb' = n := fun n hn => by
      simp [brkBb', hn]
    have hbody1 : PolyStructuredAux blocks false (0 :: db.map (· + 1)) hd (exits.enterLoop brkBb' hd) := by
      refine polyStructuredAux_congr_exits hbody rfl rfl rfl rfl ?_
      intro i hi
      cases i with
      | zero => exact absurd (List.mem_cons_self ..) hi
      | succ k => rfl
    have hbody2 : PolyStructuredAux blocks false
        ((if exits.normal.isNone then [0] else []) ++ db.map (· + 1)) hd
        (exits.enterLoop brkBb' hd) := by
      refine hbody1.weaken_disabledBrks ?_
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_map] at hx ⊢
      rcases hx with hx0 | ⟨y, hy, rfl⟩
      · cases hnn : exits.normal.isNone <;> rw [hnn] at hx0
        · simp at hx0
        · simp only [↓reduceIte, List.mem_singleton] at hx0; exact Or.inl hx0
      · exact Or.inr ⟨y, hy, rfl⟩
    exact .loop a db hd brkBb' exits hnorm' hbody2
  | brk a db e ss k d tgt _ hnd hblk hg =>
    subst hex; exact .brk a db e ss k d tgt exits hnd hblk hg
  | cont a db e ss k d tgt _ hblk hg =>
    subst hex; exact .cont a db e ss k d tgt exits hblk hg
  | ret a db e ss k _ hblk =>
    subst hex; exact .ret a db e ss k exits hblk
  | retGoto a db e rbb ss k _ hblk hr =>
    subst hex; exact .retGoto a db e rbb ss k exits hblk hr
  | abort a db e ss k rp _ hblk =>
    subst hex; exact .abort a db e ss k rp exits hblk
  | abortGoto a db e abb ss k _ hblk ha =>
    subst hex; exact .abortGoto a db e abb ss k exits hblk ha
  | unreachable a db e ss k _ hblk =>
    subst hex; exact .unreachable a db e ss k exits hblk
  | resumeUnwind a db e ss k _ hblk =>
    subst hex; exact .resumeUnwind a db e ss k exits hblk
  | call a db e ss k cal cc args rp no uo _ hblk _ _ ihn ihu =>
    subst hex
    refine .call a db e ss k cal cc args rp no uo exits hblk
      (fun b hb => ihn b hb rfl) (fun b hb => ?_)
    exact ihu b hb (exits := exits.withNormal none) rfl
  | callIndirect a db e ss k fv cc args rp no uo _ hblk _ _ ihn ihu =>
    subst hex
    refine .callIndirect a db e ss k fv cc args rp no uo exits hblk
      (fun b hb => ihn b hb rfl) (fun b hb => ?_)
    exact ihu b hb (exits := exits.withNormal none) rfl
  | intrinsic a db e ss k op args rp no _ hblk _ ihn =>
    subst hex
    exact .intrinsic a db e ss k op args rp no exits hblk (fun b hb => ihn b hb rfl)
  | drop a db e ss k pl ty cal nb uo pa ps pds _ hblk _ _ ihn ihu =>
    subst hex
    refine .drop a db e ss k pl ty cal nb uo pa ps pds exits hblk (ihn rfl) (fun b hb => ?_)
    exact ihu b hb (exits := exits.withNormal none) rfl
  | assert a db e ok fb ss k cond exp fss fk fret _ hblk hfb _ ih =>
    subst hex
    exact .assert a db e ok fb ss k cond exp fss fk fret exits hblk hfb (ih rfl)

theorem AstSwitchTarget.toPolyStructuredAux {blocks : PolyBlockMap} {userLocals : List Nat}
    {expectedKind : BbKind} {disabledBrks : List Nat} {tgtBb branchEntry : Nat}
    {wrap? : Option Nat} {exits : PolyStructuredExits}
    (htgt : AstSwitchTarget blocks userLocals expectedKind tgtBb branchEntry wrap?)
    (hbr : PolyStructuredAux blocks true disabledBrks branchEntry exits) :
    PolyStructuredAux blocks true disabledBrks tgtBb exits := by
  cases htgt with
  | direct => exact hbr
  | wrapped _ _ ds _ hblk =>
    exact .seq true disabledBrks tgtBb branchEntry exits
      (.stmts true disabledBrks tgtBb branchEntry ds expectedKind (exits.withNormal (some branchEntry)) hblk rfl)
      hbr

/-- Bridge from `AstStmtsLower` at ANY `(curBb, stmtIdx)` to `StructLowering.PolyStructuredAux`. -/
theorem AstStmtsLower_to_PolyStructuredAux {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat}
    {exits : PolyStructuredExits} {stmts : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmts) :
    PolyStructuredAux pf.blocks allowEmpty disabledBrks curBb exits :=
  @AstStmtsLower.rec krate ptrSize bundle pf argCount userLocals
    (fun allowEmpty _ _ _ disabledBrks curBb _ exits _ _ =>
      PolyStructuredAux pf.blocks allowEmpty disabledBrks curBb exits)
    (fun _ disabledBrks exits uwOpt _ _ =>
      ∀ uwBb, uwOpt = some uwBb → PolyStructuredAux pf.blocks true disabledBrks uwBb (exits.withNormal none))
    (fun _ _ _ disabledBrks exits _ _ tgtBb _ =>
      PolyStructuredAux pf.blocks true disabledBrks tgtBb exits)
    (fun _ _ _ disabledBrks exits _ _ mcs _ =>
      ∀ p ∈ mcs, PolyStructuredAux pf.blocks true disabledBrks p.2 exits)
    (fun _ _ _ db curBb exits hn => .empty db curBb exits hn)
    (fun a _ _ kind db curBb _ next fullSs exits hblk _ _ hn =>
      .stmts a db curBb next fullSs kind exits hblk hn)
    (fun a db curBb _ fullSs exits _ hblk _ _ => .ret a db curBb fullSs .Regular exits hblk)
    (fun a db curBb _ retBb fullSs exits _ hblk _ _ hr =>
      .retGoto a db curBb retBb fullSs .Regular exits hblk hr)
    (fun a _ db curBb _ fullSs exits _ hblk _ _ => .resumeUnwind a db curBb fullSs .Cleanup exits hblk)
    (fun a _ kind db curBb _ fullSs rp exits _ _ hblk _ _ => .abort a db curBb fullSs kind rp exits hblk)
    (fun _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun a _ _ kind db curBb _ fullSs term exits _ hblk _ _ hterm => by
      rcases hterm with ⟨rfl, rfl⟩ | ⟨_, rp, rfl⟩ | ⟨retBb, rfl, hret⟩
      · exact .ret a db curBb fullSs .Regular exits hblk
      · exact .abort a db curBb fullSs kind rp exits hblk
      · exact .retGoto a db curBb retBb fullSs kind exits hblk hret)
    (fun a _ _ kind db curBb _ depth target fullSs exits _ hnd hbrk hblk _ _ =>
      .brk a db curBb fullSs kind depth target exits hnd hblk hbrk)
    (fun a _ _ kind db curBb _ depth target fullSs exits _ hcont hblk _ _ =>
      .cont a db curBb fullSs kind depth target exits hblk hcont)
    (fun a _ _ kind db curBb _ fullSs exits _ hblk _ _ =>
      .unreachable a db curBb fullSs kind exits hblk)
    (fun a _ _ kind db curBb _ fullSs term exits _ hblk _ _ hterm => by
      rcases hterm with ⟨rfl, rfl⟩ | ⟨_, rp, rfl⟩
      · exact .resumeUnwind a db curBb fullSs .Cleanup exits hblk
      · exact .abort a db curBb fullSs kind rp exits hblk)
    (fun a _ _ kind db curBb _ _ fullSs rp exits _ hblk _ _ =>
      .abort a db curBb fullSs kind rp exits hblk)
    (fun a _ _ kind db curBb _ _ _ fullSs rp exits _ hblk _ _ =>
      .abort a db curBb fullSs kind rp exits hblk)
    (fun a _ _ kind db curBb _ okTgt abortBb nextOut hasOkWrap data _ fullSs failSs u8Id mCond
        exits _ hblk _ _ _ _ _ hfb hwrap _ hrestPoly => by
      have hokPoly : PolyStructuredAux pf.blocks true db okTgt exits := by
        rcases hwrap with ⟨_, rfl⟩ | ⟨_, wSs, _, hwBlk⟩
        · exact hrestPoly
        · exact .seq true db okTgt nextOut exits (.stmts true db okTgt nextOut wSs kind (exits.withNormal (some nextOut)) hwBlk rfl) hrestPoly
      refine .switch a db curBb fullSs kind (.UnOp (.Cast (.Transmute u8Id)) mCond) [(if data.expected then 1 else 0, okTgt)] abortBb exits hblk ?_ ?_
      · intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hokPoly
      · cases hob : data.onFailureIsUb <;> rw [hob] at hfb <;> simp at hfb
        · exact .abort true db abortBb failSs kind (.Local 0) exits hfb
        · exact .unreachable true db abortBb failSs kind exits hfb)
    (fun a _ _ kind db curBb _ headerBb afterBb fullSs _ exits _ hblk _ _ _ _ hbodyPoly hrestPoly =>
      have hloop : PolyStructuredAux pf.blocks true db headerBb (exits.withNormal (some afterBb)) :=
        .loop true db headerBb afterBb (exits.withNormal (some afterBb)) (fun _ hn => by cases hn; rfl) (by simpa [enterLoop_withNormal] using hbodyPoly)
      .seq a db curBb afterBb exits (.seq a db curBb headerBb (exits.withNormal (some afterBb)) (.stmts a db curBb headerBb fullSs kind ((exits.withNormal (some afterBb)).withNormal (some headerBb)) hblk rfl) hloop) hrestPoly)
    (fun a _ _ kind db curBb _ headerBb fullSs _ exits _ hblk _ _ _ hbodyPoly =>
      have hloop : PolyStructuredAux pf.blocks true db headerBb (exits.withNormal none) :=
        .loop true db headerBb headerBb (exits.withNormal none) (fun _ hn => by cases hn) (by simpa using hbodyPoly)
      polyStructuredAux_of_withNormal_none (.seq a db curBb headerBb (exits.withNormal none) (.stmts a db curBb headerBb fullSs kind ((exits.withNormal none).withNormal (some headerBb)) hblk rfl) hloop))
    (fun a _ _ kind db curBb _ joinBb _ _ fullSs mScrut mCases mFb exits _ hblk _ _ _ _ _ _ _ hcsPoly hfbPoly hrestPoly =>
      .seq a db curBb joinBb exits (.switch a db curBb fullSs kind mScrut mCases mFb (exits.withNormal (some joinBb)) hblk hcsPoly hfbPoly) hrestPoly)
    (fun a _ _ kind db curBb _ _ _ fullSs mScrut mCases mFb exits _ hblk _ _ _ _ _ _ hcsPoly hfbPoly =>
      polyStructuredAux_of_withNormal_none (.switch a db curBb fullSs kind mScrut mCases mFb (exits.withNormal none) hblk hcsPoly hfbPoly))
    (fun a _ _ kind db curBb _ nextOut _ _ _ fullSs _ _ exits _ _ _ _ hblk _ _ _ hrestPoly =>
      .seq a db curBb nextOut exits (.stmts a db curBb nextOut fullSs kind (exits.withNormal (some nextOut)) hblk rfl) hrestPoly)
    (fun a _ _ kind db curBb _ nextW nextOut uwTgt? _ _ _ _ fullSs nextStmts _ term _ callDest
        exits _ hblk _ _ _ hterm _ _ hnextW _ _ huwPoly hrestPoly => by
      have hnextWPoly : PolyStructuredAux pf.blocks true db nextW exits :=
        .seq true db nextW nextOut exits (.stmts true db nextW nextOut nextStmts kind (exits.withNormal (some nextOut)) hnextW rfl) hrestPoly
      rcases hterm with ⟨callee, cc, cargs, _, rfl, _⟩ | ⟨fnVal, cc, cargs, rfl, _⟩
      · exact .call a db curBb fullSs kind callee cc cargs callDest (some nextW) uwTgt? exits hblk (fun _ hb => by cases hb; exact hnextWPoly) huwPoly
      · exact .callIndirect a db curBb fullSs kind fnVal cc cargs callDest (some nextW) uwTgt? exits hblk (fun _ hb => by cases hb; exact hnextWPoly) huwPoly)
    (fun a _ _ kind db curBb _ nextOut uwOpt _ _ _ fullSs mPlace pt callee packAlign? packedSub?
        placeDeads exits _ hblk _ _ _ _ _ _ _ _ _ _ huwPoly hrestPoly =>
      .drop a db curBb fullSs kind mPlace pt callee nextOut uwOpt packAlign? packedSub? placeDeads exits hblk hrestPoly huwPoly)
    (fun _ _ _ _ _ _ huw => by cases huw)
    (fun _ _ _ _ _ _ _ hbodyPoly _ huw => by cases huw; exact hbodyPoly)
    (fun callerKind db exits uwBb uOut uSs _ _ _ huBlk _ hbodyPoly _ huw => by
      cases huw; exact .seq true db uwBb uOut (exits.withNormal none) (.stmts true db uwBb uOut uSs (uwKind callerKind) ((exits.withNormal none).withNormal (some uOut)) huBlk rfl) hbodyPoly)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ htgt _ hbrPoly => AstSwitchTarget.toPolyStructuredAux htgt hbrPoly)
    (fun _ _ _ _ _ _ _ hp => by cases hp)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbrPoly hrestPoly p hp => by cases hp with | head => exact hbrPoly | tail _ hp' => exact hrestPoly p hp')
    allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmts h

/-- Specialization of `AstStmtsLower_to_PolyStructuredAux` at `stmtIdx = 0`. -/
theorem AstStmtsLower_at_zero_to_PolyStructuredAux {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {curBb : Nat} {exits : PolyStructuredExits} {stmts : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn expectedKind disabledBrks curBb 0 exits stmts) :
    PolyStructuredAux pf.blocks allowEmpty disabledBrks curBb exits :=
  AstStmtsLower_to_PolyStructuredAux h

/-- Lift a function-level `AstFunLowered` proof into `StructLowering.PolyStructured`. -/
theorem AstFunLowered_to_PolyStructured {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {fd : MiniRust.LLBC.FunDecl} {pf : PolyFunction}
    (h : AstFunLowered krate ptrSize bundle fd pf) : PolyStructured pf.blocks 0 PolyStructuredExits.empty := by
  rcases h.lowered with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstmts⟩
  exact AstStmtsLower_to_PolyStructuredAux hstmts

/-! ### Total Fuel-Bounded Certificate Builder (`buildAstFunCert?`) -/

def buildBoxAdtTmps? (blocks : PolyBlockMap) (curBb stmtIdx opCount : Nat) : Option (List Nat) :=
  match polyBlockDrop? blocks curBb stmtIdx with
  | none => none
  | some (ss, _, _) =>
    let rec extractTmps : Nat → List PolyStatement → Option (List Nat)
      | 0, _ => some []
      | k + 1, .StorageLive t1 :: .Assign (.Local t2) _ :: rest => if t1 == t2 then (extractTmps k rest).map (t1 :: ·) else none
      | _, _ => none
    extractTmps opCount ss

def isTempWrapperBlock (blocks : PolyBlockMap) (userLocals : List Nat) (bb : Nat) : Option Nat :=
  match lookupBlock? blocks bb with
  | some { statements := ds, terminator := .Goto next, .. } => if !ds.isEmpty && allTempStorageDeads userLocals ds then some next else none
  | _ => none

mutual
  /-- Walk `stmts` through `blocks` to discover the `afterBb` target of a `Break` at `depth` (`P2-2`). -/
  def discoverLoopBreakBb? (krate : MiniRust.LLBC.Crate) (blocks : PolyBlockMap) (argCount : Nat)
      (userLocals : List Nat) (curBb stmtIdx depth : Nat) (stmts : List MiniRust.LLBC.Statement) : Nat → Option Nat
    | 0 => none
    | fuel' + 1 =>
      match stmts with
      | [] => none
      | stmt :: rest =>
        match stmt with
        | .Nop => discoverLoopBreakBb? krate blocks argCount userLocals curBb stmtIdx depth rest fuel'
        | .StorageLive loc | .StorageDead loc =>
          let nextIdx := if loc == 0 || loc ≤ argCount then stmtIdx else stmtIdx + 1
          discoverLoopBreakBb? krate blocks argCount userLocals curBb nextIdx depth rest fuel'
        | .PlaceMention _ | .SetDiscriminant _ _ =>
          discoverLoopBreakBb? krate blocks argCount userLocals curBb (stmtIdx + 1) depth rest fuel'
        | .Assign dest rval =>
          match rval with
          | .UnaryOp (.Cast (.Other "BoxDerefTransmute")) _ =>
            discoverLoopBreakBb? krate blocks argCount userLocals curBb (stmtIdx + 1) depth rest fuel'
          | .Aggregate (.Adt _ none none) ops =>
            let nextIdx := if isLoweredBoxTy krate dest.ty then stmtIdx + 3 * ops.length + 1 + (if !tyDefinitelyNoRetag krate dest.ty then 1 else 0)
              else stmtIdx + (if rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty then 2 else 1)
            discoverLoopBreakBb? krate blocks argCount userLocals curBb nextIdx depth rest fuel'
          | _ =>
            let nextIdx := stmtIdx + (if rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty then 2 else 1)
            discoverLoopBreakBb? krate blocks argCount userLocals curBb nextIdx depth rest fuel'
        | .Break d => if d == depth then match polyBlockDrop? blocks curBb stmtIdx with | some ([], .Goto tgt, _) => some tgt | _ => none else none
        | .Continue _ | .Return | .UndefinedBehavior | .UnwindResume | .UnwindTerminate _ | .Panic _ _ | .Unsupported _ => none
        | .Assert _ _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Switch _ [(_, okTgt)] _, .. } =>
            discoverLoopBreakBb? krate blocks argCount userLocals ((isTempWrapperBlock blocks userLocals okTgt).getD okTgt) 0 depth rest fuel'
          | _ => none
        | .Call _ _ _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Call _ _ _ _ (some nw) _, .. } | some { terminator := .CallIndirect _ _ _ _ (some nw) _, .. } =>
            match lookupBlock? blocks nw with
            | some { terminator := .Goto nextOut, .. } => discoverLoopBreakBb? krate blocks argCount userLocals nextOut 0 depth rest fuel'
            | _ => none
          | _ => none
        | .Drop _ _ .Conditional _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Goto nextOut, .. } => discoverLoopBreakBb? krate blocks argCount userLocals nextOut 0 depth rest fuel'
          | _ => none
        | .Drop _ _ .Precise _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Drop _ _ _ nextOut _ _ _ _, .. } => discoverLoopBreakBb? krate blocks argCount userLocals nextOut 0 depth rest fuel'
          | _ => none
        | .Loop innerBody =>
          match polyBlockDrop? blocks curBb stmtIdx with
          | some ([], .Goto hdr, _) =>
            match discoverLoopBreakBb? krate blocks argCount userLocals hdr 0 (depth + 1) innerBody.statements fuel' with
            | some tgt => some tgt
            | none =>
              match discoverLoopBreakBb? krate blocks argCount userLocals hdr 0 0 innerBody.statements fuel' with
              | some afterInner => discoverLoopBreakBb? krate blocks argCount userLocals afterInner 0 depth rest fuel'
              | none => none
          | _ => none
        | .Switch data branches =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Switch _ mCases mFb, .. } =>
            let unwrap (tgtBb : Nat) : Nat := (isTempWrapperBlock blocks userLocals tgtBb).getD tgtBb
            let targets := (data.fallback, unwrap mFb) :: (data.branches.zip mCases).map (fun ((_, idx), (_, tgt)) => (idx, unwrap tgt))
            let fromBranches := targets.findSome? fun (idx, brBb) =>
              match branches[idx]? with
              | some br => discoverLoopBreakBb? krate blocks argCount userLocals brBb 0 depth br.statements fuel'
              | none => none
            match fromBranches with
            | some tgt => some tgt
            | none =>
              match discoverSwitchJoinBb? krate blocks argCount userLocals curBb stmtIdx data branches fuel' with
              | some joinBb => discoverLoopBreakBb? krate blocks argCount userLocals joinBb 0 depth rest fuel'
              | none => none
          | _ => none
  termination_by structural fuel => fuel

  /-- Walk `Switch` branches through `blocks` to discover the `joinBb` target where a branch falls through (`P2-2`). -/
  def discoverSwitchJoinBb? (krate : MiniRust.LLBC.Crate) (blocks : PolyBlockMap) (argCount : Nat)
      (userLocals : List Nat) (curBb _stmtIdx : Nat) (data : MiniRust.LLBC.SwitchData)
      (branches : List MiniRust.LLBC.Block) : Nat → Option Nat
    | 0 => none
    | fuel' + 1 =>
      match lookupBlock? blocks curBb with
      | some { terminator := .Switch _ mCases mFb, .. } =>
        let unwrap (tgtBb : Nat) : Nat := (isTempWrapperBlock blocks userLocals tgtBb).getD tgtBb
        let targets := (data.fallback, unwrap mFb) :: (data.branches.zip mCases).map (fun ((_, idx), (_, tgt)) => (idx, unwrap tgt))
        targets.findSome? fun (idx, brBb) =>
          match branches[idx]? with
          | some br => discoverBranchFallthrough? krate blocks argCount userLocals brBb 0 br.statements fuel'
          | none => none
      | _ => none
  termination_by structural fuel => fuel

  /-- Walk a single `Switch` branch to its end `[]` and read `.Goto joinBb` (`P2-2`). -/
  def discoverBranchFallthrough? (krate : MiniRust.LLBC.Crate) (blocks : PolyBlockMap) (argCount : Nat)
      (userLocals : List Nat) (curBb stmtIdx : Nat) (stmts : List MiniRust.LLBC.Statement) : Nat → Option Nat
    | 0 => none
    | fuel' + 1 =>
      match stmts with
      | [] => match polyBlockDrop? blocks curBb stmtIdx with | some ([], .Goto joinBb, _) => some joinBb | _ => none
      | stmt :: rest =>
        match stmt with
        | .Nop => discoverBranchFallthrough? krate blocks argCount userLocals curBb stmtIdx rest fuel'
        | .StorageLive loc | .StorageDead loc =>
          discoverBranchFallthrough? krate blocks argCount userLocals curBb (if loc == 0 || loc ≤ argCount then stmtIdx else stmtIdx + 1) rest fuel'
        | .PlaceMention _ | .SetDiscriminant _ _ =>
          discoverBranchFallthrough? krate blocks argCount userLocals curBb (stmtIdx + 1) rest fuel'
        | .Assign dest rval =>
          match rval with
          | .UnaryOp (.Cast (.Other "BoxDerefTransmute")) _ =>
            discoverBranchFallthrough? krate blocks argCount userLocals curBb (stmtIdx + 1) rest fuel'
          | .Aggregate (.Adt _ none none) ops =>
            let nextIdx := if isLoweredBoxTy krate dest.ty then stmtIdx + 3 * ops.length + 1 + (if !tyDefinitelyNoRetag krate dest.ty then 1 else 0)
              else stmtIdx + (if rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty then 2 else 1)
            discoverBranchFallthrough? krate blocks argCount userLocals curBb nextIdx rest fuel'
          | _ =>
            let nextIdx := stmtIdx + (if rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty then 2 else 1)
            discoverBranchFallthrough? krate blocks argCount userLocals curBb nextIdx rest fuel'
        | .Break _ | .Continue _ | .Return | .UndefinedBehavior | .UnwindResume
        | .UnwindTerminate _ | .Panic _ _ | .Unsupported _ => none
        | .Assert _ _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Switch _ [(_, okTgt)] _, .. } =>
            discoverBranchFallthrough? krate blocks argCount userLocals ((isTempWrapperBlock blocks userLocals okTgt).getD okTgt) 0 rest fuel'
          | _ => none
        | .Call _ _ _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Call _ _ _ _ (some nw) _, .. } | some { terminator := .CallIndirect _ _ _ _ (some nw) _, .. } =>
            match lookupBlock? blocks nw with
            | some { terminator := .Goto nextOut, .. } => discoverBranchFallthrough? krate blocks argCount userLocals nextOut 0 rest fuel'
            | _ => none
          | _ => none
        | .Drop _ _ .Conditional _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Goto nextOut, .. } => discoverBranchFallthrough? krate blocks argCount userLocals nextOut 0 rest fuel'
          | _ => none
        | .Drop _ _ .Precise _ =>
          match lookupBlock? blocks curBb with
          | some { terminator := .Drop _ _ _ nextOut _ _ _ _, .. } => discoverBranchFallthrough? krate blocks argCount userLocals nextOut 0 rest fuel'
          | _ => none
        | .Loop innerBody =>
          match polyBlockDrop? blocks curBb stmtIdx with
          | some ([], .Goto hdr, _) =>
            match discoverLoopBreakBb? krate blocks argCount userLocals hdr 0 0 innerBody.statements fuel' with
            | some afterBb => discoverBranchFallthrough? krate blocks argCount userLocals afterBb 0 rest fuel'
            | none => none
          | _ => none
        | .Switch data branches =>
          match discoverSwitchJoinBb? krate blocks argCount userLocals curBb stmtIdx data branches fuel' with
          | some innerJoin => discoverBranchFallthrough? krate blocks argCount userLocals innerJoin 0 rest fuel'
          | none => none
  termination_by structural fuel => fuel
end

/-- Total, fuel-bounded `AstBlockCert` synthesizer. -/
def buildAstBlockCert? (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle) (pf : PolyFunction)
    (argCount : Nat) (userLocals : List Nat) (allowEmpty inCleanup canReturn : Bool) (disabledBrks : List Nat)
    (curBb stmtIdx : Nat) (exits : PolyStructuredExits) (stmts : List MiniRust.LLBC.Statement) : Nat → Option AstBlockCert
  | 0 => none
  | fuel' + 1 =>
    match stmts with
    | [] =>
      if allowEmpty && stmtIdx == 0 && exits.normal == some curBb then some .nilEmpty
      else match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto next, _) =>
          if exits.normal == some next then some (.nilGoto next)
          else if !inCleanup && canReturn && exits.ret == some next then some (.nilRetGoto next)
          else none
        | some ([], .Return, _) => if !inCleanup && canReturn then some .nilReturn else none
        | some ([], .ResumeUnwind, _) => if inCleanup then some .nilResumeUnwind else none
        | some ([], .Intrinsic .Abort [] _ none, _) => if inCleanup then some .nilAbort else none
        | _ => none
    | stmt :: rest =>
      match stmt with
      | .Nop => (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb stmtIdx exits rest fuel').map (.step .nop)
      | .StorageLive loc =>
        let skipped := loc == 0 || loc ≤ argCount
        (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (if skipped then stmtIdx else stmtIdx + 1) exits rest fuel').map (.step (.storageLive skipped))
      | .StorageDead loc =>
        let skipped := loc == 0 || loc ≤ argCount
        (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (if skipped then stmtIdx else stmtIdx + 1) exits rest fuel').map (.step (.storageDead skipped))
      | .PlaceMention _ => (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (stmtIdx + 1) exits rest fuel').map (.step .placeMention)
      | .SetDiscriminant _ _ => (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (stmtIdx + 1) exits rest fuel').map (.step .setDiscriminant)
      | .Return => some (.deadTerm .returnStmt)
      | .Break depth => match exits.brk[depth]? with | some tgt => some (.deadTerm (.breakStmt depth tgt)) | none => none
      | .Continue depth => match exits.cont[depth]? with | some tgt => some (.deadTerm (.continueStmt depth tgt)) | none => none
      | .UndefinedBehavior => some (.deadTerm .unreachableStmt)
      | .UnwindResume => some (.deadTerm .unwindResumeStmt)
      | .UnwindTerminate _ => some (.deadTerm .unwindTerminateStmt)
      | .Panic _ _ => some (.deadTerm .panicStmt)
      | .Assign dest rval =>
        match rval with
        | .UnaryOp (.Cast (.Other "BoxDerefTransmute")) _ =>
          (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (stmtIdx + 1) exits rest fuel').map (.step .assignBoxDerefTransmute)
        | .Aggregate (.Adt _ none none) ops =>
          if isLoweredBoxTy krate dest.ty then
            let withRetag := !tyDefinitelyNoRetag krate dest.ty
            let boxLen := 3 * ops.length + 1 + (if withRetag then 1 else 0)
            match buildBoxAdtTmps? pf.blocks curBb stmtIdx ops.length with
            | some tmps => (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (stmtIdx + boxLen) exits rest fuel').map (.step (.assignBoxAdt tmps withRetag))
            | none => none
          else
            let withRetag := rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty
            (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (stmtIdx + (if withRetag then 2 else 1)) exits rest fuel').map (.step (.assignSimple withRetag))
        | _ =>
          let withRetag := rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty
          (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn disabledBrks curBb (stmtIdx + (if withRetag then 2 else 1)) exits rest fuel').map (.step (.assignSimple withRetag))
      | .Assert _ _ =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Switch _ [(_, okTgt)] abortBb, _) =>
          let (hasOkWrap, nextOut) := match isTempWrapperBlock pf.blocks userLocals okTgt with | some gOut => (true, gOut) | none => (false, okTgt)
          (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true inCleanup canReturn disabledBrks nextOut 0 exits rest fuel').map (.step (.assertStmt okTgt abortBb nextOut hasOkWrap))
        | _ => none
      | .Loop body =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Goto headerBb, _) =>
          match discoverLoopBreakBb? krate pf.blocks argCount userLocals headerBb 0 0 body.statements fuel' with
          | some afterBb =>
            match buildAstBlockCert? krate ptrSize bundle pf argCount userLocals false inCleanup false (disabledBrks.map (· + 1)) headerBb 0 (exits.enterLoop afterBb headerBb) body.statements fuel',
              buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true inCleanup canReturn disabledBrks afterBb 0 exits rest fuel' with
            | some bCert, some rCert => some (.step (.loopStmt headerBb (some afterBb) bCert) rCert)
            | _, _ => none
          | none =>
            (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals false inCleanup false (0 :: disabledBrks.map (· + 1)) headerBb 0 ((exits.withNormal none).enterLoop headerBb headerBb) body.statements fuel').map fun bCert => .deadTerm (.loopStmt headerBb none bCert)
        | _ => none
      | .Switch data branches =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Switch _ mCases mFb, _) =>
          let joinBb? := discoverSwitchJoinBb? krate pf.blocks argCount userLocals curBb stmtIdx data branches fuel'
          let brExits := exits.withNormal joinBb?
          let buildTarget (idx tgtBb : Nat) : Option (Nat × Option Nat × AstBlockCert) := do
            let br ← branches[idx]?
            let (branchEntry, wrap?) := match isTempWrapperBlock pf.blocks userLocals tgtBb with | some brEntry => (brEntry, some tgtBb) | none => (tgtBb, none)
            let brCert ← buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true inCleanup false disabledBrks branchEntry 0 brExits br.statements fuel'
            return (branchEntry, wrap?, brCert)
          match (data.branches.zip mCases).mapM (fun ((_, idx), (_, tgtBb)) => buildTarget idx tgtBb), buildTarget data.fallback mFb, joinBb? with
          | some caseCerts, some fbInfo, some joinBb =>
            (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true inCleanup canReturn disabledBrks joinBb 0 exits rest fuel').map (.step (.switchStmt caseCerts fbInfo (some joinBb)))
          | some caseCerts, some fbInfo, none => some (.deadTerm (.switchStmt caseCerts fbInfo none))
          | _, _, _ => none
        | _ => none
      | .Call _ _ onUnwind =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], term, _) =>
          let nextInfo? := match term with | .Call _ _ _ _ (some nw) uw | .CallIndirect _ _ _ _ (some nw) uw => some (nw, uw) | _ => none
          match nextInfo? with
          | none => none
          | some (nextW, uwW?) =>
            match lookupBlock? pf.blocks nextW with
            | some { statements := nextStmts, terminator := .Goto nextOut, .. } =>
              let isPackedDest := match nextStmts with | .Validate (.Local _) false :: .Assign _ (.Load (.Local _)) :: .StorageDead _ :: _ => true | _ => false
              let uwRes? : Option (Option Nat × Option AstBlockCert) :=
                if onUnwind.statements.isEmpty then if uwW?.isNone then some (none, none) else none
                else match uwW? with
                  | none => none
                  | some uwBb =>
                    let uOut := (isTempWrapperBlock pf.blocks userLocals uwBb).getD uwBb
                    (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true true false disabledBrks uOut 0 (exits.withNormal none) onUnwind.statements fuel').map fun uc => (some uOut, some uc)
              match uwRes? with
              | some (uwOut?, uwCert?) =>
                (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true inCleanup canReturn disabledBrks nextOut 0 exits rest fuel').map (.step (.callStmt nextW nextOut uwW? uwOut? isPackedDest uwCert?))
              | none => none
            | _ => none
        | _ => none
      | .Drop _ _ .Conditional _ =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some (.PlaceMention _ :: _, .Goto nextOut, _) =>
          (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true inCleanup canReturn disabledBrks nextOut 0 exits rest fuel').map (.step (.dropConditional nextOut))
        | _ => none
      | .Drop _ _ .Precise onUnwind =>
        match polyBlockDrop? pf.blocks curBb stmtIdx with
        | some ([], .Drop _ _ _ nextOut uwOpt _ _ _, _) =>
          let uwCert? : Option (Option AstBlockCert) :=
            if onUnwind.statements.isEmpty then if uwOpt.isNone then some none else none
            else match uwOpt with
              | none => none
              | some uwBb => (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true true false disabledBrks uwBb 0 (exits.withNormal none) onUnwind.statements fuel').map some
          match uwCert? with
          | some uc? => (buildAstBlockCert? krate ptrSize bundle pf argCount userLocals true inCleanup canReturn disabledBrks nextOut 0 exits rest fuel').map (.step (.dropPrecise nextOut uwOpt uc?))
          | none => none
        | _ => none
      | .Unsupported _ => none

/-- Total, fuel-bounded top-level certificate builder `buildAstFunCert?`. -/
def buildAstFunCert? (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (fd : MiniRust.LLBC.FunDecl) (pf : PolyFunction)
    (fuel : Nat := 1024) : Option AstFunCert := do
  let sb ← fd.body
  let userLocals := sb.locals.map (·.index)
  let bc ← buildAstBlockCert? krate ptrSize bundle pf sb.argCount userLocals
    true false true [] 0 sb.argCount PolyStructuredExits.empty sb.body.statements fuel
  let cert : AstFunCert := { bodyCert := bc, fuel := 2 * fuel + 4 }
  if checkAstFunLowers krate ptrSize bundle fd pf cert then
    return cert
  else
    none

end PolyStructuredBridge

/-! ## Section 4: Kernel-Verified Unit Tests -/

section UnitTests

private def emptyGA : MiniRust.LLBC.GenericArgs := { types := [], constGenerics := [], traitRefs := [] }
private def u64LLBCTy : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
private def boolLLBCTy : MiniRust.LLBC.Ty := .Scalar .Bool
private def unitLLBCTy : MiniRust.LLBC.Ty := .Adt { id := 0, generics := emptyGA, builtin := some (.Tuple 0) }
private def u64IntType : IntType := { signed := .Unsigned, size := ⟨8⟩ }
private def u8IntType : IntType := { signed := .Unsigned, size := ⟨1⟩ }
private def mkLocalPlace (id : Nat) (ty : MiniRust.LLBC.Ty) : MiniRust.LLBC.Place := { kind := .Local id, ty }
private def mkFun (id : Nat) (name : String) (locals : List (Nat × PolyTyId)) (args : List Nat) (blocks : PolyBlockMap) : PolyFunction :=
  { id, name, safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0,
    locals, args, ret := 0, callingConvention := .Rust, implicitWrites := true, start := 0, blocks }
private def mkB (statements : List PolyStatement) (terminator : PolyTerminator) (kind : BbKind := .Regular) : PolyBasicBlock :=
  { statements, terminator, kind }

private def testGcdCrate : MiniRust.LLBC.Crate :=
  { crateName := "test_gcd", targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }],
    typeDecls := #[some { id := 0, itemMeta := { name := "()", shortName := "()", isBuiltinTuple := true },
                          generics := {}, kind := .Struct [], layouts := [], monoLayouts := [] }],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def testGcdBundle : PolyBundle :=
  { crateName := "test_gcd", targetTriple := "x86_64-unknown-linux-gnu", targetPtrBytes := 8,
    polyTypes := #[.Int u64IntType, .Bool, .Int u8IntType, .Adt 0 [] [] []],
    monoTypes := #[], traitRefs := #[], oracle := { entries := [] }, adts := #[],
    traits := #[], traitImpls := #[], globals := #[], functions := #[], startFn := none }

/-- Function shaped identically to Charon `0.1.340` `gcd(mut a: u64, mut b: u64) -> u64`. -/
private def testGcdFunDecl : MiniRust.LLBC.FunDecl :=
  { id := 0, itemMeta := { name := "gcd", shortName := "gcd", isLocal := true }, generics := {},
    signature := { inputs := [u64LLBCTy, u64LLBCTy], output := u64LLBCTy },
    body := some {
      argCount := 2,
      locals := [{ index := 0, ty := u64LLBCTy }, { index := 1, name := some "a", ty := u64LLBCTy },
                 { index := 2, name := some "b", ty := u64LLBCTy }, { index := 3, ty := boolLLBCTy },
                 { index := 4, ty := u64LLBCTy }, { index := 5, ty := boolLLBCTy }],
      body := { statements := [
        .StorageLive 3, .StorageLive 4,
        .Loop { statements := [
          .StorageLive 0,
          .Assign (mkLocalPlace 3 boolLLBCTy) (.BinaryOp .Ne (.Copy (mkLocalPlace 2 u64LLBCTy)) (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := u64LLBCTy })),
          .Switch { scrutinee := .Move (mkLocalPlace 3 boolLLBCTy), branches := [({ kind := .Bool false, ty := boolLLBCTy }, 1)], fallback := 0 }
            [ { statements := [
                  .StorageLive 5,
                  .Assign (mkLocalPlace 5 boolLLBCTy) (.BinaryOp .Ne (.Copy (mkLocalPlace 2 u64LLBCTy)) (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := u64LLBCTy })),
                  .Assert { cond := .Move (mkLocalPlace 5 boolLLBCTy), expected := true } { statements := [] },
                  .StorageDead 5,
                  .Assign (mkLocalPlace 4 u64LLBCTy) (.BinaryOp (.Rem .UB) (.Copy (mkLocalPlace 1 u64LLBCTy)) (.Copy (mkLocalPlace 2 u64LLBCTy))),
                  .Assign (mkLocalPlace 1 u64LLBCTy) (.Use (.Copy (mkLocalPlace 2 u64LLBCTy))),
                  .Assign (mkLocalPlace 2 u64LLBCTy) (.Use (.Move (mkLocalPlace 4 u64LLBCTy))),
                  .Continue 0 ] },
              { statements := [.Break 0] } ] ] },
        .Assign (mkLocalPlace 0 u64LLBCTy) (.Use (.Copy (mkLocalPlace 1 u64LLBCTy))),
        .StorageDead 4, .StorageDead 3, .Return ] } } }

private def testGcdPolyFun : PolyFunction := mkFun 0 "gcd" [(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (5, 1)] [1, 2]
  [ (0, mkB [.Validate (.Local 1) true, .Validate (.Local 2) true, .StorageLive 3, .StorageLive 4] (.Goto 1)),
    (1, mkB [.Assign (.Local 3) (.BinOp (.Rel .Ne) (.Load (.Local 2)) (.Constant (.Int 0 u64IntType) 0))]
            (.Switch (.UnOp (.Cast (.Transmute 2)) (.Load (.Local 3))) [(0, 3)] 2)),
    (2, mkB [.StorageLive 5, .Assign (.Local 5) (.BinOp (.Rel .Ne) (.Load (.Local 2)) (.Constant (.Int 0 u64IntType) 0))]
            (.Switch (.UnOp (.Cast (.Transmute 2)) (.Load (.Local 5))) [(1, 4)] 5)),
    (3, mkB [] (.Goto 6)),
    (4, mkB [.StorageDead 5, .Assign (.Local 4) (.BinOp (.Int .Rem) (.Load (.Local 1)) (.Load (.Local 2))),
             .Assign (.Local 1) (.Load (.Local 2)), .Assign (.Local 2) (.Load (.Local 4))] (.Goto 1)),
    (5, mkB [] (.Intrinsic .Abort [] (.Local 0) none)),
    (6, mkB [.Assign (.Local 0) (.Load (.Local 1)), .StorageDead 4, .StorageDead 3] .Return) ]

private def testCallMainFunDecl : MiniRust.LLBC.FunDecl :=
  { id := 1, itemMeta := { name := "main", shortName := "main", isLocal := true }, generics := {},
    signature := { inputs := [], output := unitLLBCTy },
    body := some {
      argCount := 0, locals := [{ index := 0, ty := unitLLBCTy }, { index := 1, ty := u64LLBCTy }],
      body := { statements := [
        .StorageLive 1,
        .Call { func := .Regular { kind := .Fun 0, generics := emptyGA },
                args := [.Const { kind := .Integer { ty := .Unsigned .U64, value := 48 }, ty := u64LLBCTy },
                         .Const { kind := .Integer { ty := .Unsigned .U64, value := 18 }, ty := u64LLBCTy }] }
          (mkLocalPlace 1 u64LLBCTy) { statements := [.UndefinedBehavior] },
        .StorageDead 1,
        .Assign (mkLocalPlace 0 unitLLBCTy) (.Aggregate (.Adt { id := 0, generics := emptyGA, builtin := some (.Tuple 0) } none none) []),
        .Return ] } } }

private def testCallMainPolyFun : PolyFunction := mkFun 1 "main" [(0, 3), (1, 0)] []
  [ (0, mkB [.StorageLive 1] (.Call (.Fun { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }) .Rust
          [.ByValue (.Constant (.Int 48 u64IntType) 0), .ByValue (.Constant (.Int 18 u64IntType) 0)] (.Local 1) (some 1) (some 2))),
    (1, mkB [.Validate (.Local 1) false] (.Goto 3)),
    (2, mkB [] .Unreachable .Cleanup),
    (3, mkB [.StorageDead 1, .Assign (.Local 0) (.Tuple [] 3)] .Return) ]

theorem testGcd_cert_valid :
    (match buildAstFunCert? testGcdCrate 8 testGcdBundle testGcdFunDecl testGcdPolyFun 12 with
     | some c => checkAstFunLowers testGcdCrate 8 testGcdBundle testGcdFunDecl testGcdPolyFun c | none => false) = true := by decide

theorem testGcd_astLowered : AstFunLowered testGcdCrate 8 testGcdBundle testGcdFunDecl testGcdPolyFun :=
  match h : buildAstFunCert? testGcdCrate 8 testGcdBundle testGcdFunDecl testGcdPolyFun 12 with
  | some c => checkAstFunLowers_sound (by have := testGcd_cert_valid; rw [h] at this; exact this)
  | none => by have := testGcd_cert_valid; rw [h] at this; cases this

theorem testGcd_polyStructured : PolyStructured testGcdPolyFun.blocks 0 PolyStructuredExits.empty :=
  AstFunLowered_to_PolyStructured testGcd_astLowered

theorem testCallMain_cert_valid :
    (match buildAstFunCert? testGcdCrate 8 testGcdBundle testCallMainFunDecl testCallMainPolyFun 12 with
     | some c => checkAstFunLowers testGcdCrate 8 testGcdBundle testCallMainFunDecl testCallMainPolyFun c | none => false) = true := by decide

theorem testCallMain_polyStructured : PolyStructured testCallMainPolyFun.blocks 0 PolyStructuredExits.empty := by
  have hv := testCallMain_cert_valid
  cases hc : buildAstFunCert? testGcdCrate 8 testGcdBundle testCallMainFunDecl testCallMainPolyFun 12 with
  | none => rw [hc] at hv; cases hv
  | some c => rw [hc] at hv; exact AstFunLowered_to_PolyStructured (checkAstFunLowers_sound hv)

/-- Negative control: mismatched binary operation (`Add` vs `Rem`) is rejected. -/
private def evilGcdPolyFun : PolyFunction :=
  { testGcdPolyFun with blocks := testGcdPolyFun.blocks.map fun (bid, blk) =>
      if bid == 4 then (bid, { blk with statements :=
        [.StorageDead 5, .Assign (.Local 4) (.BinOp (.Int .Add) (.Load (.Local 1)) (.Load (.Local 2))),
         .Assign (.Local 1) (.Load (.Local 2)), .Assign (.Local 2) (.Load (.Local 4))] }) else (bid, blk) }

example : buildAstFunCert? testGcdCrate 8 testGcdBundle testGcdFunDecl evilGcdPolyFun 12 = none := by decide

private def boxU64LLBCTy : MiniRust.LLBC.Ty := .Adt { id := 1, generics := { types := [u64LLBCTy], constGenerics := [], traitRefs := [] }, builtin := some .Box }
private def rawU64LLBCTy : MiniRust.LLBC.Ty := .RawPtr u64LLBCTy .Mut
private def dynTraitLLBCTy : MiniRust.LLBC.Ty := .DynTrait (some 0) [] [] []
private def rawDynLLBCTy : MiniRust.LLBC.Ty := .RawPtr dynTraitLLBCTy .Mut
private def ptrMetaDynLLBCTy : MiniRust.LLBC.Ty := .PtrMetadata dynTraitLLBCTy
private def fnPtrLLBCTy : MiniRust.LLBC.Ty := .FnPtr "Rust" none false

private def testPatternsBundle : PolyBundle :=
  { testGcdBundle with polyTypes := #[
    .Int u64IntType, .Bool, .Int u8IntType, .Adt 0 [] [] [], .Box 0 none, .RawPtr 0,
    .DynTrait 0 [] false false [], .RawPtr 6, .PtrMetadata 6, .VTablePtr 0, .FnPtr] }

private def testPatternsFunDecl : MiniRust.LLBC.FunDecl :=
  { id := 2, itemMeta := { name := "patterns", shortName := "patterns", isLocal := true }, generics := {},
    signature := { inputs := [boxU64LLBCTy, fnPtrLLBCTy], output := unitLLBCTy },
    body := some {
      argCount := 2,
      locals := [{ index := 0, ty := unitLLBCTy }, { index := 1, ty := boxU64LLBCTy }, { index := 2, ty := fnPtrLLBCTy },
                 { index := 3, ty := rawU64LLBCTy }, { index := 4, ty := rawDynLLBCTy }, { index := 5, ty := ptrMetaDynLLBCTy },
                 { index := 6, ty := unitLLBCTy }],
      body := { statements := [
        .Assign (mkLocalPlace 3 rawU64LLBCTy) (.UnaryOp (.Cast (.Other "BoxDerefTransmute"))
          (.Move { kind := .Projection (mkLocalPlace 1 boxU64LLBCTy) (.Field none 0), ty := rawU64LLBCTy })),
        .Assign (mkLocalPlace 4 rawDynLLBCTy) (.UnaryOp (.Cast (.Unsize rawDynLLBCTy (.VTable { kind := .TraitImpl { id := 0, generics := emptyGA }, traitDeclId := 0, traitGenerics := emptyGA } { kind := .RefGlobal 0 emptyGA, ty := boolLLBCTy }) [])) (.Copy (mkLocalPlace 3 rawU64LLBCTy))),
        .Assign (mkLocalPlace 5 ptrMetaDynLLBCTy) (.Use (.Copy { kind := .Projection (mkLocalPlace 4 rawDynLLBCTy) .PtrMetadata, ty := ptrMetaDynLLBCTy }) false),
        .Call { func := .Move (mkLocalPlace 2 fnPtrLLBCTy), args := [] } (mkLocalPlace 6 unitLLBCTy) { statements := [] },
        .Drop (mkLocalPlace 1 boxU64LLBCTy) { kind := .Fun 0, generics := emptyGA } .Precise { statements := [] },
        .Assign (mkLocalPlace 0 unitLLBCTy) (.Aggregate (.Adt { id := 0, generics := emptyGA, builtin := some (.Tuple 0) } none none) []),
        .Return ] } } }

private def testPatternsPolyFun : PolyFunction := mkFun 2 "patterns" [(0, 3), (1, 4), (2, 10), (3, 5), (4, 7), (5, 8), (6, 3)] [1, 2]
  [ (0, mkB [.Validate (.Local 1) true, .Validate (.Local 2) true, .Assign (.Local 3) (.UnOp (.Cast (.Transmute 5)) (.Load (.Local 1))),
             .Assign (.Local 4) (.BinOp (.ConstructWidePointer 7 false) (.UnOp .GetThinPointer (.Load (.Local 3))) (.Constant (.VTablePtr 0 0 [] [] []) 9)),
             .Assign (.Local 5) (.UnOp (.GetUserMetadata 8) (.Load (.Local 4)))]
            (.CallIndirect (.Load (.Local 2)) .Rust [] (.Local 6) (some 1) none)),
    (1, mkB [.Validate (.Local 6) false] (.Goto 2)),
    (2, mkB [] (.Drop (.Local 1) 4 (.Fun { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }) 3 none none none [])),
    (3, mkB [.Assign (.Local 0) (.Tuple [] 3)] .Return) ]

theorem testPatterns_cert_valid :
    (match buildAstFunCert? testGcdCrate 8 testPatternsBundle testPatternsFunDecl testPatternsPolyFun 12 with
     | some c => checkAstFunLowers testGcdCrate 8 testPatternsBundle testPatternsFunDecl testPatternsPolyFun c | none => false) = true := by decide

theorem testPatterns_polyStructured : PolyStructured testPatternsPolyFun.blocks 0 PolyStructuredExits.empty := by
  have hv := testPatterns_cert_valid
  cases hc : buildAstFunCert? testGcdCrate 8 testPatternsBundle testPatternsFunDecl testPatternsPolyFun 12 with
  | none => rw [hc] at hv; cases hv
  | some c => rw [hc] at hv; exact AstFunLowered_to_PolyStructured (checkAstFunLowers_sound hv)

/-- Positive test (`P1-1`, `P1-2`): enum `Switch` lowering with `.GetDiscriminant mp none`. -/
private def optU64LLBCTy : MiniRust.LLBC.Ty := .Adt { id := 1, generics := emptyGA }

private def testEnumSwitchCrate : MiniRust.LLBC.Crate :=
  { crateName := "test_enum_switch", targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }],
    typeDecls := #[
      some { id := 0, itemMeta := { name := "()", shortName := "()", isBuiltinTuple := true }, generics := {}, kind := .Struct [], layouts := [], monoLayouts := [] },
      some { id := 1, itemMeta := { name := "OptU64", shortName := "OptU64" }, generics := {}, layouts := [], monoLayouts := [],
             kind := .Enum [{ name := "None", fields := [], discriminant := { ty := .Unsigned .U8, value := 0 } },
                            { name := "Some", fields := [{ name := "v", ty := u64LLBCTy }], discriminant := { ty := .Unsigned .U8, value := 1 } }] } ],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def testEnumSwitchBundle : PolyBundle :=
  { testGcdBundle with polyTypes := #[.Int u64IntType, .Bool, .Int u8IntType, .Adt 0 [] [] [], .Adt 1 [] [] []] }

private def testEnumSwitchFunDecl : MiniRust.LLBC.FunDecl :=
  { id := 3, itemMeta := { name := "unwrap_or_zero", shortName := "unwrap_or_zero", isLocal := true }, generics := {},
    signature := { inputs := [optU64LLBCTy], output := u64LLBCTy },
    body := some {
      argCount := 1, locals := [{ index := 0, ty := u64LLBCTy }, { index := 1, ty := optU64LLBCTy }],
      body := { statements := [
        .Switch { scrutinee := .Copy (mkLocalPlace 1 optU64LLBCTy),
                  branches := [({ kind := .Integer { ty := .Unsigned .U8, value := 0 }, ty := .Scalar (.Integer (.Unsigned .U8)) }, 0)], fallback := 1 }
          [ { statements := [.Assign (mkLocalPlace 0 u64LLBCTy) (.Use (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := u64LLBCTy }) false)] },
            { statements := [.Assign (mkLocalPlace 0 u64LLBCTy) (.Use (.Copy { kind := .Projection (mkLocalPlace 1 optU64LLBCTy) (.Field (some 1) 0), ty := u64LLBCTy }) false)] } ],
        .Return ] } } }

private def testEnumSwitchPolyFun : PolyFunction := mkFun 3 "unwrap_or_zero" [(0, 0), (1, 4)] [1]
  [ (0, mkB [.Validate (.Local 1) true] (.Switch (.GetDiscriminant (.Local 1) none) [(0, 1)] 2)),
    (1, mkB [.Assign (.Local 0) (.Constant (.Int 0 u64IntType) 0)] (.Goto 3)),
    (2, mkB [.Assign (.Local 0) (.Load (.Field (.Downcast (.Local 1) 1 1) 0))] (.Goto 3)),
    (3, mkB [] .Return) ]

theorem testEnumSwitch_cert_valid :
    (match buildAstFunCert? testEnumSwitchCrate 8 testEnumSwitchBundle testEnumSwitchFunDecl testEnumSwitchPolyFun 12 with
     | some c => checkAstFunLowers testEnumSwitchCrate 8 testEnumSwitchBundle testEnumSwitchFunDecl testEnumSwitchPolyFun c | none => false) = true := by decide

theorem testEnumSwitch_polyStructured : PolyStructured testEnumSwitchPolyFun.blocks 0 PolyStructuredExits.empty := by
  have hv := testEnumSwitch_cert_valid
  cases hc : buildAstFunCert? testEnumSwitchCrate 8 testEnumSwitchBundle testEnumSwitchFunDecl testEnumSwitchPolyFun 12 with
  | none => rw [hc] at hv; cases hv
  | some c => rw [hc] at hv; exact AstFunLowered_to_PolyStructured (checkAstFunLowers_sound hv)

/-- Positive test (`P0-3`): `Box` ADT aggregate assignment with synth-temp locals and retag. -/
private def testBoxAdtFunDecl : MiniRust.LLBC.FunDecl :=
  { id := 4, itemMeta := { name := "mk_box", shortName := "mk_box", isLocal := true }, generics := {},
    signature := { inputs := [rawU64LLBCTy], output := boxU64LLBCTy },
    body := some {
      argCount := 1, locals := [{ index := 0, ty := boxU64LLBCTy }, { index := 1, ty := rawU64LLBCTy }],
      body := { statements := [
        .Assign (mkLocalPlace 0 boxU64LLBCTy)
          (.Aggregate (.Adt { id := 1, generics := { types := [u64LLBCTy], constGenerics := [], traitRefs := [] }, builtin := some .Box } none none)
            [.Move (mkLocalPlace 1 rawU64LLBCTy), .Const { kind := .Adt none [], ty := unitLLBCTy }]),
        .Return ] } } }

private def testBoxAdtPolyFun : PolyFunction := mkFun 4 "mk_box" [(0, 4), (1, 5), (2, 5), (3, 3)] [1]
  [ (0, mkB [.Validate (.Local 1) true, .StorageLive 2, .Assign (.Local 2) (.Load (.Local 1)),
             .StorageLive 3, .Assign (.Local 3) (.Tuple [] 3),
             .Assign (.Local 0) (.UnOp (.Cast (.Transmute 4)) (.Load (.Local 2))),
             .StorageDead 2, .StorageDead 3, .Validate (.Local 0) false] .Return) ]

theorem testBoxAdt_cert_valid :
    (match buildAstFunCert? testGcdCrate 8 testPatternsBundle testBoxAdtFunDecl testBoxAdtPolyFun 12 with
     | some c => checkAstFunLowers testGcdCrate 8 testPatternsBundle testBoxAdtFunDecl testBoxAdtPolyFun c | none => false) = true := by decide

theorem testBoxAdt_polyStructured : PolyStructured testBoxAdtPolyFun.blocks 0 PolyStructuredExits.empty := by
  have hv := testBoxAdt_cert_valid
  cases hc : buildAstFunCert? testGcdCrate 8 testPatternsBundle testBoxAdtFunDecl testBoxAdtPolyFun 12 with
  | none => rw [hc] at hv; cases hv
  | some c => rw [hc] at hv; exact AstFunLowered_to_PolyStructured (checkAstFunLowers_sound hv)

/-- Negative control (`P0-1`): trailing unconstrained statement before `.Switch` is rejected. -/
private def evilTrailingSwitchPolyFun : PolyFunction :=
  { testGcdPolyFun with blocks := testGcdPolyFun.blocks.map fun (bid, blk) =>
      if bid == 1 then (bid, { blk with statements := blk.statements ++ [.Assign (.Local 1) (.Constant (.Int 99 u64IntType) 0)] })
      else (bid, blk) }

example : buildAstFunCert? testGcdCrate 8 testGcdBundle testGcdFunDecl evilTrailingSwitchPolyFun 12 = none := by decide

/-- Negative control (`P0-5`): empty branch inside diverging `Switch` falling through to `.Return` is rejected. -/
private def evilDivSwitchFunDecl : MiniRust.LLBC.FunDecl :=
  { id := 5, itemMeta := { name := "div_switch", shortName := "div_switch", isLocal := true }, generics := {},
    signature := { inputs := [boolLLBCTy], output := u64LLBCTy },
    body := some {
      argCount := 1,
      locals := [{ index := 0, ty := u64LLBCTy }, { index := 1, ty := boolLLBCTy }],
      body := { statements := [.Switch { scrutinee := .Move (mkLocalPlace 1 boolLLBCTy), branches := [({ kind := .Bool true, ty := boolLLBCTy }, 0)], fallback := 1 } [{ statements := [.Return] }, { statements := [] }]] }
    } }

private def evilDivSwitchPolyFun : PolyFunction := mkFun 5 "div_switch" [(0, 0), (1, 1)] [1]
  [ (0, mkB [.Validate (.Local 1) true] (.Switch (.UnOp (.Cast (.Transmute 2)) (.Load (.Local 1))) [(1, 1)] 2)),
    (1, mkB [] .Return), (2, mkB [] .Return) ]

example : checkAstFunLowers testGcdCrate 8 testGcdBundle evilDivSwitchFunDecl evilDivSwitchPolyFun
    { bodyCert := .deadTerm (.switchStmt [(1, none, .deadTerm .returnStmt)] (2, none, .nilReturn) none), fuel := 12 } = false := by decide

/-- Negative control (`P0-6`): mismatched `pf.locals` type for a user local is rejected. -/
private def evilBadLocalTyPolyFun : PolyFunction :=
  { testGcdPolyFun with locals := [(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (5, 1)] }

example : buildAstFunCert? testGcdCrate 8 testGcdBundle testGcdFunDecl evilBadLocalTyPolyFun 12 = none := by decide

end UnitTests

end LLBC
