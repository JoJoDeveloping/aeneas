import LLBC.Syntax
import PolyMiniRust.Syntax

/-!
# Structured LLBC → Poly CFG Lowering Specification & Translation Validator

Pure (Iris-free) Layer-2 relational specification and decidable translation-validation
checker connecting structured `MiniRust.LLBC` functions (`FunDecl` / `Block` / `Statement`)
to lowered `MiniRust.Poly.PolyFunction` basic-block CFGs.

## Architecture

1. **Section 1 (`PolyStructuredExits` & CFG Lookup)**: Exit targets in `PolyFunction`'s
   `Nat` block-ID space, mirroring `MiniRust.Iris.StructuredExits`, together with `List`-based
   `PolyBlockMap` lookup helpers and lemmas.
2. **Section 2 (`PolyStructured`)**: Inductive structured CFG region decomposition directly over
   `PolyBlockMap`, independent of `LLBC` ASTs.
3. **Section 3 (`LoweringOracle`, `LowersToStmtList`, `LowersToBlock`, `LowersToFun`)**:
   Pure relational lowering specification from `MiniRust.LLBC` to `PolyFunction`, decoupled from
   `PolyTyId` interning via `LoweringOracle`, with soundness proofs `*.toPolyStructured`.
4. **Section 4 (`checkPolyStructured`, `checkLowersToBlock`, `checkLowersToFun`)**:
   Total, kernel-reducible translation validators and their kernel-checked soundness theorems
   (`checkPolyStructured_sound`, `checkLowersToBlock_sound`, `checkLowersToFun_sound`).
5. **Section 5**: Unit tests verified by `decide`.
-/

namespace LLBC

open MiniRust.Poly
open MiniRust (CallingConvention BbKind BbName)

abbrev LLBCStmt := MiniRust.LLBC.Statement
abbrev LLBCBlock := MiniRust.LLBC.Block
abbrev LLBCFunDecl := MiniRust.LLBC.FunDecl
abbrev LLBCPlace := MiniRust.LLBC.Place
abbrev LLBCCall := MiniRust.LLBC.Call
abbrev LLBCDropKind := MiniRust.LLBC.DropKind
abbrev LLBCAssertData := MiniRust.LLBC.AssertData
abbrev LLBCSwitchData := MiniRust.LLBC.SwitchData
abbrev LLBCFnPtr := MiniRust.LLBC.FnPtr
abbrev LLBCLocal := MiniRust.LLBC.LocalDecl

/-! ## Section 1: `PolyStructuredExits` & CFG Block Lookup Helpers -/

/-- Convert a `Nat` block ID from `PolyFunction` into a `MiniRust.BbName`,
    matching `MiniRust.Poly.mkName`. -/
@[reducible] def bbNameOfNat (n : Nat) : BbName :=
  ⟨⟨UInt32.ofNat n⟩⟩

/-- Exit block IDs (in `PolyFunction`'s `Nat` block-ID space) for a structured LLBC region,
    mirroring `MiniRust.Iris.StructuredExits`. -/
structure PolyStructuredExits where
  normal : Option Nat
  ret    : Option Nat
  abort  : Option Nat
  brk    : List Nat
  cont   : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Alias for `PolyStructuredExits` matching Layer-2 naming. -/
abbrev StructuredTargets := PolyStructuredExits

/-- Empty exit targets (used at top-level function entry). -/
@[reducible] def PolyStructuredExits.empty : PolyStructuredExits :=
  { normal := none, ret := none, abort := none, brk := [], cont := [] }

/-- Map the `normal` exit target to `MiniRust.BbName`. -/
@[reducible] def PolyStructuredExits.normalBb? (ex : PolyStructuredExits) : Option BbName :=
  ex.normal.map bbNameOfNat

/-- Map the `ret` exit target to `MiniRust.BbName`. -/
@[reducible] def PolyStructuredExits.retBb? (ex : PolyStructuredExits) : Option BbName :=
  ex.ret.map bbNameOfNat

/-- Map the `abort` exit target to `MiniRust.BbName`. -/
@[reducible] def PolyStructuredExits.abortBb? (ex : PolyStructuredExits) : Option BbName :=
  ex.abort.map bbNameOfNat

/-- Map the `brk` exit stack to `List MiniRust.BbName`. -/
@[reducible] def PolyStructuredExits.brkBbs (ex : PolyStructuredExits) : List BbName :=
  ex.brk.map bbNameOfNat

/-- Map the `cont` exit stack to `List MiniRust.BbName`. -/
@[reducible] def PolyStructuredExits.contBbs (ex : PolyStructuredExits) : List BbName :=
  ex.cont.map bbNameOfNat

/-- Replace the `normal` exit target. -/
@[reducible] def PolyStructuredExits.withNormal (ex : PolyStructuredExits)
    (bb : Option Nat) : PolyStructuredExits :=
  { ex with normal := bb }

/-- Enter a loop body with break target `brkBb` and continue/header target `contBb`. -/
@[reducible] def PolyStructuredExits.enterLoop (ex : PolyStructuredExits)
    (brkBb contBb : Nat) : PolyStructuredExits :=
  { ex with
    normal := some contBb
    brk := brkBb :: ex.brk
    cont := contBb :: ex.cont }

/-- Association-list CFG block map for `PolyFunction`. -/
abbrev PolyBlockMap := List (Nat × PolyBasicBlock)

/-- Look up a basic block by its `Nat` block ID in a `PolyBlockMap`. -/
def lookupBlock? (blocks : PolyBlockMap) (id : Nat) : Option PolyBasicBlock :=
  (blocks.find? (fun p => p.1 == id)).map Prod.snd

@[simp] theorem lookupBlock?_nil (id : Nat) :
    lookupBlock? [] id = none := rfl

theorem lookupBlock?_cons_eq {id : Nat} {blk : PolyBasicBlock} {rest : PolyBlockMap} :
    lookupBlock? ((id, blk) :: rest) id = some blk := by
  simp [lookupBlock?, List.find?]

theorem lookupBlock?_cons_ne {id k : Nat} {blk : PolyBasicBlock} {rest : PolyBlockMap}
    (hne : k ≠ id) :
    lookupBlock? ((k, blk) :: rest) id = lookupBlock? rest id := by
  have hb : (k == id) = false := beq_false_of_ne hne
  simp [lookupBlock?, List.find?, hb]

theorem lookupBlock?_some_mem {blocks : PolyBlockMap} {id : Nat} {blk : PolyBasicBlock}
    (h : lookupBlock? blocks id = some blk) :
    (id, blk) ∈ blocks := by
  induction blocks with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩
    by_cases hkid : k == id
    · have heq : k = id := beq_iff_eq.mp hkid
      subst heq
      rw [lookupBlock?_cons_eq] at h
      cases h
      exact List.Mem.head _
    · have hne : k ≠ id := fun heq => hkid (beq_iff_eq.mpr heq)
      rw [lookupBlock?_cons_ne hne] at h
      exact List.Mem.tail _ (ih h)

/-- Computable duplicate-free check on `List Nat` for kernel-reducible validation. -/
def natListNodup : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && natListNodup xs

theorem natListNodup_sound : ∀ {xs : List Nat}, natListNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [natListNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hmem
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [hc] at h
      cases h.1
    exact List.nodup_cons.mpr ⟨hnot, natListNodup_sound h.2⟩

/-- Check that all block IDs in `blocks` fit in `UInt32` (`< UInt32.size`) and are pairwise distinct. -/
def blockIdsValid (blocks : PolyBlockMap) : Bool :=
  (blocks.all fun p => Nat.blt p.1 UInt32.size) && natListNodup (blocks.map Prod.fst)

theorem blockIdsValid_sound {blocks : PolyBlockMap} (h : blockIdsValid blocks = true) :
    (∀ p ∈ blocks, p.1 < UInt32.size) ∧ (blocks.map Prod.fst).Nodup := by
  simp only [blockIdsValid, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  exact ⟨h.1, natListNodup_sound h.2⟩

mutual
  /-- Collect all `Nat` local IDs occurring in a `PolyPlaceExpr`. -/
  def polyPlaceLocalIds : PolyPlaceExpr → List Nat
    | .Local id => [id]
    | .Global _ _ _ => []
    | .Deref operand _ => polyExprLocalIds operand
    | .Field root _ => polyPlaceLocalIds root
    | .Index root idx => polyPlaceLocalIds root ++ polyExprLocalIds idx
    | .Downcast root _ _ => polyPlaceLocalIds root

  /-- Collect all `Nat` local IDs occurring in a `PolyValueExpr`. -/
  def polyExprLocalIds : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .Tuple elems _ => polyExprListLocalIds elems
    | .Repeat val _ _ => polyExprLocalIds val
    | .Union _ expr _ => polyExprLocalIds expr
    | .Variant _ _ data _ => polyExprLocalIds data
    | .GetDiscriminant place _ | .Load place | .AddrOf place _ => polyPlaceLocalIds place
    | .UnOp _ operand => polyExprLocalIds operand
    | .BinOp _ left right => polyExprLocalIds left ++ polyExprLocalIds right

  /-- Collect all `Nat` local IDs occurring in a list of `PolyValueExpr`s. -/
  def polyExprListLocalIds : List PolyValueExpr → List Nat
    | [] => []
    | e :: rest => polyExprLocalIds e ++ polyExprListLocalIds rest
end

/-- Collect all `Nat` local IDs occurring in a `PolyArgumentExpr`. -/
def polyArgLocalIds : PolyArgumentExpr → List Nat
  | .ByValue val => polyExprLocalIds val
  | .InPlace place => polyPlaceLocalIds place

/-- Collect all `Nat` local IDs occurring in a list of `PolyArgumentExpr`s. -/
def polyArgListLocalIds : List PolyArgumentExpr → List Nat
  | [] => []
  | a :: rest => polyArgLocalIds a ++ polyArgListLocalIds rest

/-- Collect all `Nat` local IDs occurring in a `PolyStatement`
    (including `.StorageLive` and `.StorageDead`). -/
def polyStmtLocalIds : PolyStatement → List Nat
  | .Assign dest src => polyPlaceLocalIds dest ++ polyExprLocalIds src
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p => polyPlaceLocalIds p
  | .StorageLive loc | .StorageDead loc => [loc]

/-- Collect all `Nat` local IDs occurring in a list of `PolyStatement`s. -/
def polyStmtListLocalIds : List PolyStatement → List Nat
  | [] => []
  | s :: rest => polyStmtLocalIds s ++ polyStmtListLocalIds rest

/-- Collect all `Nat` local IDs occurring in a `PolyTerminator`. -/
def polyTermLocalIds : PolyTerminator → List Nat
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => []
  | .Switch scrut _ _ => polyExprLocalIds scrut
  | .Intrinsic _ args ret _ => polyExprListLocalIds args ++ polyPlaceLocalIds ret
  | .Call _ _ args ret _ _ => polyArgListLocalIds args ++ polyPlaceLocalIds ret
  | .CallIndirect fnVal _ args ret _ _ =>
    polyExprLocalIds fnVal ++ polyArgListLocalIds args ++ polyPlaceLocalIds ret
  | .StartUnwind payload _ => polyExprLocalIds payload

/-- Collect all `Nat` local IDs occurring anywhere in a `PolyBlockMap`. -/
def polyBlocksLocalIds : PolyBlockMap → List Nat
  | [] => []
  | (_, blk) :: rest =>
    polyStmtListLocalIds blk.statements ++ polyTermLocalIds blk.terminator ++ polyBlocksLocalIds rest

/-- Check that all declared local IDs fit in `UInt32` (`< UInt32.size`) and are pairwise
    distinct, and all local IDs referenced in `blocks` fit in `UInt32` (`< UInt32.size`). -/
def localIdsValid (locals : List (Nat × PolyTyId)) (blocks : PolyBlockMap) : Bool :=
  (locals.all fun p => Nat.blt p.1 UInt32.size) &&
  natListNodup (locals.map Prod.fst) &&
  ((polyBlocksLocalIds blocks).all fun lid => Nat.blt lid UInt32.size)

theorem localIdsValid_sound {locals : List (Nat × PolyTyId)} {blocks : PolyBlockMap}
    (h : localIdsValid locals blocks = true) :
    ((∀ p ∈ locals, p.1 < UInt32.size) ∧ (locals.map Prod.fst).Nodup) ∧
    (∀ lid ∈ polyBlocksLocalIds blocks, lid < UInt32.size) := by
  simp only [localIdsValid, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  exact ⟨⟨h.1.1, natListNodup_sound h.1.2⟩, h.2⟩

@[simp] theorem withNormal_normal (ex : PolyStructuredExits) (bb : Option Nat) :
    (ex.withNormal bb).normal = bb := rfl

@[simp] theorem withNormal_ret (ex : PolyStructuredExits) (bb : Option Nat) :
    (ex.withNormal bb).ret = ex.ret := rfl

@[simp] theorem withNormal_abort (ex : PolyStructuredExits) (bb : Option Nat) :
    (ex.withNormal bb).abort = ex.abort := rfl

@[simp] theorem withNormal_brk (ex : PolyStructuredExits) (bb : Option Nat) :
    (ex.withNormal bb).brk = ex.brk := rfl

@[simp] theorem withNormal_cont (ex : PolyStructuredExits) (bb : Option Nat) :
    (ex.withNormal bb).cont = ex.cont := rfl

@[simp] theorem enterLoop_normal (ex : PolyStructuredExits) (brkBb contBb : Nat) :
    (ex.enterLoop brkBb contBb).normal = some contBb := rfl

@[simp] theorem enterLoop_ret (ex : PolyStructuredExits) (brkBb contBb : Nat) :
    (ex.enterLoop brkBb contBb).ret = ex.ret := rfl

@[simp] theorem enterLoop_abort (ex : PolyStructuredExits) (brkBb contBb : Nat) :
    (ex.enterLoop brkBb contBb).abort = ex.abort := rfl

@[simp] theorem enterLoop_brk_zero (ex : PolyStructuredExits) (brkBb contBb : Nat) :
    (ex.enterLoop brkBb contBb).brk[0]? = some brkBb := rfl

@[simp] theorem enterLoop_brk_succ (ex : PolyStructuredExits) (brkBb contBb i : Nat) :
    (ex.enterLoop brkBb contBb).brk[i + 1]? = ex.brk[i]? := rfl

@[simp] theorem enterLoop_cont_zero (ex : PolyStructuredExits) (brkBb contBb : Nat) :
    (ex.enterLoop brkBb contBb).cont[0]? = some contBb := rfl

@[simp] theorem enterLoop_cont_succ (ex : PolyStructuredExits) (brkBb contBb i : Nat) :
    (ex.enterLoop brkBb contBb).cont[i + 1]? = ex.cont[i]? := rfl

@[simp] theorem enterLoop_withNormal (ex : PolyStructuredExits) (bb : Option Nat)
    (brkBb contBb : Nat) :
    (ex.withNormal bb).enterLoop brkBb contBb = ex.enterLoop brkBb contBb := rfl

theorem brkBbs_getElem? (ex : PolyStructuredExits) (i n : Nat)
    (h : ex.brk[i]? = some n) :
    ex.brkBbs[i]? = some (bbNameOfNat n) := by
  simp [PolyStructuredExits.brkBbs, h]

theorem contBbs_getElem? (ex : PolyStructuredExits) (i n : Nat)
    (h : ex.cont[i]? = some n) :
    ex.contBbs[i]? = some (bbNameOfNat n) := by
  simp [PolyStructuredExits.contBbs, h]

/-! ## Section 2: Structured CFG Region Decomposition (`PolyStructured`) -/

/-- Inductive structured control-flow view of a `PolyFunction` CFG starting at block `entry`
    with exit targets `exits`, parameterized by `allowEmpty` (whether 0-step normal-exit
    discharge via `.empty` is permitted) and `disabledBrks` (break depths whose `brkBb`
    was unconstrained because the enclosing loop had `exits.normal = none`). -/
inductive PolyStructuredAux (blocks : PolyBlockMap) :
    Bool → List Nat → Nat → PolyStructuredExits → Prop where
  | empty (disabledBrks : List Nat) (bb : Nat) (exits : PolyStructuredExits) :
      exits.normal = some bb →
      PolyStructuredAux blocks true disabledBrks bb exits
  | stmts (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry next : Nat) (ss : List PolyStatement) (kind : BbKind)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry = some { statements := ss, terminator := .Goto next, kind } →
      exits.normal = some next →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | seq (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry mid : Nat) (exits : PolyStructuredExits) :
      PolyStructuredAux blocks allowEmpty disabledBrks entry (exits.withNormal (some mid)) →
      PolyStructuredAux blocks true disabledBrks mid exits →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | switch (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (scrut : PolyValueExpr) (cases : List (Int × Nat)) (fallback : Nat)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry =
        some { statements := ss, terminator := .Switch scrut cases fallback, kind } →
      (∀ p ∈ cases, PolyStructuredAux blocks true disabledBrks p.2 exits) →
      PolyStructuredAux blocks true disabledBrks fallback exits →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | loop (allowEmpty : Bool) (disabledBrks : List Nat)
      (header brkBb : Nat) (exits : PolyStructuredExits) :
      (∀ n, exits.normal = some n → brkBb = n) →
      PolyStructuredAux blocks false
        ((if exits.normal.isNone then [0] else []) ++ disabledBrks.map (· + 1))
        header (exits.enterLoop brkBb header) →
      PolyStructuredAux blocks allowEmpty disabledBrks header exits
  | brk (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (depth target : Nat) (exits : PolyStructuredExits) :
      depth ∉ disabledBrks →
      lookupBlock? blocks entry = some { statements := ss, terminator := .Goto target, kind } →
      exits.brk[depth]? = some target →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | cont (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (depth target : Nat) (exits : PolyStructuredExits) :
      lookupBlock? blocks entry = some { statements := ss, terminator := .Goto target, kind } →
      exits.cont[depth]? = some target →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | ret (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry = some { statements := ss, terminator := .Return, kind } →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | retGoto (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry retBb : Nat) (ss : List PolyStatement) (kind : BbKind)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry = some { statements := ss, terminator := .Goto retBb, kind } →
      exits.ret = some retBb →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | abort (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (retPlace : PolyPlaceExpr) (exits : PolyStructuredExits) :
      lookupBlock? blocks entry =
        some { statements := ss, terminator := .Intrinsic .Abort [] retPlace none, kind } →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | abortGoto (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry abortBb : Nat) (ss : List PolyStatement) (kind : BbKind)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry = some { statements := ss, terminator := .Goto abortBb, kind } →
      exits.abort = some abortBb →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | unreachable (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry = some { statements := ss, terminator := .Unreachable, kind } →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | resumeUnwind (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry = some { statements := ss, terminator := .ResumeUnwind, kind } →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | call (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (callee : PolyCallee) (cc : CallingConvention)
      (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr)
      (nextOpt unwindOpt : Option Nat) (exits : PolyStructuredExits) :
      lookupBlock? blocks entry =
        some { statements := ss
               terminator := .Call callee cc args retPlace nextOpt unwindOpt
               kind } →
      (∀ nextBb, nextOpt = some nextBb → PolyStructuredAux blocks true disabledBrks nextBb exits) →
      (∀ uwBb, unwindOpt = some uwBb → PolyStructuredAux blocks true disabledBrks uwBb (exits.withNormal none)) →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | callIndirect (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (fnVal : PolyValueExpr) (cc : CallingConvention)
      (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr)
      (nextOpt unwindOpt : Option Nat) (exits : PolyStructuredExits) :
      lookupBlock? blocks entry =
        some { statements := ss
               terminator := .CallIndirect fnVal cc args retPlace nextOpt unwindOpt
               kind } →
      (∀ nextBb, nextOpt = some nextBb → PolyStructuredAux blocks true disabledBrks nextBb exits) →
      (∀ uwBb, unwindOpt = some uwBb → PolyStructuredAux blocks true disabledBrks uwBb (exits.withNormal none)) →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | intrinsic (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (op : PolyIntrinsicOp) (args : List PolyValueExpr) (retPlace : PolyPlaceExpr)
      (nextOpt : Option Nat) (exits : PolyStructuredExits) :
      lookupBlock? blocks entry =
        some { statements := ss
               terminator := .Intrinsic op args retPlace nextOpt
               kind } →
      (∀ nextBb, nextOpt = some nextBb → PolyStructuredAux blocks true disabledBrks nextBb exits) →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits
  | assert (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry okBb failBb : Nat) (ss : List PolyStatement) (kind : BbKind)
      (cond : PolyValueExpr) (expected : Bool)
      (failStmts : List PolyStatement) (failKind : BbKind) (failRet : PolyPlaceExpr)
      (exits : PolyStructuredExits) :
      lookupBlock? blocks entry =
        some { statements := ss
               terminator := .Switch cond [(if expected then 1 else 0, okBb)] failBb
               kind } →
      lookupBlock? blocks failBb =
        some { statements := failStmts
               terminator := .Intrinsic .Abort [] failRet none
               kind := failKind } →
      PolyStructuredAux blocks true disabledBrks okBb exits →
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits

/-- Top-level structured control-flow view of a `PolyFunction` CFG starting at block `entry`
    with exit targets `exits`. -/
abbrev PolyStructured (blocks : PolyBlockMap) (entry : Nat) (exits : PolyStructuredExits) : Prop :=
  PolyStructuredAux blocks true [] entry exits

theorem PolyStructuredAux.weaken_allowEmpty {blocks : PolyBlockMap} {a : Bool}
    {disabledBrks : List Nat} {entry : Nat} {exits : PolyStructuredExits}
    (h : PolyStructuredAux blocks a disabledBrks entry exits) :
    PolyStructuredAux blocks true disabledBrks entry exits := by
  induction h with
  | empty db bb ex hn => exact .empty db bb ex hn
  | stmts _ db e nxt ss k ex hblk hn => exact .stmts true db e nxt ss k ex hblk hn
  | seq _ db e m ex _ h2 ih1 _ =>
    exact .seq true db e m ex ih1 h2
  | switch _ db e ss k sc cs fb ex hblk hcs hfb _ _ =>
    exact .switch true db e ss k sc cs fb ex hblk hcs hfb
  | loop _ db hd brkBb ex hbrk hbody _ =>
    exact .loop true db hd brkBb ex hbrk hbody
  | brk _ db e ss k d tgt ex hnd hblk hg =>
    exact .brk true db e ss k d tgt ex hnd hblk hg
  | cont _ db e ss k d tgt ex hblk hg =>
    exact .cont true db e ss k d tgt ex hblk hg
  | ret _ db e ss k ex hblk => exact .ret true db e ss k ex hblk
  | retGoto _ db e rbb ss k ex hblk hr => exact .retGoto true db e rbb ss k ex hblk hr
  | abort _ db e ss k rp ex hblk => exact .abort true db e ss k rp ex hblk
  | abortGoto _ db e abb ss k ex hblk ha => exact .abortGoto true db e abb ss k ex hblk ha
  | unreachable _ db e ss k ex hblk => exact .unreachable true db e ss k ex hblk
  | resumeUnwind _ db e ss k ex hblk => exact .resumeUnwind true db e ss k ex hblk
  | call _ db e ss k cal cc args rp no uo ex hblk hn hu _ _ =>
    exact .call true db e ss k cal cc args rp no uo ex hblk hn hu
  | callIndirect _ db e ss k fv cc args rp no uo ex hblk hn hu _ _ =>
    exact .callIndirect true db e ss k fv cc args rp no uo ex hblk hn hu
  | intrinsic _ db e ss k op args rp no ex hblk hn _ =>
    exact .intrinsic true db e ss k op args rp no ex hblk hn
  | assert _ db e ok fb ss k cond exp fss fk fret ex hblk hfb hok _ =>
    exact .assert true db e ok fb ss k cond exp fss fk fret ex hblk hfb hok

theorem PolyStructuredAux.weaken_disabledBrks {blocks : PolyBlockMap} {a : Bool}
    {d1 d2 : List Nat} {entry : Nat} {exits : PolyStructuredExits}
    (h : PolyStructuredAux blocks a d1 entry exits)
    (hsub : ∀ x, x ∈ d2 → x ∈ d1) :
    PolyStructuredAux blocks a d2 entry exits := by
  induction h generalizing d2 with
  | empty _ bb ex hn => exact .empty d2 bb ex hn
  | stmts a _ e nxt ss k ex hblk hn => exact .stmts a d2 e nxt ss k ex hblk hn
  | seq a _ e m ex _ _ ih1 ih2 =>
    exact .seq a d2 e m ex (ih1 hsub) (ih2 hsub)
  | switch a _ e ss k sc cs fb ex hblk _ _ ihcs ihfb =>
    exact .switch a d2 e ss k sc cs fb ex hblk (fun p hp => ihcs p hp hsub) (ihfb hsub)
  | loop a _ hd brkBb ex hbrk _ ih =>
    refine .loop a d2 hd brkBb ex hbrk (ih ?_)
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx ⊢
    rcases hx with hx0 | ⟨y, hy, rfl⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨y, hsub y hy, rfl⟩
  | brk a _ e ss k d tgt ex hnd hblk hg =>
    exact .brk a d2 e ss k d tgt ex (fun hm => hnd (hsub d hm)) hblk hg
  | cont a _ e ss k d tgt ex hblk hg => exact .cont a d2 e ss k d tgt ex hblk hg
  | ret a _ e ss k ex hblk => exact .ret a d2 e ss k ex hblk
  | retGoto a _ e rbb ss k ex hblk hr => exact .retGoto a d2 e rbb ss k ex hblk hr
  | abort a _ e ss k rp ex hblk => exact .abort a d2 e ss k rp ex hblk
  | abortGoto a _ e abb ss k ex hblk ha => exact .abortGoto a d2 e abb ss k ex hblk ha
  | unreachable a _ e ss k ex hblk => exact .unreachable a d2 e ss k ex hblk
  | resumeUnwind a _ e ss k ex hblk => exact .resumeUnwind a d2 e ss k ex hblk
  | call a _ e ss k cal cc args rp no uo ex hblk _ _ ihn ihu =>
    exact .call a d2 e ss k cal cc args rp no uo ex hblk
      (fun b hb => ihn b hb hsub) (fun b hb => ihu b hb hsub)
  | callIndirect a _ e ss k fv cc args rp no uo ex hblk _ _ ihn ihu =>
    exact .callIndirect a d2 e ss k fv cc args rp no uo ex hblk
      (fun b hb => ihn b hb hsub) (fun b hb => ihu b hb hsub)
  | intrinsic a _ e ss k op args rp no ex hblk _ ihn =>
    exact .intrinsic a d2 e ss k op args rp no ex hblk (fun b hb => ihn b hb hsub)
  | assert a _ e ok fb ss k cond exp fss fk fret ex hblk hfb _ ih =>
    exact .assert a d2 e ok fb ss k cond exp fss fk fret ex hblk hfb (ih hsub)

private theorem polyStructuredAux_blocks_nil_false_aux {allowEmpty : Bool}
    {disabledBrks : List Nat} {entry : Nat} {exits : PolyStructuredExits}
    (h : PolyStructuredAux [] allowEmpty disabledBrks entry exits)
    (hcond : allowEmpty = false ∨ exits.normal = none) : False := by
  induction h with
  | empty _ bb ex hn =>
    rcases hcond with ha | hnone
    · cases ha
    · rw [hnone] at hn; cases hn
  | stmts _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | seq _ _ _ _ _ _ _ ih1 ih2 =>
    rcases hcond with rfl | hnone
    · exact ih1 (Or.inl rfl)
    · exact ih2 (Or.inr hnone)
  | switch _ _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | loop _ _ _ _ _ _ _ ih => exact ih (Or.inl rfl)
  | brk _ _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | cont _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | ret _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | retGoto _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | abort _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | abortGoto _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | unreachable _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | resumeUnwind _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | call _ _ _ _ _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | callIndirect _ _ _ _ _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | intrinsic _ _ _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
  | assert _ _ _ _ _ _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk

/-- Non-triviality theorem: with `allowEmpty = false`, an empty CFG `[]` cannot satisfy
    `PolyStructuredAux`. -/
theorem polyStructuredAux_blocks_nil_false (disabledBrks : List Nat) (entry : Nat)
    (exits : PolyStructuredExits) :
    ¬ PolyStructuredAux [] false disabledBrks entry exits :=
  fun h => polyStructuredAux_blocks_nil_false_aux h (Or.inl rfl)

/-- Non-triviality theorem: an empty CFG `[]` cannot satisfy `PolyStructured` with
    `PolyStructuredExits.empty`. -/
theorem polyStructured_blocks_nil_empty_false (entry : Nat) :
    ¬ PolyStructured [] entry PolyStructuredExits.empty :=
  fun h => polyStructuredAux_blocks_nil_false_aux h (Or.inr rfl)

/-- Convenience lemma for entering a loop via a `Goto header` entry block. -/
theorem PolyStructured.loopGoto {blocks : PolyBlockMap} {entry header brkBb : Nat}
    {ss : List PolyStatement} {kind : BbKind} {exits : PolyStructuredExits}
    (hblk : lookupBlock? blocks entry =
      some { statements := ss, terminator := .Goto header, kind })
    (hbrk : ∀ n, exits.normal = some n → brkBb = n)
    (hbody : PolyStructuredAux blocks false
      ((if exits.normal.isNone then [0] else []) ++ [].map (· + 1))
      header (exits.enterLoop brkBb header)) :
    PolyStructured blocks entry exits :=
  .seq true [] entry header exits
    (.stmts true [] entry header ss kind (exits.withNormal (some header)) hblk rfl)
    (.loop true [] header brkBb exits hbrk hbody)

/-- Next normal continuation block for single-successor non-unwinding terminators
    (`Call`, `CallIndirect`, `Intrinsic`) used when an LLBC statement splits a block. -/
def termNextCont? : PolyTerminator → Option Nat
  | .Call _ _ _ _ (some nextBb) none => some nextBb
  | .CallIndirect _ _ _ _ (some nextBb) none => some nextBb
  | .Intrinsic _ _ _ (some nextBb) => some nextBb
  | _ => none

/-- Lift a continuing (`termNextCont? = some nextBb`) basic block into `PolyStructuredAux`. -/
theorem PolyStructuredAux.ofContinuingTerm {blocks : PolyBlockMap} {allowEmpty : Bool}
    {disabledBrks : List Nat} {entry nextBb : Nat}
    {blk : PolyBasicBlock} {exits : PolyStructuredExits}
    (hblk : lookupBlock? blocks entry = some blk)
    (hcont : termNextCont? blk.terminator = some nextBb)
    (hnext : PolyStructuredAux blocks true disabledBrks nextBb exits) :
    PolyStructuredAux blocks allowEmpty disabledBrks entry exits := by
  rcases blk with ⟨ss, term, kind⟩
  cases term with
  | Call callee cc args ret nextOpt uwOpt =>
    cases nextOpt with
    | none => simp [termNextCont?] at hcont
    | some n =>
      cases uwOpt with
      | some _ => simp [termNextCont?] at hcont
      | none =>
        simp [termNextCont?] at hcont
        subst hcont
        refine .call allowEmpty disabledBrks entry ss kind callee cc args ret (some n) none exits hblk ?_ ?_
        · intro b hb; cases hb; exact hnext
        · intro b hb; cases hb
  | CallIndirect fnVal cc args ret nextOpt uwOpt =>
    cases nextOpt with
    | none => simp [termNextCont?] at hcont
    | some n =>
      cases uwOpt with
      | some _ => simp [termNextCont?] at hcont
      | none =>
        simp [termNextCont?] at hcont
        subst hcont
        refine .callIndirect allowEmpty disabledBrks entry ss kind fnVal cc args ret (some n) none exits hblk ?_ ?_
        · intro b hb; cases hb; exact hnext
        · intro b hb; cases hb
  | Intrinsic op args ret nextOpt =>
    cases nextOpt with
    | none => simp [termNextCont?] at hcont
    | some n =>
      simp [termNextCont?] at hcont
      subst hcont
      refine .intrinsic allowEmpty disabledBrks entry ss kind op args ret (some n) exits hblk ?_
      intro b hb; cases hb; exact hnext
  | Goto _ => simp [termNextCont?] at hcont
  | Switch _ _ _ => simp [termNextCont?] at hcont
  | Unreachable => simp [termNextCont?] at hcont
  | Return => simp [termNextCont?] at hcont
  | StartUnwind _ _ => simp [termNextCont?] at hcont
  | StopUnwind _ => simp [termNextCont?] at hcont
  | ResumeUnwind => simp [termNextCont?] at hcont

/-- Lift a continuing (`termNextCont? = some nextBb`) basic block into `PolyStructured`. -/
theorem PolyStructured.ofContinuingTerm {blocks : PolyBlockMap} {entry nextBb : Nat}
    {blk : PolyBasicBlock} {exits : PolyStructuredExits}
    (hblk : lookupBlock? blocks entry = some blk)
    (hcont : termNextCont? blk.terminator = some nextBb)
    (hnext : PolyStructured blocks nextBb exits) :
    PolyStructured blocks entry exits :=
  PolyStructuredAux.ofContinuingTerm hblk hcont hnext

/-! ## Section 3: LLBC-to-Poly Lowering Relation (`LoweringOracle`, `LowersToBlock`, `LowersToFun`) -/

/-- Check whether every statement in a list is a `StorageDead` (used for hoisted-const wrappers). -/
def isStorageDeadList : List PolyStatement → Bool
  | [] => true
  | .StorageDead _ :: rest => isStorageDeadList rest
  | _ => false

/-- Pure atomic-step oracle decoupling CFG control-flow structure from `PolyTyId` interning
    and expression/place lowering. -/
structure LoweringOracle where
  stmtLowers : Nat → LLBCStmt → List PolyStatement → Prop
  stmtSplitLowers : Nat → LLBCStmt → List (List PolyStatement × PolyTerminator) →
    List PolyStatement → Prop
  callLowers : LLBCCall → LLBCPlace →
    PolyCallee → CallingConvention → List PolyArgumentExpr → PolyPlaceExpr → Prop
  callIndLowers : LLBCCall → LLBCPlace →
    PolyValueExpr → CallingConvention → List PolyArgumentExpr → PolyPlaceExpr → Prop
  assertLowers : LLBCAssertData → PolyValueExpr → Prop
  switchLowers : LLBCSwitchData → PolyValueExpr → List (Int × Nat) → Prop
  dropLowers : LLBCPlace → LLBCFnPtr → LLBCDropKind →
    Option (PolyStatement × PolyCallee × PolyArgumentExpr × Nat) → Prop
  callWrapLowers : LLBCCall → LLBCPlace →
    List (List PolyStatement × PolyTerminator) →
    List PolyStatement → PolyPlaceExpr → List PolyStatement → Prop :=
    fun _ _ steps pre _ post => steps = [] ∧ pre = [] ∧ isStorageDeadList post = true
  dropPreciseWrapLowers : LLBCPlace → LLBCFnPtr →
    List (List PolyStatement × PolyTerminator) → List PolyStatement → Prop :=
    fun _ _ steps tail => steps = [] ∧ isStorageDeadList tail = true
  dropPackedLowers : LLBCPlace → LLBCFnPtr →
    List (List PolyStatement × PolyTerminator) →
    PolyValueExpr → PolyCallee → PolyArgumentExpr → Nat →
    List PolyStatement → PolyArgumentExpr → Nat →
    List PolyStatement → List PolyStatement →
    List PolyStatement → List PolyStatement → Prop :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  hoistSplitLowers : LLBCStmt → List (List PolyStatement × PolyTerminator) → Prop :=
    fun _ steps => steps = []
  localsLowers : List LLBCLocal → List (Nat × PolyTyId) → Prop :=
    fun _ _ => True
  callFullLowers : LLBCCall → LLBCPlace →
    List (List PolyStatement × PolyTerminator) →
    List PolyStatement → PolyCallee → CallingConvention →
    List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
    List PolyStatement → Prop :=
    fun c dest steps pre callee cc args ret post uwDeads =>
      callLowers c dest callee cc args ret ∧
      callWrapLowers c dest steps pre ret post ∧
      isStorageDeadList uwDeads = true
  callIndFullLowers : LLBCCall → LLBCPlace →
    List (List PolyStatement × PolyTerminator) →
    List PolyStatement → PolyValueExpr → CallingConvention →
    List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
    List PolyStatement → Prop :=
    fun c dest steps pre fv cc args ret post uwDeads =>
      callIndLowers c dest fv cc args ret ∧
      callWrapLowers c dest steps pre ret post ∧
      isStorageDeadList uwDeads = true
  assertWithStepsLowers : LLBCAssertData → LLBCBlock →
    List (List PolyStatement × PolyTerminator) → PolyValueExpr →
    List PolyStatement → List PolyStatement → Prop :=
    fun data uw steps cond okDeads failStmts =>
      hoistSplitLowers (.Assert data uw) steps ∧ assertLowers data cond ∧
      isStorageDeadList okDeads = true ∧ isStorageDeadList failStmts = true
  switchWithStepsLowers : LLBCSwitchData → List LLBCBlock →
    List (List PolyStatement × PolyTerminator) → PolyValueExpr → List (Int × Nat) →
    List (List PolyStatement) → Prop :=
    fun data branches steps scrut casePairs branchDeads =>
      hoistSplitLowers (.Switch data branches) steps ∧
      switchLowers data scrut casePairs ∧
      branchDeads.all isStorageDeadList = true
  dropPreciseWithStepsLowers : LLBCPlace → LLBCFnPtr →
    List (List PolyStatement × PolyTerminator) →
    PolyStatement → PolyCallee → PolyArgumentExpr → Nat → List PolyStatement →
    List PolyStatement → Prop :=
    fun place fnPtr steps sl callee arg retLoc tail uwDeads =>
      dropLowers place fnPtr .Precise (some (sl, callee, arg, retLoc)) ∧
      dropPreciseWrapLowers place fnPtr steps tail ∧
      isStorageDeadList uwDeads = true
  blocksHygiene : Nat → List LLBCLocal → List (Nat × PolyTyId) → PolyBlockMap → Prop :=
    fun _ _ _ _ => True
  stmtLocalsLowers? :
    Option (List (Nat × PolyTyId) → Nat → LLBCStmt → List PolyStatement → Prop) := none
  stmtSplitLocalsLowers? :
    Option (List (Nat × PolyTyId) → Nat → LLBCStmt →
      List (List PolyStatement × PolyTerminator) → List PolyStatement → Prop) := none
  callFullLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCCall → LLBCPlace →
      List (List PolyStatement × PolyTerminator) →
      List PolyStatement → PolyCallee → CallingConvention →
      List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
      List PolyStatement → Prop) := none
  callIndFullLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCCall → LLBCPlace →
      List (List PolyStatement × PolyTerminator) →
      List PolyStatement → PolyValueExpr → CallingConvention →
      List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
      List PolyStatement → Prop) := none
  assertWithStepsLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCAssertData → LLBCBlock →
      List (List PolyStatement × PolyTerminator) → PolyValueExpr →
      List PolyStatement → List PolyStatement → Prop) := none
  switchWithStepsLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCSwitchData → List LLBCBlock →
      List (List PolyStatement × PolyTerminator) → PolyValueExpr → List (Int × Nat) →
      List (List PolyStatement) → Prop) := none
  dropPreciseWithStepsLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCPlace → LLBCFnPtr →
      List (List PolyStatement × PolyTerminator) →
      PolyStatement → PolyCallee → PolyArgumentExpr → Nat → List PolyStatement →
      List PolyStatement → Prop) := none
  dropPackedLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCPlace → LLBCFnPtr →
      List (List PolyStatement × PolyTerminator) →
      PolyValueExpr → PolyCallee → PolyArgumentExpr → Nat →
      List PolyStatement → PolyArgumentExpr → Nat →
      List PolyStatement → List PolyStatement →
      List PolyStatement → List PolyStatement → Prop) := none

@[simp] def LoweringOracle.stmtLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (argCount : Nat) (s : LLBCStmt)
    (ss : List PolyStatement) : Prop :=
  match o.stmtLocalsLowers? with
  | some f => f pfLocals argCount s ss
  | none => o.stmtLowers argCount s ss

@[simp] def LoweringOracle.stmtSplitLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (argCount : Nat) (s : LLBCStmt)
    (steps : List (List PolyStatement × PolyTerminator)) (post : List PolyStatement) : Prop :=
  match o.stmtSplitLocalsLowers? with
  | some f => f pfLocals argCount s steps post
  | none => o.stmtSplitLowers argCount s steps post

@[simp] def LoweringOracle.callFullLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (c : LLBCCall) (dest : LLBCPlace)
    (steps : List (List PolyStatement × PolyTerminator)) (pre : List PolyStatement)
    (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
    (ret : PolyPlaceExpr) (post uwDeads : List PolyStatement) : Prop :=
  match o.callFullLocalsLowers? with
  | some f => f pfLocals c dest steps pre callee cc args ret post uwDeads
  | none => o.callFullLowers c dest steps pre callee cc args ret post uwDeads

@[simp] def LoweringOracle.callIndFullLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (c : LLBCCall) (dest : LLBCPlace)
    (steps : List (List PolyStatement × PolyTerminator)) (pre : List PolyStatement)
    (fnVal : PolyValueExpr) (cc : CallingConvention) (args : List PolyArgumentExpr)
    (ret : PolyPlaceExpr) (post uwDeads : List PolyStatement) : Prop :=
  match o.callIndFullLocalsLowers? with
  | some f => f pfLocals c dest steps pre fnVal cc args ret post uwDeads
  | none => o.callIndFullLowers c dest steps pre fnVal cc args ret post uwDeads

@[simp] def LoweringOracle.assertWithStepsLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (data : LLBCAssertData) (uw : LLBCBlock)
    (steps : List (List PolyStatement × PolyTerminator)) (cond : PolyValueExpr)
    (okDeads failStmts : List PolyStatement) : Prop :=
  match o.assertWithStepsLocalsLowers? with
  | some f => f pfLocals data uw steps cond okDeads failStmts
  | none => o.assertWithStepsLowers data uw steps cond okDeads failStmts

@[simp] def LoweringOracle.switchWithStepsLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (data : LLBCSwitchData) (branches : List LLBCBlock)
    (steps : List (List PolyStatement × PolyTerminator)) (scrut : PolyValueExpr)
    (casePairs : List (Int × Nat)) (branchDeads : List (List PolyStatement)) : Prop :=
  match o.switchWithStepsLocalsLowers? with
  | some f => f pfLocals data branches steps scrut casePairs branchDeads
  | none => o.switchWithStepsLowers data branches steps scrut casePairs branchDeads

@[simp] def LoweringOracle.dropPreciseWithStepsLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (place : LLBCPlace) (fnPtr : LLBCFnPtr)
    (steps : List (List PolyStatement × PolyTerminator)) (sl : PolyStatement)
    (callee : PolyCallee) (arg : PolyArgumentExpr) (retLoc : Nat)
    (tail uwDeads : List PolyStatement) : Prop :=
  match o.dropPreciseWithStepsLocalsLowers? with
  | some f => f pfLocals place fnPtr steps sl callee arg retLoc tail uwDeads
  | none => o.dropPreciseWithStepsLowers place fnPtr steps sl callee arg retLoc tail uwDeads

@[simp] def LoweringOracle.dropPackedLowersWithLocals (o : LoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (place : LLBCPlace) (fnPtr : LLBCFnPtr)
    (steps : List (List PolyStatement × PolyTerminator)) (cond : PolyValueExpr)
    (callee : PolyCallee) (dArg : PolyArgumentExpr) (rLoc : Nat)
    (sStmts : List PolyStatement) (sArg : PolyArgumentExpr) (tLoc : Nat)
    (dTail sTail uwD uwS : List PolyStatement) : Prop :=
  match o.dropPackedLocalsLowers? with
  | some f => f pfLocals place fnPtr steps cond callee dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS
  | none => o.dropPackedLowers place fnPtr steps cond callee dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS

/-- Fallthrough behavior at the end of a `MiniRust.LLBC.Block`.
    `loopEntry` is used on loop body entry so a loop body cannot fall through via a 0-step
    `.emptyNormal` without looking up its header block. -/
inductive FallthroughKind where
  | normal
  | loopEntry
  | ret
  | resume
  | diverge
  deriving Repr, BEq, DecidableEq

/-- Advance fallthrough kind after consuming at least one basic block. -/
def FallthroughKind.afterStep : FallthroughKind → FallthroughKind
  | .loopEntry => .normal
  | ft => ft

/-- Whether a `FallthroughKind` permits 0-step normal-exit discharge via `PolyStructuredAux.empty`. -/
@[simp] def FallthroughKind.allowEmpty : FallthroughKind → Bool
  | .loopEntry => false
  | _ => true

@[simp] theorem FallthroughKind.allowEmpty_afterStep (ft : FallthroughKind) :
    ft.afterStep.allowEmpty = true := by
  cases ft <;> rfl

theorem FallthroughKind.afterStep_ne_diverge {ft : FallthroughKind}
    (h : ft.afterStep ≠ .diverge) : ft ≠ .diverge := by
  cases ft <;> simp_all [FallthroughKind.afterStep]

mutual
  /-- Computable check that `blk` contains no `Statement.Break depth` targeting enclosing loop
      `depth` (accounting for nested `Loop`s at `depth + 1`, `Switch` branches, and `onUnwind`
      handlers). -/
  def noBreakAtDepth (depth : Nat) : LLBCBlock → Bool
    | ⟨stmts⟩ => noBreakAtDepthStmts depth stmts

  /-- Statement-list helper for `noBreakAtDepth`. -/
  def noBreakAtDepthStmts (depth : Nat) : List LLBCStmt → Bool
    | [] => true
    | s :: rest => noBreakAtDepthStmt depth s && noBreakAtDepthStmts depth rest

  /-- Single-statement helper for `noBreakAtDepth`. -/
  def noBreakAtDepthStmt (depth : Nat) : LLBCStmt → Bool
    | .Break d => d != depth
    | .Loop b => noBreakAtDepth (depth + 1) b
    | .Switch _ bs => noBreakAtDepthBlocks depth bs
    | .Drop _ _ _ onUnwind
    | .Assert _ onUnwind
    | .Call _ _ onUnwind
    | .Panic _ onUnwind => noBreakAtDepth depth onUnwind
    | _ => true

  /-- Block-list helper for `noBreakAtDepth`. -/
  def noBreakAtDepthBlocks (depth : Nat) : List LLBCBlock → Bool
    | [] => true
    | b :: rest => noBreakAtDepth depth b && noBreakAtDepthBlocks depth rest
end

/-- Unwind basic-block kind rule matching `MiniRust.LLBC.Lower`. -/
def uwKind : BbKind → BbKind
  | .Regular => .Cleanup
  | _ => .Terminate

/-- Function-entry `Validate` statements emitted on block 0 by `MiniRust.LLBC.Lower`. -/
def entryValidateStmts (argCount : Nat) : List PolyStatement :=
  ((List.range argCount).map (· + 1)).map fun lid => .Validate (.Local lid) true

/-- Calling-convention compatibility between Charon ABI strings and MiniRust `CallingConvention`. -/
def abiMatchesCc (abi : String) (cc : CallingConvention) : Bool :=
  match abi, cc with
  | "Rust", .Rust => true
  | "RustCall", .Rust => true
  | "C", .C => true
  | _, _ => false

/-- Target `tgt` either equals `nextBb` directly (with `deadStmts = []`) or is a
    `StorageDead`-only wrapper block executing `deadStmts` and jumping via `Goto nextBb`. -/
def WrapOrDirect (blocks : PolyBlockMap) (kind : BbKind) (tgt nextBb : Nat)
    (deadStmts : List PolyStatement := []) : Prop :=
  (tgt = nextBb ∧ deadStmts = []) ∨
  (isStorageDeadList deadStmts = true ∧
    lookupBlock? blocks tgt = some { statements := deadStmts, terminator := .Goto nextBb, kind })

theorem WrapOrDirect.toPolyStructuredAux {blocks : PolyBlockMap} {kind : BbKind}
    {allowEmpty : Bool} {disabledBrks : List Nat}
    {tgt nextBb : Nat} {deadStmts : List PolyStatement} {exits : PolyStructuredExits}
    (hw : WrapOrDirect blocks kind tgt nextBb deadStmts)
    (hnext : PolyStructuredAux blocks allowEmpty disabledBrks nextBb exits) :
    PolyStructuredAux blocks allowEmpty disabledBrks tgt exits := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨_, hblk⟩
  · exact hnext
  · exact .seq allowEmpty disabledBrks tgt nextBb exits
      (.stmts allowEmpty disabledBrks tgt nextBb deadStmts kind (exits.withNormal (some nextBb)) hblk rfl)
      hnext.weaken_allowEmpty

theorem WrapOrDirect.toPolyStructured {blocks : PolyBlockMap} {kind : BbKind}
    {tgt nextBb : Nat} {deadStmts : List PolyStatement} {exits : PolyStructuredExits}
    (hw : WrapOrDirect blocks kind tgt nextBb deadStmts)
    (hnext : PolyStructured blocks nextBb exits) :
    PolyStructured blocks tgt exits :=
  hw.toPolyStructuredAux hnext

/-- Target `tgt` for a `Call`/`CallIndirect` continuation either equals `nextBb` directly
    (with `postStmts = []`) or is a wrapper block executing `postStmts` (e.g. post-call
    `Validate`, packed destination copy-back, and `StorageDead`s) and jumping via `.Goto nextBb`. -/
def CallWrapOrDirect (blocks : PolyBlockMap) (kind : BbKind)
    (tgt nextBb : Nat) (postStmts : List PolyStatement) : Prop :=
  (tgt = nextBb ∧ postStmts = []) ∨
  lookupBlock? blocks tgt = some { statements := postStmts, terminator := .Goto nextBb, kind }

theorem CallWrapOrDirect.toPolyStructuredAux {blocks : PolyBlockMap} {kind : BbKind}
    {allowEmpty : Bool} {disabledBrks : List Nat}
    {tgt nextBb : Nat} {postStmts : List PolyStatement} {exits : PolyStructuredExits}
    (hw : CallWrapOrDirect blocks kind tgt nextBb postStmts)
    (hnext : PolyStructuredAux blocks allowEmpty disabledBrks nextBb exits) :
    PolyStructuredAux blocks allowEmpty disabledBrks tgt exits := by
  rcases hw with ⟨rfl, rfl⟩ | hblk
  · exact hnext
  · exact .seq allowEmpty disabledBrks tgt nextBb exits
      (.stmts allowEmpty disabledBrks tgt nextBb postStmts kind (exits.withNormal (some nextBb)) hblk rfl)
      hnext.weaken_allowEmpty

theorem CallWrapOrDirect.toPolyStructured {blocks : PolyBlockMap} {kind : BbKind}
    {tgt nextBb : Nat} {postStmts : List PolyStatement} {exits : PolyStructuredExits}
    (hw : CallWrapOrDirect blocks kind tgt nextBb postStmts)
    (hnext : PolyStructured blocks nextBb exits) :
    PolyStructured blocks tgt exits :=
  hw.toPolyStructuredAux hnext

/-- Linear chain of non-unwinding continuing blocks emitted when an atomic LLBC statement
    (e.g. `PtrExposeProvenance` or `constGlobalInitCall?`) splits a basic block. -/
inductive SplitChain (blocks : PolyBlockMap) (kind : BbKind) :
    Nat → List PolyStatement → List (List PolyStatement × PolyTerminator) → Nat → Prop where
  | nil (bb : Nat) (consumed : List PolyStatement) :
      SplitChain blocks kind bb consumed [] bb
  | cons (bb nextMid finalBb : Nat) (consumed stepStmts : List PolyStatement)
      (stepTerm : PolyTerminator) (rest : List (List PolyStatement × PolyTerminator)) :
      lookupBlock? blocks bb =
        some { statements := consumed ++ stepStmts, terminator := stepTerm, kind } →
      termNextCont? stepTerm = some nextMid →
      SplitChain blocks kind nextMid [] rest finalBb →
      SplitChain blocks kind bb consumed ((stepStmts, stepTerm) :: rest) finalBb

theorem SplitChain.toPolyStructuredAux {blocks : PolyBlockMap} {kind : BbKind}
    {allowEmpty : Bool} {disabledBrks : List Nat}
    {bb finalBb : Nat} {consumed : List PolyStatement}
    {steps : List (List PolyStatement × PolyTerminator)} {exits : PolyStructuredExits}
    (hchain : SplitChain blocks kind bb consumed steps finalBb)
    (hfinal : PolyStructuredAux blocks allowEmpty disabledBrks finalBb exits) :
    PolyStructuredAux blocks allowEmpty disabledBrks bb exits := by
  induction hchain with
  | nil => exact hfinal
  | cons bb nextMid finalBb consumed stepStmts stepTerm rest hblk hcont _ ih =>
    exact PolyStructuredAux.ofContinuingTerm hblk hcont (ih hfinal).weaken_allowEmpty

theorem SplitChain.toPolyStructured {blocks : PolyBlockMap} {kind : BbKind}
    {bb finalBb : Nat} {consumed : List PolyStatement}
    {steps : List (List PolyStatement × PolyTerminator)} {exits : PolyStructuredExits}
    (hchain : SplitChain blocks kind bb consumed steps finalBb)
    (hfinal : PolyStructured blocks finalBb exits) :
    PolyStructured blocks bb exits :=
  hchain.toPolyStructuredAux hfinal

/-- Optional `SplitChain` prefix before the final block of a statement (`steps = []` means no
    split and `finalBb = bb`, `finalPrefix = consumed`; `steps = s0 :: ss` means `rem = s0.1`,
    `SplitChain ... finalBb`, and `finalPrefix = []`). -/
inductive PrefixSplit (blocks : PolyBlockMap) (kind : BbKind) :
    Nat → List PolyStatement → List PolyStatement →
    List (List PolyStatement × PolyTerminator) → Nat → List PolyStatement → Prop where
  | none (bb : Nat) (consumed rem : List PolyStatement) :
      PrefixSplit blocks kind bb consumed rem [] bb consumed
  | some (bb finalBb : Nat) (consumed : List PolyStatement)
      (step0 : List PolyStatement × PolyTerminator)
      (restSteps : List (List PolyStatement × PolyTerminator)) :
      SplitChain blocks kind bb consumed (step0 :: restSteps) finalBb →
      PrefixSplit blocks kind bb consumed step0.1 (step0 :: restSteps) finalBb []

theorem PrefixSplit.toPolyStructuredAux {blocks : PolyBlockMap} {kind : BbKind}
    {allowEmpty : Bool} {disabledBrks : List Nat}
    {bb finalBb : Nat} {consumed rem finalPrefix : List PolyStatement}
    {steps : List (List PolyStatement × PolyTerminator)} {exits : PolyStructuredExits}
    (hp : PrefixSplit blocks kind bb consumed rem steps finalBb finalPrefix)
    (hfinal : PolyStructuredAux blocks allowEmpty disabledBrks finalBb exits) :
    PolyStructuredAux blocks allowEmpty disabledBrks bb exits := by
  cases hp with
  | none => exact hfinal
  | some _ _ _ _ hchain => exact hchain.toPolyStructuredAux hfinal

theorem PrefixSplit.toPolyStructured {blocks : PolyBlockMap} {kind : BbKind}
    {bb finalBb : Nat} {consumed rem finalPrefix : List PolyStatement}
    {steps : List (List PolyStatement × PolyTerminator)} {exits : PolyStructuredExits}
    (hp : PrefixSplit blocks kind bb consumed rem steps finalBb finalPrefix)
    (hfinal : PolyStructured blocks finalBb exits) :
    PolyStructured blocks bb exits :=
  hp.toPolyStructuredAux hfinal

/-- Match `PolyTerminator.Switch` case pairs `(iv, tgtBb)` against oracle pairs `(iv, brIdx)`,
    `branchBbs`, and per-case wrapper `StorageDead` lists `caseDeads`. -/
def SwitchCasesMatch (blocks : PolyBlockMap) (kind : BbKind) (branchBbs : List Nat) :
    List (Int × Nat) → List (Int × Nat) → List (List PolyStatement) → Prop
  | [], [], [] => True
  | (iv1, brIdx) :: ps, (iv2, tgtBb) :: cs, ds :: dss =>
    iv1 = iv2 ∧
    (∃ brBb, branchBbs[brIdx]? = some brBb ∧ WrapOrDirect blocks kind tgtBb brBb ds) ∧
    SwitchCasesMatch blocks kind branchBbs ps cs dss
  | _, _, _ => False

private theorem listGetElem?_mem {α : Type _} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      exact List.Mem.head _
    | succ i' =>
      simp at h
      exact List.Mem.tail _ (ih h)

theorem SwitchCasesMatch.toPolyStructuredAux {blocks : PolyBlockMap} {kind : BbKind}
    {allowEmpty : Bool} {disabledBrks : List Nat}
    {branchBbs : List Nat} {casePairs cases : List (Int × Nat)}
    {caseDeads : List (List PolyStatement)} {exits : PolyStructuredExits}
    (hm : SwitchCasesMatch blocks kind branchBbs casePairs cases caseDeads)
    (hbrs : ∀ b ∈ branchBbs, PolyStructuredAux blocks allowEmpty disabledBrks b exits) :
    ∀ c ∈ cases, PolyStructuredAux blocks allowEmpty disabledBrks c.2 exits := by
  induction casePairs generalizing cases caseDeads with
  | nil =>
    cases cases with
    | nil => intro c hc; cases hc
    | cons =>
      cases caseDeads <;> simp [SwitchCasesMatch] at hm
  | cons p ps ih =>
    cases cases with
    | nil =>
      cases caseDeads <;> simp [SwitchCasesMatch] at hm
    | cons c cs =>
      cases caseDeads with
      | nil => simp [SwitchCasesMatch] at hm
      | cons ds dss =>
        rcases p with ⟨iv1, brIdx⟩
        rcases c with ⟨iv2, tgtBb⟩
        simp only [SwitchCasesMatch] at hm
        rcases hm with ⟨_, ⟨brBb, hget, hw⟩, hmRest⟩
        intro x hx
        cases hx with
        | head =>
          exact hw.toPolyStructuredAux (hbrs brBb (listGetElem?_mem hget))
        | tail _ hx' =>
          exact ih hmRest x hx'

theorem SwitchCasesMatch.toPolyStructured {blocks : PolyBlockMap} {kind : BbKind}
    {branchBbs : List Nat} {casePairs cases : List (Int × Nat)}
    {caseDeads : List (List PolyStatement)} {exits : PolyStructuredExits}
    (hm : SwitchCasesMatch blocks kind branchBbs casePairs cases caseDeads)
    (hbrs : ∀ b ∈ branchBbs, PolyStructured blocks b exits) :
    ∀ c ∈ cases, PolyStructured blocks c.2 exits :=
  hm.toPolyStructuredAux hbrs

mutual
  /-- Relational lowering from a list of `MiniRust.LLBC.Statement`s into a `PolyBlockMap` CFG,
      tracking `(curBb, consumed, rem)` where `consumed ++ rem` equals `curBb`'s statement list. -/
  inductive LowersToStmtList (oracle : LoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
      (pfLocals : List (Nat × PolyTyId)) :
      BbKind → Nat → List PolyStatement → List PolyStatement →
      PolyStructuredExits → FallthroughKind → List LLBCStmt → Prop where
    | fallthroughNormal (kind : BbKind) (curBb nextBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) :
        exits.normal = some nextBb →
        ((consumed = [] ∧ curBb = nextBb) ∨
          lookupBlock? blocks curBb =
            some { statements := consumed, terminator := .Goto nextBb, kind }) →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits .normal []
    | fallthroughLoopEntry (kind : BbKind) (curBb nextBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) :
        exits.normal = some nextBb →
        lookupBlock? blocks curBb =
          some { statements := consumed, terminator := .Goto nextBb, kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits .loopEntry []
    | fallthroughRet (kind : BbKind) (curBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) :
        lookupBlock? blocks curBb =
          some { statements := consumed
                 terminator := if kind == .Regular then .Return
                               else .Intrinsic .Abort [] (.Local 0) none
                 kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits .ret []
    | fallthroughResume (kind : BbKind) (curBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) :
        lookupBlock? blocks curBb =
          some { statements := consumed
                 terminator := if kind == .Cleanup then .ResumeUnwind
                               else .Intrinsic .Abort [] (.Local 0) none
                 kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits .resume []
    | basic (kind : BbKind) (curBb : Nat) (consumed rem sPolys rem' : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (s : LLBCStmt) (rest : List LLBCStmt) :
        rem = sPolys ++ rem' →
        oracle.stmtLowersWithLocals pfLocals argCount s sPolys →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb (consumed ++ sPolys) rem' exits ft rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft (s :: rest)
    | basicSplit (kind : BbKind) (curBb finalBb : Nat)
        (consumed rem postStmts rem' : List PolyStatement)
        (step0 : List PolyStatement × PolyTerminator)
        (steps : List (List PolyStatement × PolyTerminator))
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (s : LLBCStmt) (rest : List LLBCStmt) :
        rem = step0.1 →
        oracle.stmtSplitLowersWithLocals pfLocals argCount s (step0 :: steps) postStmts →
        SplitChain blocks kind curBb consumed (step0 :: steps) finalBb →
        LowersToStmtList oracle blocks argCount pfLocals kind finalBb postStmts rem' exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft (s :: rest)
    | ret (kind : BbKind) (curBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind) (rest : List LLBCStmt) :
        lookupBlock? blocks curBb =
          some { statements := consumed
                 terminator := if kind == .Regular then .Return
                               else .Intrinsic .Abort [] (.Local 0) none
                 kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft (.Return :: rest)
    | ub (kind : BbKind) (curBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind) (rest : List LLBCStmt) :
        lookupBlock? blocks curBb =
          some { statements := consumed, terminator := .Unreachable, kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.UndefinedBehavior :: rest)
    | uwResume (kind : BbKind) (curBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind) (rest : List LLBCStmt) :
        lookupBlock? blocks curBb =
          some { statements := consumed
                 terminator := if kind == .Cleanup then .ResumeUnwind
                               else .Intrinsic .Abort [] (.Local 0) none
                 kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.UnwindResume :: rest)
    | uwTerminate (kind : BbKind) (curBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (funId : MiniRust.LLBC.FunDeclId) (rest : List LLBCStmt) :
        lookupBlock? blocks curBb =
          some { statements := consumed
                 terminator := .Intrinsic .Abort [] (.Local 0) none
                 kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.UnwindTerminate funId :: rest)
    | brk (kind : BbKind) (curBb depth target : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind) (rest : List LLBCStmt) :
        exits.brk[depth]? = some target →
        lookupBlock? blocks curBb =
          some { statements := consumed, terminator := .Goto target, kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.Break depth :: rest)
    | cont (kind : BbKind) (curBb depth target : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind) (rest : List LLBCStmt) :
        exits.cont[depth]? = some target →
        lookupBlock? blocks curBb =
          some { statements := consumed, terminator := .Goto target, kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.Continue depth :: rest)
    | panic (kind : BbKind) (curBb : Nat) (consumed : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (c : LLBCCall) (onUnwind : LLBCBlock) (rest : List LLBCStmt) :
        lookupBlock? blocks curBb =
          some { statements := consumed
                 terminator := .Intrinsic .Abort [] (.Local 0) none
                 kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.Panic c onUnwind :: rest)
    | call (kind : BbKind) (curBb callBb nextTgt nextBb : Nat) (uwOpt : Option Nat)
        (consumed rem finalPrefix preStmts postStmts uwDeads nextRem : List PolyStatement)
        (steps : List (List PolyStatement × PolyTerminator))
        (callee : PolyCallee) (cc : CallingConvention)
        (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (c : LLBCCall) (dest : LLBCPlace) (onUnwind : LLBCBlock) (rest : List LLBCStmt) :
        oracle.callFullLowersWithLocals pfLocals c dest steps preStmts callee cc args retPlace postStmts uwDeads →
        PrefixSplit blocks kind curBb consumed rem steps callBb finalPrefix →
        lookupBlock? blocks callBb =
          some { statements := finalPrefix ++ preStmts
                 terminator := .Call callee cc args retPlace (some nextTgt) uwOpt
                 kind } →
        CallWrapOrDirect blocks kind nextTgt nextBb postStmts →
        LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads →
        LowersToStmtList oracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Call c dest onUnwind :: rest)
    | callIndirect (kind : BbKind) (curBb callBb nextTgt nextBb : Nat) (uwOpt : Option Nat)
        (consumed rem finalPrefix preStmts postStmts uwDeads nextRem : List PolyStatement)
        (steps : List (List PolyStatement × PolyTerminator))
        (fnVal : PolyValueExpr) (cc : CallingConvention)
        (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (c : LLBCCall) (dest : LLBCPlace) (onUnwind : LLBCBlock) (rest : List LLBCStmt) :
        oracle.callIndFullLowersWithLocals pfLocals c dest steps preStmts fnVal cc args retPlace postStmts uwDeads →
        PrefixSplit blocks kind curBb consumed rem steps callBb finalPrefix →
        lookupBlock? blocks callBb =
          some { statements := finalPrefix ++ preStmts
                 terminator := .CallIndirect fnVal cc args retPlace (some nextTgt) uwOpt
                 kind } →
        CallWrapOrDirect blocks kind nextTgt nextBb postStmts →
        LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads →
        LowersToStmtList oracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Call c dest onUnwind :: rest)
    | dropCond (kind : BbKind) (curBb nextBb : Nat)
        (consumed nextRem : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (place : LLBCPlace) (fnPtr : LLBCFnPtr) (onUnwind : LLBCBlock) (rest : List LLBCStmt) :
        oracle.dropLowers place fnPtr .Conditional none →
        lookupBlock? blocks curBb =
          some { statements := consumed, terminator := .Goto nextBb, kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.Drop place fnPtr .Conditional onUnwind :: rest)
    | dropPrecise (kind : BbKind) (curBb dropBb afterBb nextBb retLoc : Nat) (uwOpt : Option Nat)
        (consumed rem finalPrefix placeDeadStmts uwDeads nextRem : List PolyStatement)
        (steps : List (List PolyStatement × PolyTerminator))
        (callee : PolyCallee) (arg : PolyArgumentExpr)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (place : LLBCPlace) (fnPtr : LLBCFnPtr) (onUnwind : LLBCBlock) (rest : List LLBCStmt) :
        oracle.dropPreciseWithStepsLowersWithLocals pfLocals place fnPtr steps (.StorageLive retLoc)
          callee arg retLoc placeDeadStmts uwDeads →
        isStorageDeadList placeDeadStmts = true →
        PrefixSplit blocks kind curBb consumed rem steps dropBb finalPrefix →
        lookupBlock? blocks dropBb =
          some { statements := finalPrefix ++ [.StorageLive retLoc]
                 terminator := .Call callee .Rust [arg] (.Local retLoc) (some afterBb) uwOpt
                 kind } →
        lookupBlock? blocks afterBb =
          some { statements := .StorageDead retLoc :: placeDeadStmts
                 terminator := .Goto nextBb
                 kind } →
        LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads →
        LowersToStmtList oracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Drop place fnPtr .Precise onUnwind :: rest)
    | dropPrecisePacked (kind : BbKind)
        (curBb dropBb directBb afterDirectBb stagedBb afterStagedBb nextBb retLoc tmpLoc : Nat)
        (uwDirectOpt uwStagedOpt : Option Nat)
        (consumed rem finalPrefix stagedStmts directDeadTail stagedDeadTail
          uwDirectDeads uwStagedDeads nextRem : List PolyStatement)
        (steps : List (List PolyStatement × PolyTerminator))
        (needStageCond : PolyValueExpr)
        (callee : PolyCallee) (directArg stagedArg : PolyArgumentExpr)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (place : LLBCPlace) (fnPtr : LLBCFnPtr) (onUnwind : LLBCBlock) (rest : List LLBCStmt) :
        oracle.dropPackedLowersWithLocals pfLocals place fnPtr steps needStageCond callee directArg retLoc
          stagedStmts stagedArg tmpLoc directDeadTail stagedDeadTail
          uwDirectDeads uwStagedDeads →
        isStorageDeadList directDeadTail = true →
        isStorageDeadList stagedDeadTail = true →
        PrefixSplit blocks kind curBb consumed rem steps dropBb finalPrefix →
        lookupBlock? blocks dropBb =
          some { statements := finalPrefix
                 terminator := .Switch needStageCond [(1, stagedBb)] directBb
                 kind } →
        lookupBlock? blocks directBb =
          some { statements := [.StorageLive retLoc]
                 terminator := .Call callee .Rust [directArg] (.Local retLoc)
                   (some afterDirectBb) uwDirectOpt
                 kind } →
        lookupBlock? blocks afterDirectBb =
          some { statements := .StorageDead retLoc :: directDeadTail
                 terminator := .Goto nextBb
                 kind } →
        lookupBlock? blocks stagedBb =
          some { statements := stagedStmts ++ [.StorageLive retLoc]
                 terminator := .Call callee .Rust [stagedArg] (.Local retLoc)
                   (some afterStagedBb) uwStagedOpt
                 kind } →
        lookupBlock? blocks afterStagedBb =
          some { statements := .StorageDead tmpLoc :: .StorageDead retLoc :: stagedDeadTail
                 terminator := .Goto nextBb
                 kind } →
        LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind uwDirectOpt uwDirectDeads →
        LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind uwStagedOpt uwStagedDeads →
        LowersToStmtList oracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Drop place fnPtr .Precise onUnwind :: rest)
    | assert (kind : BbKind) (curBb assertBb okTgt nextBb failBb : Nat)
        (consumed rem finalPrefix okDeads failStmts nextRem : List PolyStatement)
        (steps : List (List PolyStatement × PolyTerminator)) (cond : PolyValueExpr)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (data : LLBCAssertData) (onUnwind : LLBCBlock) (rest : List LLBCStmt) :
        oracle.assertWithStepsLowersWithLocals pfLocals data onUnwind steps cond okDeads failStmts →
        PrefixSplit blocks kind curBb consumed rem steps assertBb finalPrefix →
        lookupBlock? blocks assertBb =
          some { statements := finalPrefix
                 terminator := .Switch cond [(if data.expected then 1 else 0, okTgt)] failBb
                 kind } →
        lookupBlock? blocks failBb =
          some { statements := failStmts
                 terminator := .Intrinsic .Abort [] (.Local 0) none
                 kind } →
        isStorageDeadList failStmts = true →
        WrapOrDirect blocks kind okTgt nextBb okDeads →
        LowersToStmtList oracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Assert data onUnwind :: rest)
    | loop (kind : BbKind) (curBb headBb afterBb : Nat)
        (consumed headRem afterRem : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (body : LLBCBlock) (rest : List LLBCStmt) :
        lookupBlock? blocks curBb =
          some { statements := consumed, terminator := .Goto headBb, kind } →
        LowersToStmtList oracle blocks argCount pfLocals kind headBb [] headRem
          (exits.enterLoop afterBb headBb) .loopEntry body.statements →
        LowersToStmtList oracle blocks argCount pfLocals kind afterBb [] afterRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.Loop body :: rest)
    | loopDiverge (kind : BbKind) (curBb headBb brkBb : Nat)
        (consumed headRem : List PolyStatement)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (body : LLBCBlock) (rest : List LLBCStmt) :
        lookupBlock? blocks curBb =
          some { statements := consumed, terminator := .Goto headBb, kind } →
        (∀ n, exits.normal = some n → brkBb = n) →
        noBreakAtDepth 0 body = true →
        LowersToStmtList oracle blocks argCount pfLocals kind headBb [] headRem
          (exits.enterLoop brkBb headBb) .loopEntry body.statements →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed [] exits ft
          (.Loop body :: rest)
    | switch (kind : BbKind) (curBb swBb fbTgt joinBb : Nat)
        (consumed rem finalPrefix fbDeads joinRem : List PolyStatement)
        (caseDeads : List (List PolyStatement))
        (steps : List (List PolyStatement × PolyTerminator))
        (scrut : PolyValueExpr) (cases casePairs : List (Int × Nat)) (branchBbs : List Nat)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (data : LLBCSwitchData) (branches : List LLBCBlock) (rest : List LLBCStmt) :
        oracle.switchWithStepsLowersWithLocals pfLocals data branches steps scrut casePairs (fbDeads :: caseDeads) →
        PrefixSplit blocks kind curBb consumed rem steps swBb finalPrefix →
        lookupBlock? blocks swBb =
          some { statements := finalPrefix, terminator := .Switch scrut cases fbTgt, kind } →
        SwitchCasesMatch blocks kind branchBbs casePairs cases caseDeads →
        (∃ fbBb, branchBbs[data.fallback]? = some fbBb ∧ WrapOrDirect blocks kind fbTgt fbBb fbDeads) →
        LowersToBranches oracle blocks argCount pfLocals kind branchBbs
          (exits.withNormal (some joinBb)) .normal branches →
        LowersToStmtList oracle blocks argCount pfLocals kind joinBb [] joinRem exits ft.afterStep rest →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Switch data branches :: rest)
    | switchDiverge (kind : BbKind) (curBb swBb fbTgt : Nat)
        (consumed rem finalPrefix fbDeads : List PolyStatement)
        (caseDeads : List (List PolyStatement))
        (steps : List (List PolyStatement × PolyTerminator))
        (scrut : PolyValueExpr) (cases casePairs : List (Int × Nat)) (branchBbs : List Nat)
        (exits : PolyStructuredExits) (ft : FallthroughKind)
        (data : LLBCSwitchData) (branches : List LLBCBlock) (rest : List LLBCStmt) :
        oracle.switchWithStepsLowersWithLocals pfLocals data branches steps scrut casePairs (fbDeads :: caseDeads) →
        PrefixSplit blocks kind curBb consumed rem steps swBb finalPrefix →
        lookupBlock? blocks swBb =
          some { statements := finalPrefix, terminator := .Switch scrut cases fbTgt, kind } →
        SwitchCasesMatch blocks kind branchBbs casePairs cases caseDeads →
        (∃ fbBb, branchBbs[data.fallback]? = some fbBb ∧ WrapOrDirect blocks kind fbTgt fbBb fbDeads) →
        LowersToBranches oracle blocks argCount pfLocals kind branchBbs
          (if rest.isEmpty then exits else exits.withNormal none)
          (if rest.isEmpty then ft.afterStep else .diverge)
          branches →
        LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Switch data branches :: rest)

  /-- Pairwise lowering of `Switch` branch blocks against their target `Nat` block IDs. -/
  inductive LowersToBranches (oracle : LoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
      (pfLocals : List (Nat × PolyTyId)) :
      BbKind → List Nat → PolyStructuredExits → FallthroughKind → List LLBCBlock → Prop where
    | nil (kind : BbKind) (exits : PolyStructuredExits) (ft : FallthroughKind) :
        LowersToBranches oracle blocks argCount pfLocals kind [] exits ft []
    | cons (kind : BbKind) (brBb : Nat) (branchBbs : List Nat)
        (brRem : List PolyStatement) (exits : PolyStructuredExits) (ft : FallthroughKind)
        (br : LLBCBlock) (branches : List LLBCBlock) :
        LowersToStmtList oracle blocks argCount pfLocals kind brBb [] brRem exits ft br.statements →
        LowersToBranches oracle blocks argCount pfLocals kind branchBbs exits ft branches →
        LowersToBranches oracle blocks argCount pfLocals kind (brBb :: branchBbs) exits ft (br :: branches)

  /-- Unwind block lowering for `onUnwind` on `Call` / `Drop`, tracking `uwDeads`. -/
  inductive LowersToUnwind (oracle : LoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
      (pfLocals : List (Nat × PolyTyId)) :
      BbKind → PolyStructuredExits → LLBCBlock → Option Nat → List PolyStatement → Prop where
    | empty (kind : BbKind) (exits : PolyStructuredExits) (onUnwind : LLBCBlock) :
        onUnwind.statements = [] →
        LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind none []
    | some (kind : BbKind) (uwTgt uwBb : Nat) (uwRem uwDeads : List PolyStatement)
        (exits : PolyStructuredExits) (onUnwind : LLBCBlock) :
        onUnwind.statements ≠ [] →
        WrapOrDirect blocks (uwKind kind) uwTgt uwBb uwDeads →
        LowersToStmtList oracle blocks argCount pfLocals (uwKind kind) uwBb [] uwRem
          (exits.withNormal none) .resume onUnwind.statements →
        LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind (some uwTgt) uwDeads
end

/-- Lowering of a single `MiniRust.LLBC.Statement` starting at `(curBb, consumed, rem)`. -/
def LowersToStmt (oracle : LoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
    (kind : BbKind) (curBb : Nat) (consumed rem : List PolyStatement)
    (exits : PolyStructuredExits) (s : LLBCStmt)
    (pfLocals : List (Nat × PolyTyId) := []) : Prop :=
  LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits .normal [s]

/-- Lowering of a `MiniRust.LLBC.Block` from `(entryBb, [])` to `exits`. -/
def LowersToBlock (oracle : LoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
    (kind : BbKind) (entryBb : Nat) (exits : PolyStructuredExits)
    (ft : FallthroughKind) (blk : LLBCBlock)
    (pfLocals : List (Nat × PolyTyId) := []) : Prop :=
  ∃ rem, LowersToStmtList oracle blocks argCount pfLocals kind entryBb [] rem exits ft blk.statements

/-- Top-level lowering relation between a structured `MiniRust.LLBC.FunDecl` and a
    lowered `MiniRust.Poly.PolyFunction`. -/
def LowersToFun (oracle : LoweringOracle) (fd : LLBCFunDecl) (pf : PolyFunction) : Prop :=
  ∃ sb rem0,
    fd.body = some sb ∧
    pf.id = fd.id ∧
    pf.name = fd.itemMeta.name ∧
    pf.safety = (if fd.signature.isUnsafe then .Unsafe else .Safe) ∧
    pf.numTypeVars = fd.generics.numTypes ∧
    pf.numConstVars = fd.generics.numConsts ∧
    pf.numTraitClauses = fd.generics.numTraitClauses ∧
    pf.args = (List.range sb.argCount).map (· + 1) ∧
    pf.ret = 0 ∧
    pf.start = 0 ∧
    abiMatchesCc fd.signature.abi pf.callingConvention = true ∧
    LowersToStmtList oracle pf.blocks sb.argCount pf.locals .Regular pf.start
      (entryValidateStmts sb.argCount) rem0 PolyStructuredExits.empty .ret sb.body.statements ∧
    pf.specialOp? = none ∧
    pf.implicitWrites = !fd.itemMeta.noWritable ∧
    oracle.localsLowers sb.locals pf.locals ∧
    pf.constInitKind = .None ∧
    pf.promotedLocals = [] ∧
    ((∀ p ∈ pf.blocks, p.1 < UInt32.size) ∧ (pf.blocks.map Prod.fst).Nodup) ∧
    ((∀ p ∈ pf.locals, p.1 < UInt32.size) ∧ (pf.locals.map Prod.fst).Nodup) ∧
    (∀ lid ∈ polyBlocksLocalIds pf.blocks, lid < UInt32.size) ∧
    sb.argCount + 1 ≤ UInt32.size ∧
    oracle.blocksHygiene sb.argCount sb.locals pf.locals pf.blocks

theorem LowersToFun.start_eq {oracle : LoweringOracle} {fd : LLBCFunDecl} {pf : PolyFunction}
    (h : LowersToFun oracle fd pf) : pf.start = 0 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hstart, _, _⟩
  exact hstart

theorem LowersToFun.specialOp_eq_none {oracle : LoweringOracle} {fd : LLBCFunDecl} {pf : PolyFunction}
    (h : LowersToFun oracle fd pf) : pf.specialOp? = none := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsop, _⟩
  exact hsop

theorem LowersToFun.implicitWrites_eq {oracle : LoweringOracle} {fd : LLBCFunDecl} {pf : PolyFunction}
    (h : LowersToFun oracle fd pf) : pf.implicitWrites = !fd.itemMeta.noWritable := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hiw, _⟩
  exact hiw

theorem LowersToFun.localsLowers_holds {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) :
    ∃ sb, fd.body = some sb ∧ oracle.localsLowers sb.locals pf.locals := by
  rcases h with ⟨sb, _, hbody, _, _, _, _, _, _, _, _, _, _, _, _, _, hloc, _, _⟩
  exact ⟨sb, hbody, hloc⟩

theorem LowersToFun.constInitKind_eq_none {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) : pf.constInitKind = .None := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcik, _⟩
  exact hcik

theorem LowersToFun.promotedLocals_eq_nil {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) : pf.promotedLocals = [] := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprom, _⟩
  exact hprom

theorem LowersToFun.start_lt_uint32 {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) : pf.start < UInt32.size := by
  rw [h.start_eq]
  decide

theorem LowersToFun.blockIds_valid {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) :
    (∀ p ∈ pf.blocks, p.1 < UInt32.size) ∧ (pf.blocks.map Prod.fst).Nodup := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbids, _⟩
  exact hbids

theorem LowersToFun.localIds_valid {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) :
    ((∀ p ∈ pf.locals, p.1 < UInt32.size) ∧ (pf.locals.map Prod.fst).Nodup) ∧
    (∀ lid ∈ polyBlocksLocalIds pf.blocks, lid < UInt32.size) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlids, hblids, _⟩
  exact ⟨hlids, hblids⟩

theorem LowersToFun.args_lt_uint32 {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) :
    ∀ a ∈ pf.args, a < UInt32.size := by
  rcases h with ⟨sb, _, _, _, _, _, _, _, _, hargs, _, _, _, _, _, _, _, _, _, _, _, _, hargb, _⟩
  intro a ha
  rw [hargs] at ha
  simp only [List.mem_map, List.mem_range] at ha
  rcases ha with ⟨k, hk, rfl⟩
  omega

theorem LowersToFun.blocksHygiene_holds {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) :
    ∃ sb, fd.body = some sb ∧ oracle.blocksHygiene sb.argCount sb.locals pf.locals pf.blocks := by
  rcases h with ⟨sb, _, hbody, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhyg⟩
  exact ⟨sb, hbody, hhyg⟩

/-! ### Soundness: `LowersToStmtList` / `LowersToBlock` / `LowersToFun` induce `PolyStructured` -/

mutual
  theorem LowersToStmtList.toPolyStructured_adapt {oracle : LoweringOracle} {blocks : PolyBlockMap}
      {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {curBb : Nat}
      {consumed rem : List PolyStatement}
      {ex1 : PolyStructuredExits} {ft : FallthroughKind} {stmts : List LLBCStmt}
      (h : LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem ex1 ft stmts)
      (ex2 : PolyStructuredExits) (skips : List Nat)
      (hret : ex1.ret = ex2.ret)
      (habort : ex1.abort = ex2.abort)
      (hcont : ex1.cont = ex2.cont)
      (hnorm : ft ≠ .diverge → ex1.normal = ex2.normal)
      (hbrk : ∀ i, i ∉ skips → ex1.brk[i]? = ex2.brk[i]?)
      (hnb : ∀ d ∈ skips, noBreakAtDepthStmts d stmts = true) :
      PolyStructuredAux blocks ft.allowEmpty skips curBb ex2 := by
    match h with
    | .fallthroughNormal _ _ nextBb _ _ hnorm1 hor =>
      have hnorm2 : ex2.normal = some nextBb := by
        rw [← hnorm (by decide), hnorm1]
      rcases hor with ⟨rfl, rfl⟩ | hblk
      · exact .empty skips curBb ex2 hnorm2
      · exact .stmts true skips curBb nextBb consumed kind ex2 hblk hnorm2
    | .fallthroughLoopEntry _ _ nextBb _ _ hnorm1 hblk =>
      have hnorm2 : ex2.normal = some nextBb := by
        rw [← hnorm (by decide), hnorm1]
      exact .stmts false skips curBb nextBb consumed kind ex2 hblk hnorm2
    | .fallthroughRet _ _ _ _ hblk =>
      cases kind
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by decide : (BbKind.Regular == .Regular) = true) h)] at hblk
        exact .ret FallthroughKind.ret.allowEmpty skips curBb consumed .Regular ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort FallthroughKind.ret.allowEmpty skips curBb consumed .Cleanup (.Local 0) ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort FallthroughKind.ret.allowEmpty skips curBb consumed .Catch (.Local 0) ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort FallthroughKind.ret.allowEmpty skips curBb consumed .Terminate (.Local 0) ex2 hblk
    | .fallthroughResume _ _ _ _ hblk =>
      cases kind
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort FallthroughKind.resume.allowEmpty skips curBb consumed .Regular (.Local 0) ex2 hblk
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by decide : (BbKind.Cleanup == .Cleanup) = true) h)] at hblk
        exact .resumeUnwind FallthroughKind.resume.allowEmpty skips curBb consumed .Cleanup ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort FallthroughKind.resume.allowEmpty skips curBb consumed .Catch (.Local 0) ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort FallthroughKind.resume.allowEmpty skips curBb consumed .Terminate (.Local 0) ex2 hblk
    | .basic _ _ _ _ _ _ _ _ _ rest _ _ hrest =>
      have hnb' : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, Bool.and_eq_true] at hs
        exact hs.2
      exact LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont hnorm hbrk hnb'
    | .basicSplit _ _ finalBb _ _ _ _ _ _ _ _ _ rest _ _ hchain hrest =>
      have hnb' : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, Bool.and_eq_true] at hs
        exact hs.2
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnb'
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      exact match hchain with
        | .cons bb nextMid _ consumed stepStmts stepTerm restSteps hblk hcontS hrestC =>
          PolyStructuredAux.ofContinuingTerm hblk hcontS
            (hrestC.toPolyStructuredAux hrestPoly)
    | .ret _ _ _ _ _ _ hblk =>
      cases kind
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by decide : (BbKind.Regular == .Regular) = true) h)] at hblk
        exact .ret ft.allowEmpty skips curBb consumed .Regular ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort ft.allowEmpty skips curBb consumed .Cleanup (.Local 0) ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort ft.allowEmpty skips curBb consumed .Catch (.Local 0) ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort ft.allowEmpty skips curBb consumed .Terminate (.Local 0) ex2 hblk
    | .ub _ _ _ _ _ _ hblk =>
      exact .unreachable ft.allowEmpty skips curBb consumed kind ex2 hblk
    | .uwResume _ _ _ _ _ _ hblk =>
      cases kind
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort ft.allowEmpty skips curBb consumed .Regular (.Local 0) ex2 hblk
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by decide : (BbKind.Cleanup == .Cleanup) = true) h)] at hblk
        exact .resumeUnwind ft.allowEmpty skips curBb consumed .Cleanup ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort ft.allowEmpty skips curBb consumed .Catch (.Local 0) ex2 hblk
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hblk
        exact .abort ft.allowEmpty skips curBb consumed .Terminate (.Local 0) ex2 hblk
    | .uwTerminate _ _ _ _ _ _ _ hblk =>
      exact .abort ft.allowEmpty skips curBb consumed kind (.Local 0) ex2 hblk
    | .brk _ _ depth target _ _ _ _ hget hblk =>
      have hnot : depth ∉ skips := by
        intro hmem
        have hs := hnb depth hmem
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt] at hs
      have hget2 : ex2.brk[depth]? = some target := by
        rw [← hbrk depth hnot]; exact hget
      exact .brk ft.allowEmpty skips curBb consumed kind depth target ex2 hnot hblk hget2
    | .cont _ _ depth target _ _ _ _ hget hblk =>
      have hget2 : ex2.cont[depth]? = some target := by
        rw [← hcont]; exact hget
      exact .cont ft.allowEmpty skips curBb consumed kind depth target ex2 hblk hget2
    | .panic _ _ _ _ _ _ _ _ hblk =>
      exact .abort ft.allowEmpty skips curBb consumed kind (.Local 0) ex2 hblk
    | .call _ _ callBb nextTgt nextBb _ _ _ finalPrefix preStmts _ _ _ _ callee cc args retPlace
        _ _ _ _ onUnwind rest _ hp hblk hw huw hrest =>
      have hnbU : ∀ d ∈ skips, noBreakAtDepth d onUnwind = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.1
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.2
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      refine hp.toPolyStructuredAux (.call ft.allowEmpty skips callBb (finalPrefix ++ preStmts)
        kind callee cc args retPlace (some nextTgt) _ ex2 hblk ?_ ?_)
      · intro b hb; cases hb
        exact hw.toPolyStructuredAux hrestPoly
      · exact LowersToUnwind.toPolyStructured_adapt huw ex2 skips hret habort hcont hbrk hnbU
    | .callIndirect _ _ callBb nextTgt nextBb _ _ _ finalPrefix preStmts _ _ _ _ fnVal cc args
        retPlace _ _ _ _ onUnwind rest _ hp hblk hw huw hrest =>
      have hnbU : ∀ d ∈ skips, noBreakAtDepth d onUnwind = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.1
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.2
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      refine hp.toPolyStructuredAux (.callIndirect ft.allowEmpty skips callBb
        (finalPrefix ++ preStmts) kind fnVal cc args retPlace (some nextTgt) _ ex2 hblk ?_ ?_)
      · intro b hb; cases hb
        exact hw.toPolyStructuredAux hrestPoly
      · exact LowersToUnwind.toPolyStructured_adapt huw ex2 skips hret habort hcont hbrk hnbU
    | .dropCond _ _ nextBb _ _ _ _ _ _ _ rest _ hblk hrest =>
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, Bool.and_eq_true] at hs
        exact hs.2
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      exact .seq ft.allowEmpty skips curBb nextBb ex2
        (.stmts ft.allowEmpty skips curBb nextBb consumed kind (ex2.withNormal (some nextBb)) hblk rfl)
        hrestPoly
    | .dropPrecise _ _ dropBb afterBb nextBb retLoc _ _ _ finalPrefix placeDeadStmts _ _ _
        callee arg _ _ _ _ onUnwind rest _ _ hp hblk hafter huw hrest =>
      have hnbU : ∀ d ∈ skips, noBreakAtDepth d onUnwind = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.1
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.2
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      refine hp.toPolyStructuredAux (.call ft.allowEmpty skips dropBb
        (finalPrefix ++ [.StorageLive retLoc]) kind callee .Rust [arg] (.Local retLoc)
        (some afterBb) _ ex2 hblk ?_ ?_)
      · intro b hb; cases hb
        exact .seq true skips afterBb nextBb ex2
          (.stmts true skips afterBb nextBb (.StorageDead retLoc :: placeDeadStmts) kind
            (ex2.withNormal (some nextBb)) hafter rfl)
          hrestPoly
      · exact LowersToUnwind.toPolyStructured_adapt huw ex2 skips hret habort hcont hbrk hnbU
    | .dropPrecisePacked _ _ dropBb directBb afterDirectBb stagedBb afterStagedBb nextBb
        retLoc tmpLoc uwDirectOpt uwStagedOpt _ _ finalPrefix stagedStmts directDeadTail
        stagedDeadTail _ _ _ _ needStageCond callee directArg stagedArg _ _ _ _
        onUnwind rest _ _ _ hp hdrop hdirect hafterD hstaged hafterS huwD huwS hrest =>
      have hnbU : ∀ d ∈ skips, noBreakAtDepth d onUnwind = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.1
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.2
      have hafterPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hafterPoly
      have hdirectPoly : PolyStructuredAux blocks true skips directBb ex2 := by
        refine .call true skips directBb [.StorageLive retLoc] kind callee .Rust [directArg] (.Local retLoc)
          (some afterDirectBb) uwDirectOpt ex2 hdirect ?_ ?_
        · intro b hb; cases hb
          exact .seq true skips afterDirectBb nextBb ex2
            (.stmts true skips afterDirectBb nextBb (.StorageDead retLoc :: directDeadTail) kind
              (ex2.withNormal (some nextBb)) hafterD rfl)
            hafterPoly
        · exact LowersToUnwind.toPolyStructured_adapt huwD ex2 skips hret habort hcont hbrk hnbU
      have hstagedPoly : PolyStructuredAux blocks true skips stagedBb ex2 := by
        refine .call true skips stagedBb (stagedStmts ++ [.StorageLive retLoc]) kind callee .Rust
          [stagedArg] (.Local retLoc) (some afterStagedBb) uwStagedOpt ex2 hstaged ?_ ?_
        · intro b hb; cases hb
          exact .seq true skips afterStagedBb nextBb ex2
            (.stmts true skips afterStagedBb nextBb
              (.StorageDead tmpLoc :: .StorageDead retLoc :: stagedDeadTail) kind
              (ex2.withNormal (some nextBb)) hafterS rfl)
            hafterPoly
        · exact LowersToUnwind.toPolyStructured_adapt huwS ex2 skips hret habort hcont hbrk hnbU
      refine hp.toPolyStructuredAux (.switch ft.allowEmpty skips dropBb finalPrefix kind
        needStageCond [(1, stagedBb)] directBb ex2 hdrop ?_ hdirectPoly)
      intro p hpMem
      cases hpMem with
      | head => exact hstagedPoly
      | tail _ hpTail => cases hpTail
    | .assert _ _ assertBb okTgt nextBb failBb _ _ finalPrefix _ failStmts _ _ cond _ _ data _
        rest _ hp hblk hfail _ hw hrest =>
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, Bool.and_eq_true] at hs
        exact hs.2
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      exact hp.toPolyStructuredAux (.assert ft.allowEmpty skips assertBb okTgt failBb
        finalPrefix kind cond data.expected failStmts kind (.Local 0) ex2 hblk hfail
        (hw.toPolyStructuredAux hrestPoly))
    | .loop _ _ headBb afterBb _ _ _ _ _ body rest hblk hbody hrest =>
      have hnbB : ∀ d ∈ skips.map (· + 1), noBreakAtDepthStmts d body.statements = true := by
        intro d hd
        rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
        have hs := hnb d0 hd0
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        rcases body with ⟨bstmts⟩
        exact hs.1
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, Bool.and_eq_true] at hs
        exact hs.2
      have hbrkB : ∀ i, i ∉ skips.map (· + 1) →
          (ex1.enterLoop afterBb headBb).brk[i]? = (ex2.enterLoop afterBb headBb).brk[i]? := by
        intro i hi
        cases i with
        | zero => rfl
        | succ j =>
          have hj : j ∉ skips := fun hm => hi (List.mem_map.mpr ⟨j, hm, rfl⟩)
          simpa using hbrk j hj
      have hbodyPoly := LowersToStmtList.toPolyStructured_adapt hbody (ex2.enterLoop afterBb headBb)
        (skips.map (· + 1)) hret habort (by simp [hcont]) (fun _ => rfl) hbrkB hnbB
      have hloop : PolyStructuredAux blocks true skips headBb (ex2.withNormal (some afterBb)) :=
        .loop true skips headBb afterBb (ex2.withNormal (some afterBb))
          (fun _ h => Option.some.inj h)
          (by simpa [PolyStructuredExits.withNormal] using hbodyPoly)
      have hto : PolyStructuredAux blocks ft.allowEmpty skips curBb (ex2.withNormal (some afterBb)) :=
        .seq ft.allowEmpty skips curBb headBb (ex2.withNormal (some afterBb))
          (.stmts ft.allowEmpty skips curBb headBb consumed kind (ex2.withNormal (some headBb)) hblk rfl)
          hloop
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      exact .seq ft.allowEmpty skips curBb afterBb ex2 hto hrestPoly
    | .loopDiverge _ _ headBb brkBb _ _ _ _ body _ hblk hbrk0 hno hbody =>
      let brkBb' : Nat := match ft with | .diverge => ex2.normal.getD brkBb | _ => brkBb
      have hbrk2 : ∀ n, ex2.normal = some n → brkBb' = n := by
        intro n hn
        cases ft with
        | diverge => simp [brkBb', hn]
        | normal => exact hbrk0 n (by rw [hnorm (by decide)]; exact hn)
        | loopEntry => exact hbrk0 n (by rw [hnorm (by decide)]; exact hn)
        | ret => exact hbrk0 n (by rw [hnorm (by decide)]; exact hn)
        | resume => exact hbrk0 n (by rw [hnorm (by decide)]; exact hn)
      have hnbB : ∀ d ∈ (0 :: skips.map (· + 1)), noBreakAtDepthStmts d body.statements = true := by
        intro d hd
        cases hd with
        | head =>
          rcases body with ⟨bstmts⟩
          exact hno
        | tail _ hmem =>
          rcases List.mem_map.mp hmem with ⟨d0, hd0, rfl⟩
          have hs := hnb d0 hd0
          simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
          rcases body with ⟨bstmts⟩
          exact hs.1
      have hbrkB : ∀ i, i ∉ (0 :: skips.map (· + 1)) →
          (ex1.enterLoop brkBb headBb).brk[i]? = (ex2.enterLoop brkBb' headBb).brk[i]? := by
        intro i hi
        cases i with
        | zero => exact absurd (List.Mem.head _) hi
        | succ j =>
          have hj : j ∉ skips := fun hm => hi (List.Mem.tail _ (List.mem_map.mpr ⟨j, hm, rfl⟩))
          simpa using hbrk j hj
      have hbodyPoly := LowersToStmtList.toPolyStructured_adapt hbody (ex2.enterLoop brkBb' headBb)
        (0 :: skips.map (· + 1)) hret habort (by simp [hcont]) (fun _ => rfl) hbrkB hnbB
      have hsub : ∀ x, x ∈ (if ex2.normal.isNone then [0] else []) ++ skips.map (· + 1) →
          x ∈ (0 :: skips.map (· + 1)) := by
        intro x hx
        by_cases hn : ex2.normal.isNone = true
        · simp only [hn, ↓reduceIte, List.cons_append, List.nil_append] at hx
          exact hx
        · simp only [hn, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hx
          exact List.Mem.tail _ hx
      have hloop : PolyStructuredAux blocks true skips headBb ex2 :=
        .loop true skips headBb brkBb' ex2 hbrk2 (hbodyPoly.weaken_disabledBrks hsub)
      exact .seq ft.allowEmpty skips curBb headBb ex2
        (.stmts ft.allowEmpty skips curBb headBb consumed kind (ex2.withNormal (some headBb)) hblk rfl)
        hloop
    | .switch _ _ swBb fbTgt joinBb _ _ finalPrefix _ _ _ _ scrut cases casePairs branchBbs
        _ _ _ branches rest _ hp hblk hcm hfb hbrs hrest =>
      have hnbB : ∀ d ∈ skips, noBreakAtDepthBlocks d branches = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.1
      have hnbR : ∀ d ∈ skips, noBreakAtDepthStmts d rest = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, Bool.and_eq_true] at hs
        exact hs.2
      have hbrsPoly := LowersToBranches.toPolyStructured_adapt hbrs (ex2.withNormal (some joinBb))
        skips hret habort hcont (fun _ => rfl) (fun i hi => by simpa using hbrk i hi) hnbB
      have hcases : ∀ c ∈ cases, PolyStructuredAux blocks true skips c.2 (ex2.withNormal (some joinBb)) :=
        hcm.toPolyStructuredAux hbrsPoly
      rcases hfb with ⟨fbBb, hgetFb, hwFb⟩
      have hfbPoly : PolyStructuredAux blocks true skips fbTgt (ex2.withNormal (some joinBb)) :=
        hwFb.toPolyStructuredAux (hbrsPoly fbBb (listGetElem?_mem hgetFb))
      have hsw : PolyStructuredAux blocks ft.allowEmpty skips swBb (ex2.withNormal (some joinBb)) :=
        .switch ft.allowEmpty skips swBb finalPrefix kind scrut cases fbTgt
          (ex2.withNormal (some joinBb)) hblk hcases hfbPoly
      have hrestPoly := LowersToStmtList.toPolyStructured_adapt hrest ex2 skips hret habort hcont
        (fun hne => hnorm (FallthroughKind.afterStep_ne_diverge hne)) hbrk hnbR
      simp only [FallthroughKind.allowEmpty_afterStep] at hrestPoly
      exact hp.toPolyStructuredAux
        (.seq ft.allowEmpty skips swBb joinBb ex2 hsw hrestPoly)
    | .switchDiverge _ _ swBb fbTgt _ _ finalPrefix _ _ _ scrut cases casePairs branchBbs
        _ _ _ branches rest _ hp hblk hcm hfb hbrs =>
      have hnbB : ∀ d ∈ skips, noBreakAtDepthBlocks d branches = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthStmts, noBreakAtDepthStmt, Bool.and_eq_true] at hs
        exact hs.1
      have hbrsPoly : ∀ b ∈ branchBbs, PolyStructuredAux blocks true skips b ex2 := by
        by_cases hre : rest.isEmpty = true
        · have hb0 := LowersToBranches.toPolyStructured_adapt hbrs ex2 skips
            (by simpa [hre] using hret) (by simpa [hre] using habort)
            (by simpa [hre] using hcont)
            (fun hne => by
              simp only [hre, ↓reduceIte] at hne ⊢
              exact hnorm (FallthroughKind.afterStep_ne_diverge hne))
            (fun i hi => by simpa [hre] using hbrk i hi) hnbB
          intro b hb
          have hb1 := hb0 b hb
          simp only [hre, ↓reduceIte, FallthroughKind.allowEmpty_afterStep] at hb1
          exact hb1
        · have hreF : rest.isEmpty = false := Bool.eq_false_iff.mpr hre
          have hb0 := LowersToBranches.toPolyStructured_adapt hbrs ex2 skips
            (by simpa [hreF] using hret) (by simpa [hreF] using habort)
            (by simpa [hreF] using hcont)
            (fun hne => absurd (by simp [hreF]) hne)
            (fun i hi => by simpa [hreF] using hbrk i hi) hnbB
          intro b hb
          have hb1 := hb0 b hb
          simpa [hreF] using hb1
      have hcases : ∀ c ∈ cases, PolyStructuredAux blocks true skips c.2 ex2 :=
        hcm.toPolyStructuredAux hbrsPoly
      rcases hfb with ⟨fbBb, hgetFb, hwFb⟩
      have hfbPoly : PolyStructuredAux blocks true skips fbTgt ex2 :=
        hwFb.toPolyStructuredAux (hbrsPoly fbBb (listGetElem?_mem hgetFb))
      exact hp.toPolyStructuredAux
        (.switch ft.allowEmpty skips swBb finalPrefix kind scrut cases fbTgt ex2 hblk hcases hfbPoly)

  theorem LowersToBranches.toPolyStructured_adapt {oracle : LoweringOracle} {blocks : PolyBlockMap}
      {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {branchBbs : List Nat}
      {ex1 : PolyStructuredExits} {ft : FallthroughKind} {branches : List LLBCBlock}
      (h : LowersToBranches oracle blocks argCount pfLocals kind branchBbs ex1 ft branches)
      (ex2 : PolyStructuredExits) (skips : List Nat)
      (hret : ex1.ret = ex2.ret)
      (habort : ex1.abort = ex2.abort)
      (hcont : ex1.cont = ex2.cont)
      (hnorm : ft ≠ .diverge → ex1.normal = ex2.normal)
      (hbrk : ∀ i, i ∉ skips → ex1.brk[i]? = ex2.brk[i]?)
      (hnb : ∀ d ∈ skips, noBreakAtDepthBlocks d branches = true) :
      ∀ b ∈ branchBbs, PolyStructuredAux blocks ft.allowEmpty skips b ex2 := by
    match h with
    | .nil _ _ _ =>
      intro b hb; cases hb
    | .cons _ brBb restBbs _ _ _ br restBrs hhead htail =>
      have hnbH : ∀ d ∈ skips, noBreakAtDepthStmts d br.statements = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthBlocks, Bool.and_eq_true] at hs
        rcases br with ⟨bstmts⟩
        exact hs.1
      have hnbT : ∀ d ∈ skips, noBreakAtDepthBlocks d restBrs = true := by
        intro d hd
        have hs := hnb d hd
        simp [noBreakAtDepthBlocks, Bool.and_eq_true] at hs
        exact hs.2
      intro b hb
      cases hb with
      | head =>
        exact LowersToStmtList.toPolyStructured_adapt hhead ex2 skips hret habort hcont hnorm hbrk hnbH
      | tail _ hb' =>
        exact LowersToBranches.toPolyStructured_adapt htail ex2 skips hret habort hcont hnorm hbrk hnbT b hb'

  theorem LowersToUnwind.toPolyStructured_adapt {oracle : LoweringOracle} {blocks : PolyBlockMap}
      {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
      {ex1 : PolyStructuredExits}
      {onUnwind : LLBCBlock} {uwOpt : Option Nat} {uwDeads : List PolyStatement}
      (h : LowersToUnwind oracle blocks argCount pfLocals kind ex1 onUnwind uwOpt uwDeads)
      (ex2 : PolyStructuredExits) (skips : List Nat)
      (hret : ex1.ret = ex2.ret)
      (habort : ex1.abort = ex2.abort)
      (hcont : ex1.cont = ex2.cont)
      (hbrk : ∀ i, i ∉ skips → ex1.brk[i]? = ex2.brk[i]?)
      (hnb : ∀ d ∈ skips, noBreakAtDepth d onUnwind = true) :
      ∀ uwTgt, uwOpt = some uwTgt → PolyStructuredAux blocks true skips uwTgt (ex2.withNormal none) := by
    match h with
    | .empty _ _ _ _ =>
      intro _ hu; cases hu
    | .some _ _ uwBb _ _ _ _ _ hw hbody =>
      have hnb' : ∀ d ∈ skips, noBreakAtDepthStmts d onUnwind.statements = true := by
        intro d hd
        rcases onUnwind with ⟨ustmts⟩
        exact hnb d hd
      intro uwTgt hu; cases hu
      have hbodyPoly := LowersToStmtList.toPolyStructured_adapt hbody (ex2.withNormal none) skips
        hret habort hcont (fun _ => rfl) (fun i hi => by simpa using hbrk i hi) hnb'
      exact hw.toPolyStructuredAux hbodyPoly
end

theorem LowersToStmtList.toPolyStructured {oracle : LoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {curBb : Nat}
    {consumed rem : List PolyStatement}
    {exits : PolyStructuredExits} {ft : FallthroughKind} {stmts : List LLBCStmt}
    (h : LowersToStmtList oracle blocks argCount pfLocals kind curBb consumed rem exits ft stmts) :
    PolyStructured blocks curBb exits :=
  (LowersToStmtList.toPolyStructured_adapt h exits [] rfl rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ hm => nomatch hm)).weaken_allowEmpty

theorem LowersToBranches.toPolyStructured {oracle : LoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {branchBbs : List Nat}
    {exits : PolyStructuredExits} {ft : FallthroughKind} {branches : List LLBCBlock}
    (h : LowersToBranches oracle blocks argCount pfLocals kind branchBbs exits ft branches) :
    ∀ b ∈ branchBbs, PolyStructured blocks b exits := fun b hb =>
  (LowersToBranches.toPolyStructured_adapt h exits [] rfl rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ hm => nomatch hm) b hb).weaken_allowEmpty

theorem LowersToUnwind.toPolyStructured {oracle : LoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {exits : PolyStructuredExits}
    {onUnwind : LLBCBlock} {uwOpt : Option Nat} {uwDeads : List PolyStatement}
    (h : LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads) :
    ∀ uwTgt, uwOpt = Option.some uwTgt → PolyStructured blocks uwTgt (exits.withNormal none) :=
  LowersToUnwind.toPolyStructured_adapt h exits [] rfl rfl rfl
    (fun _ _ => rfl) (fun _ hm => nomatch hm)


theorem LowersToBlock.toPolyStructured {oracle : LoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {kind : BbKind} {entryBb : Nat} {exits : PolyStructuredExits}
    {ft : FallthroughKind} {blk : LLBCBlock} {pfLocals : List (Nat × PolyTyId)}
    (h : LowersToBlock oracle blocks argCount kind entryBb exits ft blk pfLocals) :
    PolyStructured blocks entryBb exits := by
  rcases h with ⟨_, hstmts⟩
  exact hstmts.toPolyStructured

theorem LowersToFun.toPolyStructured {oracle : LoweringOracle} {fd : LLBCFunDecl}
    {pf : PolyFunction} (h : LowersToFun oracle fd pf) :
    PolyStructured pf.blocks pf.start PolyStructuredExits.empty := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstmts, _, _, _⟩
  exact hstmts.toPolyStructured

/-! ## Section 4: Decidable Validators & Kernel Soundness Proofs -/

/-! ### Part 4A: `PolyStructCert`, `checkPolyStructured`, and `buildPolyStructCert?` -/

/-- Structural certificate witnessing a `PolyStructured` decomposition of a `PolyBlockMap`. -/
inductive PolyStructCert where
  | empty
  | stmts (next : Nat)
  | seq (mid : Nat) (c1 c2 : PolyStructCert)
  | switch (branches : List PolyStructCert) (fallback : PolyStructCert)
  | loop (header brkBb : Nat) (body : PolyStructCert)
  | brk (depth target : Nat)
  | cont (depth target : Nat)
  | ret
  | retGoto (retBb : Nat)
  | abort
  | abortGoto (abortBb : Nat)
  | unreachable
  | resumeUnwind
  | call (next? : Option PolyStructCert) (unwind? : Option PolyStructCert)
  | callIndirect (next? : Option PolyStructCert) (unwind? : Option PolyStructCert)
  | intrinsic (next? : Option PolyStructCert)
  | assert (okBb failBb : Nat) (okCert : PolyStructCert)
  deriving Repr, Inhabited

mutual
  /-- Kernel-reducible validator checking that `blocks` starting at `entry` with `exits`
      satisfies the structured decomposition `cert` under `(allowEmpty, disabledBrks)`. -/
  def checkPolyStructuredAux (blocks : PolyBlockMap) (allowEmpty : Bool)
      (disabledBrks : List Nat) (entry : Nat) (exits : PolyStructuredExits) :
      PolyStructCert → Bool
    | .empty => allowEmpty && (exits.normal == some entry)
    | .stmts next =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Goto tgt => tgt == next && exits.normal == some next
        | _ => false
      | none => false
    | .seq mid c1 c2 =>
      checkPolyStructuredAux blocks allowEmpty disabledBrks entry (exits.withNormal (some mid)) c1 &&
      checkPolyStructuredAux blocks true disabledBrks mid exits c2
    | .switch branches fbCert =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Switch _ cases fb =>
          checkSwitchBranchesAux blocks disabledBrks exits cases branches &&
          checkPolyStructuredAux blocks true disabledBrks fb exits fbCert
        | _ => false
      | none => false
    | .loop header brkBb body =>
      let disabledBrks' := (if exits.normal.isNone then [0] else []) ++ disabledBrks.map (· + 1)
      (entry == header) &&
      (match exits.normal with | some n => brkBb == n | none => true) &&
      checkPolyStructuredAux blocks false disabledBrks' header (exits.enterLoop brkBb header) body
    | .brk depth target =>
      !(disabledBrks.contains depth) &&
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Goto tgt => tgt == target && exits.brk[depth]? == some target
        | _ => false
      | none => false
    | .cont depth target =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Goto tgt => tgt == target && exits.cont[depth]? == some target
        | _ => false
      | none => false
    | .ret =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Return => true
        | _ => false
      | none => false
    | .retGoto retBb =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Goto tgt => tgt == retBb && exits.ret == some retBb
        | _ => false
      | none => false
    | .abort =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Intrinsic .Abort [] _ none => true
        | _ => false
      | none => false
    | .abortGoto abortBb =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Goto tgt => tgt == abortBb && exits.abort == some abortBb
        | _ => false
      | none => false
    | .unreachable =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Unreachable => true
        | _ => false
      | none => false
    | .resumeUnwind =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .ResumeUnwind => true
        | _ => false
      | none => false
    | .call next? uw? =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Call _ _ _ _ nextOpt uwOpt =>
          checkOptCertAux blocks disabledBrks exits nextOpt next? &&
          checkOptCertAux blocks disabledBrks (exits.withNormal none) uwOpt uw?
        | _ => false
      | none => false
    | .callIndirect next? uw? =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .CallIndirect _ _ _ _ nextOpt uwOpt =>
          checkOptCertAux blocks disabledBrks exits nextOpt next? &&
          checkOptCertAux blocks disabledBrks (exits.withNormal none) uwOpt uw?
        | _ => false
      | none => false
    | .intrinsic next? =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Intrinsic _ _ _ nextOpt =>
          checkOptCertAux blocks disabledBrks exits nextOpt next?
        | _ => false
      | none => false
    | .assert okBb failBb okCert =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Switch _ [(okTag, tgt)] fb =>
          (okTag == 0 || okTag == 1) && tgt == okBb && fb == failBb &&
          (match lookupBlock? blocks failBb with
           | some fblk =>
             match fblk.terminator with
             | .Intrinsic .Abort [] _ none => true
             | _ => false
           | none => false) &&
          checkPolyStructuredAux blocks true disabledBrks okBb exits okCert
        | _ => false
      | none => false

  def checkSwitchBranchesAux (blocks : PolyBlockMap) (disabledBrks : List Nat)
      (exits : PolyStructuredExits) :
      List (Int × Nat) → List PolyStructCert → Bool
    | [], [] => true
    | (_, tgt) :: cs, c :: bs =>
      checkPolyStructuredAux blocks true disabledBrks tgt exits c &&
      checkSwitchBranchesAux blocks disabledBrks exits cs bs
    | _, _ => false

  def checkOptCertAux (blocks : PolyBlockMap) (disabledBrks : List Nat)
      (exits : PolyStructuredExits) :
      Option Nat → Option PolyStructCert → Bool
    | none, none => true
    | some bb, some c => checkPolyStructuredAux blocks true disabledBrks bb exits c
    | _, _ => false
end

/-- Kernel-reducible validator checking that `blocks` starting at `entry` with `exits`
    satisfies the structured decomposition `cert`. -/
def checkPolyStructured (blocks : PolyBlockMap) (entry : Nat) (exits : PolyStructuredExits)
    (cert : PolyStructCert) : Bool :=
  checkPolyStructuredAux blocks true [] entry exits cert

mutual
  theorem checkPolyStructuredAux_sound (blocks : PolyBlockMap) (allowEmpty : Bool)
      (disabledBrks : List Nat) (entry : Nat)
      (exits : PolyStructuredExits) (cert : PolyStructCert)
      (h : checkPolyStructuredAux blocks allowEmpty disabledBrks entry exits cert = true) :
      PolyStructuredAux blocks allowEmpty disabledBrks entry exits := by
    cases cert with
    | empty =>
      simp only [checkPolyStructuredAux, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hn⟩
      exact .empty disabledBrks entry exits hn
    | stmts next =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨rfl, hnorm⟩
        exact .stmts allowEmpty disabledBrks entry _ ss kind exits hblk hnorm
    | seq mid c1 c2 =>
      simp only [checkPolyStructuredAux, Bool.and_eq_true] at h
      exact .seq allowEmpty disabledBrks entry mid exits
        (checkPolyStructuredAux_sound blocks allowEmpty disabledBrks entry
          (exits.withNormal (some mid)) c1 h.1)
        (checkPolyStructuredAux_sound blocks true disabledBrks mid exits c2 h.2)
    | switch branches fbCert =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨hbrs, hfb⟩
        exact .switch allowEmpty disabledBrks entry ss kind _ _ _ exits hblk
          (checkSwitchBranchesAux_sound blocks disabledBrks exits _ branches hbrs)
          (checkPolyStructuredAux_sound blocks true disabledBrks _ exits fbCert hfb)
    | loop header brkBb body =>
      simp only [checkPolyStructuredAux, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, hnorm⟩, hbody⟩
      refine .loop allowEmpty disabledBrks entry brkBb exits ?_
        (checkPolyStructuredAux_sound blocks false
          ((if exits.normal.isNone then [0] else []) ++ disabledBrks.map (· + 1))
          entry (exits.enterLoop brkBb entry) body hbody)
      intro n hn
      rw [hn] at hnorm
      exact beq_iff_eq.mp hnorm
    | brk depth target =>
      simp only [checkPolyStructuredAux, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨hnd, hrest⟩
      have hnd' : depth ∉ disabledBrks := by
        intro hm
        have hc : disabledBrks.contains depth = true := List.elem_eq_true_of_mem hm
        rw [hc] at hnd; cases hnd
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at hrest; simp at hrest
      · rw [hblk] at hrest
        cases term <;> simp at hrest
        rcases hrest with ⟨rfl, hget⟩
        exact .brk allowEmpty disabledBrks entry ss kind depth _ exits hnd' hblk hget
    | cont depth target =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨rfl, hget⟩
        exact .cont allowEmpty disabledBrks entry ss kind depth _ exits hblk hget
    | ret =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        exact .ret allowEmpty disabledBrks entry ss kind exits hblk
    | retGoto retBb =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨rfl, hret⟩
        exact .retGoto allowEmpty disabledBrks entry _ ss kind exits hblk hret
    | abort =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term with
        | Intrinsic op args retPlace nextOpt =>
          cases op <;> simp at h
          cases args with
          | cons => simp at h
          | nil =>
            cases nextOpt with
            | some => simp at h
            | none => exact .abort allowEmpty disabledBrks entry ss kind retPlace exits hblk
        | _ => simp at h
    | abortGoto abortBb =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨rfl, hab⟩
        exact .abortGoto allowEmpty disabledBrks entry _ ss kind exits hblk hab
    | unreachable =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        exact .unreachable allowEmpty disabledBrks entry ss kind exits hblk
    | resumeUnwind =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        exact .resumeUnwind allowEmpty disabledBrks entry ss kind exits hblk
    | call next? uw? =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨hn, hu⟩
        exact .call allowEmpty disabledBrks entry ss kind _ _ _ _ _ _ exits hblk
          (checkOptCertAux_sound blocks disabledBrks exits _ next? hn)
          (checkOptCertAux_sound blocks disabledBrks (exits.withNormal none) _ uw? hu)
    | callIndirect next? uw? =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨hn, hu⟩
        exact .callIndirect allowEmpty disabledBrks entry ss kind _ _ _ _ _ _ exits hblk
          (checkOptCertAux_sound blocks disabledBrks exits _ next? hn)
          (checkOptCertAux_sound blocks disabledBrks (exits.withNormal none) _ uw? hu)
    | intrinsic next? =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        exact .intrinsic allowEmpty disabledBrks entry ss kind _ _ _ _ exits hblk
          (checkOptCertAux_sound blocks disabledBrks exits _ next? h)
    | assert okBb failBb okCert =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term with
        | Switch scrut cases fb =>
          cases cases with
          | nil => simp at h
          | cons hd tl =>
            cases tl with
            | cons => simp at h
            | nil =>
              rcases hd with ⟨okTag, tgt⟩
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨⟨htag, rfl⟩, rfl⟩, hfail⟩, hok⟩
              rcases hfb : lookupBlock? blocks fb with _ | ⟨fss, fterm, fkind⟩
              · rw [hfb] at hfail; simp at hfail
              · rw [hfb] at hfail
                cases fterm with
                | Intrinsic fop fargs fret fnext =>
                  cases fop <;> simp at hfail
                  cases fargs with
                  | cons => simp at hfail
                  | nil =>
                    cases fnext with
                    | some => simp at hfail
                    | none =>
                      have hokPoly := checkPolyStructuredAux_sound blocks true disabledBrks tgt exits okCert hok
                      rcases htag with htag0 | htag1
                      · subst htag0
                        exact .assert allowEmpty disabledBrks entry tgt fb ss kind scrut false
                          fss fkind fret exits hblk hfb hokPoly
                      · subst htag1
                        exact .assert allowEmpty disabledBrks entry tgt fb ss kind scrut true
                          fss fkind fret exits hblk hfb hokPoly
                | _ => simp at hfail
        | _ => simp at h

  theorem checkSwitchBranchesAux_sound (blocks : PolyBlockMap) (disabledBrks : List Nat)
      (exits : PolyStructuredExits) (cases : List (Int × Nat)) (branches : List PolyStructCert)
      (h : checkSwitchBranchesAux blocks disabledBrks exits cases branches = true) :
      ∀ p ∈ cases, PolyStructuredAux blocks true disabledBrks p.2 exits := by
    cases cases with
    | nil =>
      cases branches <;> simp [checkSwitchBranchesAux] at h
      intro p hp; cases hp
    | cons hd tl =>
      cases branches with
      | nil => simp [checkSwitchBranchesAux] at h
      | cons c bs =>
        simp only [checkSwitchBranchesAux, Bool.and_eq_true] at h
        intro p hp
        cases hp with
        | head => exact checkPolyStructuredAux_sound blocks true disabledBrks hd.2 exits c h.1
        | tail _ hp' => exact checkSwitchBranchesAux_sound blocks disabledBrks exits tl bs h.2 p hp'

  theorem checkOptCertAux_sound (blocks : PolyBlockMap) (disabledBrks : List Nat)
      (exits : PolyStructuredExits) (optBb : Option Nat) (optCert : Option PolyStructCert)
      (h : checkOptCertAux blocks disabledBrks exits optBb optCert = true) :
      ∀ bb, optBb = some bb → PolyStructuredAux blocks true disabledBrks bb exits := by
    cases optBb with
    | none =>
      cases optCert <;> simp [checkOptCertAux] at h
      intro bb hbb; cases hbb
    | some bb =>
      cases optCert with
      | none => simp [checkOptCertAux] at h
      | some c =>
        simp only [checkOptCertAux] at h
        intro bb' hbb'
        cases hbb'
        exact checkPolyStructuredAux_sound blocks true disabledBrks bb exits c h
end

theorem checkPolyStructured_sound (blocks : PolyBlockMap) (entry : Nat)
    (exits : PolyStructuredExits) (cert : PolyStructCert)
    (h : checkPolyStructured blocks entry exits cert = true) :
    PolyStructured blocks entry exits :=
  checkPolyStructuredAux_sound blocks true [] entry exits cert h

/-- Find the first index of `target` in `xs`. -/
def findIdxEq? (target : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    if x == target then some 0
    else (findIdxEq? target xs).map (· + 1)

theorem findIdxEq?_sound {target : Nat} {xs : List Nat} {d : Nat}
    (h : findIdxEq? target xs = some d) :
    xs[d]? = some target := by
  induction xs generalizing d with
  | nil => simp [findIdxEq?] at h
  | cons x xs ih =>
    simp only [findIdxEq?] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      simpa using (beq_iff_eq.mp heq)
    · cases hrec : findIdxEq? target xs with
      | none => rw [hrec] at h; simp at h
      | some d' =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simpa using ih hrec

/-- Total, fuel-bounded `PolyStructCert` builder for acyclic / exit-consistent CFG regions. -/
def buildPolyStructCert? (blocks : PolyBlockMap) (entry : Nat) (exits : PolyStructuredExits) :
    Nat → Option PolyStructCert
  | 0 => none
  | fuel' + 1 =>
    if exits.normal == some entry then
      some .empty
    else
      match lookupBlock? blocks entry with
      | none => none
      | some blk =>
        match blk.terminator with
        | .Goto tgt =>
          if exits.normal == some tgt then some (.stmts tgt)
          else if exits.ret == some tgt then some (.retGoto tgt)
          else if exits.abort == some tgt then some (.abortGoto tgt)
          else
            match findIdxEq? tgt exits.brk with
            | some d => some (.brk d tgt)
            | none =>
              match findIdxEq? tgt exits.cont with
              | some d => some (.cont d tgt)
              | none =>
                (buildPolyStructCert? blocks tgt exits fuel').map (.seq tgt (.stmts tgt))
        | .Return => some .ret
        | .Unreachable => some .unreachable
        | .ResumeUnwind => some .resumeUnwind
        | .Intrinsic .Abort [] _ none => some .abort
        | .Intrinsic _ _ _ none => some (.intrinsic none)
        | .Intrinsic _ _ _ (some nextBb) =>
          (buildPolyStructCert? blocks nextBb exits fuel').map (fun c => .intrinsic (some c))
        | .Switch _ cases fb =>
          let rec buildList : List (Int × Nat) → Option (List PolyStructCert)
            | [] => some []
            | (_, tgt) :: rest => do
              let c ← buildPolyStructCert? blocks tgt exits fuel'
              let cs ← buildList rest
              return c :: cs
          do
            let brs ← buildList cases
            let fbCert ← buildPolyStructCert? blocks fb exits fuel'
            return .switch brs fbCert
        | .Call _ _ _ _ nextOpt uwOpt => do
          let next? ← match nextOpt with
            | none => some none
            | some bb => (buildPolyStructCert? blocks bb exits fuel').map some
          let uw? ← match uwOpt with
            | none => some none
            | some bb => (buildPolyStructCert? blocks bb (exits.withNormal none) fuel').map some
          return .call next? uw?
        | .CallIndirect _ _ _ _ nextOpt uwOpt => do
          let next? ← match nextOpt with
            | none => some none
            | some bb => (buildPolyStructCert? blocks bb exits fuel').map some
          let uw? ← match uwOpt with
            | none => some none
            | some bb => (buildPolyStructCert? blocks bb (exits.withNormal none) fuel').map some
          return .callIndirect next? uw?
        | .StartUnwind _ _ => none
        | .StopUnwind _ => none

/-! ### Part 4B: `DecLoweringOracle`, `LowerCert`, `checkLowersToBlock`, `checkLowersToFun` -/

/-- Decidable counterpart to `LoweringOracle`. -/
structure DecLoweringOracle where
  stmtLowers : Nat → LLBCStmt → List PolyStatement → Bool
  stmtSplitLowers : Nat → LLBCStmt → List (List PolyStatement × PolyTerminator) →
    List PolyStatement → Bool
  callLowers : LLBCCall → LLBCPlace →
    PolyCallee → CallingConvention → List PolyArgumentExpr → PolyPlaceExpr → Bool
  callIndLowers : LLBCCall → LLBCPlace →
    PolyValueExpr → CallingConvention → List PolyArgumentExpr → PolyPlaceExpr → Bool
  assertLowers : LLBCAssertData → PolyValueExpr → Bool
  switchLowers : LLBCSwitchData → PolyValueExpr → List (Int × Nat) → Bool
  dropLowers : LLBCPlace → LLBCFnPtr → LLBCDropKind →
    Option (PolyStatement × PolyCallee × PolyArgumentExpr × Nat) → Bool
  callWrapLowers : LLBCCall → LLBCPlace →
    List (List PolyStatement × PolyTerminator) →
    List PolyStatement → PolyPlaceExpr → List PolyStatement → Bool :=
    fun _ _ steps pre _ post => steps.isEmpty && pre.isEmpty && isStorageDeadList post
  dropPreciseWrapLowers : LLBCPlace → LLBCFnPtr →
    List (List PolyStatement × PolyTerminator) → List PolyStatement → Bool :=
    fun _ _ steps tail => steps.isEmpty && isStorageDeadList tail
  dropPackedLowers : LLBCPlace → LLBCFnPtr →
    List (List PolyStatement × PolyTerminator) →
    PolyValueExpr → PolyCallee → PolyArgumentExpr → Nat →
    List PolyStatement → PolyArgumentExpr → Nat →
    List PolyStatement → List PolyStatement →
    List PolyStatement → List PolyStatement → Bool :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false
  hoistSplitLowers : LLBCStmt → List (List PolyStatement × PolyTerminator) → Bool :=
    fun _ steps => steps.isEmpty
  localsLowers : List LLBCLocal → List (Nat × PolyTyId) → Bool :=
    fun _ _ => true
  callFullLowers : LLBCCall → LLBCPlace →
    List (List PolyStatement × PolyTerminator) →
    List PolyStatement → PolyCallee → CallingConvention →
    List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
    List PolyStatement → Bool :=
    fun c dest steps pre callee cc args ret post uwDeads =>
      callLowers c dest callee cc args ret &&
      callWrapLowers c dest steps pre ret post &&
      isStorageDeadList uwDeads
  callIndFullLowers : LLBCCall → LLBCPlace →
    List (List PolyStatement × PolyTerminator) →
    List PolyStatement → PolyValueExpr → CallingConvention →
    List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
    List PolyStatement → Bool :=
    fun c dest steps pre fv cc args ret post uwDeads =>
      callIndLowers c dest fv cc args ret &&
      callWrapLowers c dest steps pre ret post &&
      isStorageDeadList uwDeads
  assertWithStepsLowers : LLBCAssertData → LLBCBlock →
    List (List PolyStatement × PolyTerminator) → PolyValueExpr →
    List PolyStatement → List PolyStatement → Bool :=
    fun data uw steps cond okDeads failStmts =>
      hoistSplitLowers (.Assert data uw) steps && assertLowers data cond &&
      isStorageDeadList okDeads && isStorageDeadList failStmts
  switchWithStepsLowers : LLBCSwitchData → List LLBCBlock →
    List (List PolyStatement × PolyTerminator) → PolyValueExpr → List (Int × Nat) →
    List (List PolyStatement) → Bool :=
    fun data branches steps scrut casePairs branchDeads =>
      hoistSplitLowers (.Switch data branches) steps &&
      switchLowers data scrut casePairs &&
      branchDeads.all isStorageDeadList
  dropPreciseWithStepsLowers : LLBCPlace → LLBCFnPtr →
    List (List PolyStatement × PolyTerminator) →
    PolyStatement → PolyCallee → PolyArgumentExpr → Nat → List PolyStatement →
    List PolyStatement → Bool :=
    fun place fnPtr steps sl callee arg retLoc tail uwDeads =>
      dropLowers place fnPtr .Precise (some (sl, callee, arg, retLoc)) &&
      dropPreciseWrapLowers place fnPtr steps tail &&
      isStorageDeadList uwDeads
  blocksHygiene : Nat → List LLBCLocal → List (Nat × PolyTyId) → PolyBlockMap → Bool :=
    fun _ _ _ _ => true
  stmtLocalsLowers? :
    Option (List (Nat × PolyTyId) → Nat → LLBCStmt → List PolyStatement → Bool) := none
  stmtSplitLocalsLowers? :
    Option (List (Nat × PolyTyId) → Nat → LLBCStmt →
      List (List PolyStatement × PolyTerminator) → List PolyStatement → Bool) := none
  callFullLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCCall → LLBCPlace →
      List (List PolyStatement × PolyTerminator) →
      List PolyStatement → PolyCallee → CallingConvention →
      List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
      List PolyStatement → Bool) := none
  callIndFullLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCCall → LLBCPlace →
      List (List PolyStatement × PolyTerminator) →
      List PolyStatement → PolyValueExpr → CallingConvention →
      List PolyArgumentExpr → PolyPlaceExpr → List PolyStatement →
      List PolyStatement → Bool) := none
  assertWithStepsLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCAssertData → LLBCBlock →
      List (List PolyStatement × PolyTerminator) → PolyValueExpr →
      List PolyStatement → List PolyStatement → Bool) := none
  switchWithStepsLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCSwitchData → List LLBCBlock →
      List (List PolyStatement × PolyTerminator) → PolyValueExpr → List (Int × Nat) →
      List (List PolyStatement) → Bool) := none
  dropPreciseWithStepsLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCPlace → LLBCFnPtr →
      List (List PolyStatement × PolyTerminator) →
      PolyStatement → PolyCallee → PolyArgumentExpr → Nat → List PolyStatement →
      List PolyStatement → Bool) := none
  dropPackedLocalsLowers? :
    Option (List (Nat × PolyTyId) → LLBCPlace → LLBCFnPtr →
      List (List PolyStatement × PolyTerminator) →
      PolyValueExpr → PolyCallee → PolyArgumentExpr → Nat →
      List PolyStatement → PolyArgumentExpr → Nat →
      List PolyStatement → List PolyStatement →
      List PolyStatement → List PolyStatement → Bool) := none

@[simp] def DecLoweringOracle.stmtLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (argCount : Nat) (s : LLBCStmt)
    (ss : List PolyStatement) : Bool :=
  match d.stmtLocalsLowers? with
  | some f => f pfLocals argCount s ss
  | none => d.stmtLowers argCount s ss

@[simp] def DecLoweringOracle.stmtSplitLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (argCount : Nat) (s : LLBCStmt)
    (steps : List (List PolyStatement × PolyTerminator)) (post : List PolyStatement) : Bool :=
  match d.stmtSplitLocalsLowers? with
  | some f => f pfLocals argCount s steps post
  | none => d.stmtSplitLowers argCount s steps post

@[simp] def DecLoweringOracle.callFullLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (c : LLBCCall) (dest : LLBCPlace)
    (steps : List (List PolyStatement × PolyTerminator)) (pre : List PolyStatement)
    (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
    (ret : PolyPlaceExpr) (post uwDeads : List PolyStatement) : Bool :=
  match d.callFullLocalsLowers? with
  | some f => f pfLocals c dest steps pre callee cc args ret post uwDeads
  | none => d.callFullLowers c dest steps pre callee cc args ret post uwDeads

@[simp] def DecLoweringOracle.callIndFullLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (c : LLBCCall) (dest : LLBCPlace)
    (steps : List (List PolyStatement × PolyTerminator)) (pre : List PolyStatement)
    (fnVal : PolyValueExpr) (cc : CallingConvention) (args : List PolyArgumentExpr)
    (ret : PolyPlaceExpr) (post uwDeads : List PolyStatement) : Bool :=
  match d.callIndFullLocalsLowers? with
  | some f => f pfLocals c dest steps pre fnVal cc args ret post uwDeads
  | none => d.callIndFullLowers c dest steps pre fnVal cc args ret post uwDeads

@[simp] def DecLoweringOracle.assertWithStepsLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (data : LLBCAssertData) (uw : LLBCBlock)
    (steps : List (List PolyStatement × PolyTerminator)) (cond : PolyValueExpr)
    (okDeads failStmts : List PolyStatement) : Bool :=
  match d.assertWithStepsLocalsLowers? with
  | some f => f pfLocals data uw steps cond okDeads failStmts
  | none => d.assertWithStepsLowers data uw steps cond okDeads failStmts

@[simp] def DecLoweringOracle.switchWithStepsLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (data : LLBCSwitchData) (branches : List LLBCBlock)
    (steps : List (List PolyStatement × PolyTerminator)) (scrut : PolyValueExpr)
    (casePairs : List (Int × Nat)) (branchDeads : List (List PolyStatement)) : Bool :=
  match d.switchWithStepsLocalsLowers? with
  | some f => f pfLocals data branches steps scrut casePairs branchDeads
  | none => d.switchWithStepsLowers data branches steps scrut casePairs branchDeads

@[simp] def DecLoweringOracle.dropPreciseWithStepsLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (place : LLBCPlace) (fnPtr : LLBCFnPtr)
    (steps : List (List PolyStatement × PolyTerminator)) (sl : PolyStatement)
    (callee : PolyCallee) (arg : PolyArgumentExpr) (retLoc : Nat)
    (tail uwDeads : List PolyStatement) : Bool :=
  match d.dropPreciseWithStepsLocalsLowers? with
  | some f => f pfLocals place fnPtr steps sl callee arg retLoc tail uwDeads
  | none => d.dropPreciseWithStepsLowers place fnPtr steps sl callee arg retLoc tail uwDeads

@[simp] def DecLoweringOracle.dropPackedLowersWithLocals (d : DecLoweringOracle)
    (pfLocals : List (Nat × PolyTyId)) (place : LLBCPlace) (fnPtr : LLBCFnPtr)
    (steps : List (List PolyStatement × PolyTerminator)) (cond : PolyValueExpr)
    (callee : PolyCallee) (dArg : PolyArgumentExpr) (rLoc : Nat)
    (sStmts : List PolyStatement) (sArg : PolyArgumentExpr) (tLoc : Nat)
    (dTail sTail uwD uwS : List PolyStatement) : Bool :=
  match d.dropPackedLocalsLowers? with
  | some f => f pfLocals place fnPtr steps cond callee dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS
  | none => d.dropPackedLowers place fnPtr steps cond callee dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS

/-- Lift a `DecLoweringOracle` into a propositional `LoweringOracle`. -/
def DecLoweringOracle.toOracle (dec : DecLoweringOracle) : LoweringOracle where
  stmtLowers := fun n s ss => dec.stmtLowers n s ss = true
  stmtSplitLowers := fun n s steps post => dec.stmtSplitLowers n s steps post = true
  callLowers := fun c p cal cc args ret => dec.callLowers c p cal cc args ret = true
  callIndLowers := fun c p fv cc args ret => dec.callIndLowers c p fv cc args ret = true
  assertLowers := fun d cond => dec.assertLowers d cond = true
  switchLowers := fun d scrut ps => dec.switchLowers d scrut ps = true
  dropLowers := fun p fp dk res => dec.dropLowers p fp dk res = true
  callWrapLowers := fun c p steps pre ret post =>
    dec.callWrapLowers c p steps pre ret post = true
  dropPreciseWrapLowers := fun p fp steps tail =>
    dec.dropPreciseWrapLowers p fp steps tail = true
  dropPackedLowers := fun p fp steps cond cal dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS =>
    dec.dropPackedLowers p fp steps cond cal dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS = true
  hoistSplitLowers := fun s steps => dec.hoistSplitLowers s steps = true
  localsLowers := fun ls pls => dec.localsLowers ls pls = true
  callFullLowers := fun c dest steps pre callee cc args ret post uwDeads =>
    dec.callFullLowers c dest steps pre callee cc args ret post uwDeads = true
  callIndFullLowers := fun c dest steps pre fv cc args ret post uwDeads =>
    dec.callIndFullLowers c dest steps pre fv cc args ret post uwDeads = true
  assertWithStepsLowers := fun data uw steps cond okDeads failStmts =>
    dec.assertWithStepsLowers data uw steps cond okDeads failStmts = true
  switchWithStepsLowers := fun data branches steps scrut casePairs branchDeads =>
    dec.switchWithStepsLowers data branches steps scrut casePairs branchDeads = true
  dropPreciseWithStepsLowers := fun place fnPtr steps sl callee arg retLoc tail uwDeads =>
    dec.dropPreciseWithStepsLowers place fnPtr steps sl callee arg retLoc tail uwDeads = true
  blocksHygiene := fun ac ls pls bs => dec.blocksHygiene ac ls pls bs = true
  stmtLocalsLowers? := match dec.stmtLocalsLowers? with
    | none => none
    | some f => some (fun pls n s ss => f pls n s ss = true)
  stmtSplitLocalsLowers? := match dec.stmtSplitLocalsLowers? with
    | none => none
    | some f => some (fun pls n s steps post => f pls n s steps post = true)
  callFullLocalsLowers? := match dec.callFullLocalsLowers? with
    | none => none
    | some f => some (fun pls c dest steps pre callee cc args ret post uwDeads =>
        f pls c dest steps pre callee cc args ret post uwDeads = true)
  callIndFullLocalsLowers? := match dec.callIndFullLocalsLowers? with
    | none => none
    | some f => some (fun pls c dest steps pre fv cc args ret post uwDeads =>
        f pls c dest steps pre fv cc args ret post uwDeads = true)
  assertWithStepsLocalsLowers? := match dec.assertWithStepsLocalsLowers? with
    | none => none
    | some f => some (fun pls data uw steps cond okDeads failStmts =>
        f pls data uw steps cond okDeads failStmts = true)
  switchWithStepsLocalsLowers? := match dec.switchWithStepsLocalsLowers? with
    | none => none
    | some f => some (fun pls data branches steps scrut casePairs branchDeads =>
        f pls data branches steps scrut casePairs branchDeads = true)
  dropPreciseWithStepsLocalsLowers? := match dec.dropPreciseWithStepsLocalsLowers? with
    | none => none
    | some f => some (fun pls place fnPtr steps sl callee arg retLoc tail uwDeads =>
        f pls place fnPtr steps sl callee arg retLoc tail uwDeads = true)
  dropPackedLocalsLowers? := match dec.dropPackedLocalsLowers? with
    | none => none
    | some f => some (fun pls p fp steps cond cal dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS =>
        f pls p fp steps cond cal dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS = true)

private theorem toOracle_stmtLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {ac : Nat} {s : LLBCStmt} {ss : List PolyStatement} :
    dec.toOracle.stmtLowersWithLocals pls ac s ss ↔
      dec.stmtLowersWithLocals pls ac s ss = true := by
  cases h : dec.stmtLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

private theorem toOracle_stmtSplitLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {ac : Nat} {s : LLBCStmt}
    {steps : List (List PolyStatement × PolyTerminator)} {post : List PolyStatement} :
    dec.toOracle.stmtSplitLowersWithLocals pls ac s steps post ↔
      dec.stmtSplitLowersWithLocals pls ac s steps post = true := by
  cases h : dec.stmtSplitLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

private theorem toOracle_callFullLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {c : LLBCCall} {dest : LLBCPlace}
    {steps : List (List PolyStatement × PolyTerminator)} {pre : List PolyStatement}
    {callee : PolyCallee} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {ret : PolyPlaceExpr} {post uwDeads : List PolyStatement} :
    dec.toOracle.callFullLowersWithLocals pls c dest steps pre callee cc args ret post uwDeads ↔
      dec.callFullLowersWithLocals pls c dest steps pre callee cc args ret post uwDeads = true := by
  cases h : dec.callFullLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

private theorem toOracle_callIndFullLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {c : LLBCCall} {dest : LLBCPlace}
    {steps : List (List PolyStatement × PolyTerminator)} {pre : List PolyStatement}
    {fnVal : PolyValueExpr} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {ret : PolyPlaceExpr} {post uwDeads : List PolyStatement} :
    dec.toOracle.callIndFullLowersWithLocals pls c dest steps pre fnVal cc args ret post uwDeads ↔
      dec.callIndFullLowersWithLocals pls c dest steps pre fnVal cc args ret post uwDeads = true := by
  cases h : dec.callIndFullLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

private theorem toOracle_assertWithStepsLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {data : LLBCAssertData} {uw : LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)} {cond : PolyValueExpr}
    {okDeads failStmts : List PolyStatement} :
    dec.toOracle.assertWithStepsLowersWithLocals pls data uw steps cond okDeads failStmts ↔
      dec.assertWithStepsLowersWithLocals pls data uw steps cond okDeads failStmts = true := by
  cases h : dec.assertWithStepsLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

private theorem toOracle_switchWithStepsLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {data : LLBCSwitchData} {branches : List LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)} {scrut : PolyValueExpr}
    {casePairs : List (Int × Nat)} {branchDeads : List (List PolyStatement)} :
    dec.toOracle.switchWithStepsLowersWithLocals pls data branches steps scrut casePairs branchDeads ↔
      dec.switchWithStepsLowersWithLocals pls data branches steps scrut casePairs branchDeads = true := by
  cases h : dec.switchWithStepsLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

private theorem toOracle_dropPreciseWithStepsLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)} {sl : PolyStatement}
    {callee : PolyCallee} {arg : PolyArgumentExpr} {retLoc : Nat}
    {tail uwDeads : List PolyStatement} :
    dec.toOracle.dropPreciseWithStepsLowersWithLocals pls place fnPtr steps sl callee arg retLoc tail uwDeads ↔
      dec.dropPreciseWithStepsLowersWithLocals pls place fnPtr steps sl callee arg retLoc tail uwDeads = true := by
  cases h : dec.dropPreciseWithStepsLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

private theorem toOracle_dropPackedLowersWithLocals {dec : DecLoweringOracle}
    {pls : List (Nat × PolyTyId)} {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)} {cond : PolyValueExpr}
    {callee : PolyCallee} {dArg : PolyArgumentExpr} {rLoc : Nat}
    {sStmts : List PolyStatement} {sArg : PolyArgumentExpr} {tLoc : Nat}
    {dTail sTail uwD uwS : List PolyStatement} :
    dec.toOracle.dropPackedLowersWithLocals pls place fnPtr steps cond callee dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS ↔
      dec.dropPackedLowersWithLocals pls place fnPtr steps cond callee dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS = true := by
  cases h : dec.dropPackedLocalsLowers? <;> simp [DecLoweringOracle.toOracle, h]

/-- Strip `Validate (.Local lid) true` prefix statements matching `lids`. -/
def stripEntryValidates : List Nat → List PolyStatement → Option (List PolyStatement)
  | [], ss => some ss
  | lid :: rest, .Validate (.Local lid') true :: ss =>
    if lid == lid' then stripEntryValidates rest ss else none
  | _, _ => none

theorem stripEntryValidates_eq (lids : List Nat) (ss rem : List PolyStatement)
    (h : stripEntryValidates lids ss = some rem) :
    ss = (lids.map fun lid => PolyStatement.Validate (.Local lid) true) ++ rem := by
  induction lids generalizing ss with
  | nil =>
    simp [stripEntryValidates] at h
    simpa using h
  | cons lid rest ih =>
    cases ss with
    | nil => simp [stripEntryValidates] at h
    | cons st ss' =>
      cases st with
      | Validate pl fnEntry =>
        cases pl with
        | Local lid' =>
          cases fnEntry with
          | false => simp [stripEntryValidates] at h
          | true =>
            simp only [stripEntryValidates] at h
            split at h
            · rename_i heq
              have hid : lid = lid' := beq_iff_eq.mp heq
              subst hid
              simpa [List.cons_append] using ih ss' h
            · simp at h
        | _ => simp [stripEntryValidates] at h
      | _ => simp [stripEntryValidates] at h

theorem stripEntryValidates_argCount (argCount : Nat) (ss rem : List PolyStatement)
    (h : stripEntryValidates ((List.range argCount).map (· + 1)) ss = some rem) :
    ss = entryValidateStmts argCount ++ rem := by
  simpa [entryValidateStmts, List.map_map] using
    stripEntryValidates_eq ((List.range argCount).map (· + 1)) ss rem h

private theorem bbKind_beq_eq {a b : BbKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem intType_beq_eq {a b : MiniRust.IntType} (h : (a == b) = true) : a = b := by
  rcases a with ⟨s1, ⟨z1⟩⟩
  rcases b with ⟨s2, ⟨z2⟩⟩
  cases s1 <;> cases s2 <;>
    simp only [BEq.beq, MiniRust.instBEqIntType.beq, Specr.instBEqSignedness.beq,
      Specr.instBEqSize.beq, Bool.and_eq_true] at h
  · rcases h with ⟨_, hz⟩; rw [of_decide_eq_true hz]
  · rcases h with ⟨hs, _⟩; cases hs
  · rcases h with ⟨hs, _⟩; cases hs
  · rcases h with ⟨_, hz⟩; rw [of_decide_eq_true hz]

mutual
  /-- Kernel-reducible structural equality on `PolyConst` (avoiding non-reducible derived `BEq` on nested `List PolyConst`). -/
  def polyConstEqb : PolyConst → PolyConst → Bool
    | .Bool x, .Bool y => x == y
    | .Int v1 t1, .Int v2 t2 => v1 == v2 && t1 == t2
    | .Var d1 i1, .Var d2 i2 => d1 == d2 && i1 == i2
    | .SizeOf t1, .SizeOf t2 => t1 == t2
    | .AlignOf t1, .AlignOf t2 => t1 == t2
    | .FnPtr f1 ts1 cs1 trs1, .FnPtr f2 ts2 cs2 trs2 =>
      f1 == f2 && ts1 == ts2 && polyConstListEqb cs1 cs2 && trs1 == trs2
    | .TraitFnPtr tr1 m1 ts1 cs1 trs1 st1, .TraitFnPtr tr2 m2 ts2 cs2 trs2 st2 =>
      tr1 == tr2 && m1 == m2 && ts1 == ts2 && polyConstListEqb cs1 cs2 && trs1 == trs2 && st1 == st2
    | .PtrNoProvenance a1, .PtrNoProvenance a2 => a1 == a2
    | .GlobalRef d1 ts1 cs1, .GlobalRef d2 ts2 cs2 =>
      d1 == d2 && ts1 == ts2 && polyConstListEqb cs1 cs2
    | .VTablePtr g1 t1 ts1 cs1 trs1, .VTablePtr g2 t2 ts2 cs2 trs2 =>
      g1 == g2 && t1 == t2 && ts1 == ts2 && polyConstListEqb cs1 cs2 && trs1 == trs2
    | .TraitVTablePtr tr1 t1, .TraitVTablePtr tr2 t2 => tr1 == tr2 && t1 == t2
    | .TraitConst tr1 c1, .TraitConst tr2 c2 => tr1 == tr2 && c1 == c2
    | .TypeId t1, .TypeId t2 => t1 == t2
    | .OffsetOf a1 v1 f1, .OffsetOf a2 v2 f2 => a1 == a2 && v1 == v2 && f1 == f2
    | .Unsupported m1, .Unsupported m2 => m1 == m2
    | _, _ => false

  /-- Kernel-reducible structural equality on `List PolyConst`. -/
  def polyConstListEqb : List PolyConst → List PolyConst → Bool
    | [], [] => true
    | x :: xs, y :: ys => polyConstEqb x y && polyConstListEqb xs ys
    | _, _ => false
end

def polyFunRefEqb (a b : PolyFunRef) : Bool :=
  a.funId == b.funId && a.typeArgs == b.typeArgs &&
  polyConstListEqb a.constArgs b.constArgs && a.traitRefs == b.traitRefs

def polyCalleeEqb : PolyCallee → PolyCallee → Bool
  | .Fun r1, .Fun r2 => polyFunRefEqb r1 r2
  | .Trait tr1 m1 ts1 cs1 trs1 st1, .Trait tr2 m2 ts2 cs2 trs2 st2 =>
    tr1 == tr2 && m1 == m2 && ts1 == ts2 && polyConstListEqb cs1 cs2 && trs1 == trs2 && st1 == st2
  | .TraitConstInit tr1 c1, .TraitConstInit tr2 c2 => tr1 == tr2 && c1 == c2
  | .StaticInitAddr g1, .StaticInitAddr g2 => g1 == g2
  | _, _ => false

mutual
  theorem polyConstEqb_eq : ∀ {a b : PolyConst}, polyConstEqb a b = true → a = b
    | .Bool x, .Bool y, h => by
      simp only [polyConstEqb, beq_iff_eq] at h; subst h; rfl
    | .Int v1 t1, .Int v2 t2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, intType_beq_eq h.2]
    | .Var d1 i1, .Var d2 i2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | .SizeOf t1, .SizeOf t2, h => by
      simp only [polyConstEqb, beq_iff_eq] at h; subst h; rfl
    | .AlignOf t1, .AlignOf t2, h => by
      simp only [polyConstEqb, beq_iff_eq] at h; subst h; rfl
    | .FnPtr f1 ts1 cs1 trs1, .FnPtr f2 ts2 cs2 trs2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hcs⟩, rfl⟩
      rw [polyConstListEqb_eq hcs]
    | .TraitFnPtr tr1 m1 ts1 cs1 trs1 st1, .TraitFnPtr tr2 m2 ts2 cs2 trs2 st2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcs⟩, rfl⟩, rfl⟩
      rw [polyConstListEqb_eq hcs]
    | .PtrNoProvenance a1, .PtrNoProvenance a2, h => by
      simp only [polyConstEqb, beq_iff_eq] at h; subst h; rfl
    | .GlobalRef d1 ts1 cs1, .GlobalRef d2 ts2 cs2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hcs⟩
      rw [polyConstListEqb_eq hcs]
    | .VTablePtr g1 t1 ts1 cs1 trs1, .VTablePtr g2 t2 ts2 cs2 trs2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcs⟩, rfl⟩
      rw [polyConstListEqb_eq hcs]
    | .TraitVTablePtr tr1 t1, .TraitVTablePtr tr2 t2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | .TraitConst tr1 c1, .TraitConst tr2 c2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | .TypeId t1, .TypeId t2, h => by
      simp only [polyConstEqb, beq_iff_eq] at h; subst h; rfl
    | .OffsetOf a1 v1 f1, .OffsetOf a2 v2 f2, h => by
      simp only [polyConstEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    | .Unsupported m1, .Unsupported m2, h => by
      simp only [polyConstEqb, beq_iff_eq] at h; subst h; rfl
    | .Bool _, .Int _ _, h | .Bool _, .Var _ _, h | .Bool _, .SizeOf _, h
    | .Bool _, .AlignOf _, h | .Bool _, .FnPtr _ _ _ _, h | .Bool _, .TraitFnPtr _ _ _ _ _ _, h
    | .Bool _, .PtrNoProvenance _, h | .Bool _, .GlobalRef _ _ _, h
    | .Bool _, .VTablePtr _ _ _ _ _, h | .Bool _, .TraitVTablePtr _ _, h
    | .Bool _, .TraitConst _ _, h | .Bool _, .TypeId _, h | .Bool _, .OffsetOf _ _ _, h
    | .Bool _, .Unsupported _, h
    | .Int _ _, .Bool _, h | .Int _ _, .Var _ _, h | .Int _ _, .SizeOf _, h
    | .Int _ _, .AlignOf _, h | .Int _ _, .FnPtr _ _ _ _, h | .Int _ _, .TraitFnPtr _ _ _ _ _ _, h
    | .Int _ _, .PtrNoProvenance _, h | .Int _ _, .GlobalRef _ _ _, h
    | .Int _ _, .VTablePtr _ _ _ _ _, h | .Int _ _, .TraitVTablePtr _ _, h
    | .Int _ _, .TraitConst _ _, h | .Int _ _, .TypeId _, h | .Int _ _, .OffsetOf _ _ _, h
    | .Int _ _, .Unsupported _, h
    | .Var _ _, .Bool _, h | .Var _ _, .Int _ _, h | .Var _ _, .SizeOf _, h
    | .Var _ _, .AlignOf _, h | .Var _ _, .FnPtr _ _ _ _, h | .Var _ _, .TraitFnPtr _ _ _ _ _ _, h
    | .Var _ _, .PtrNoProvenance _, h | .Var _ _, .GlobalRef _ _ _, h
    | .Var _ _, .VTablePtr _ _ _ _ _, h | .Var _ _, .TraitVTablePtr _ _, h
    | .Var _ _, .TraitConst _ _, h | .Var _ _, .TypeId _, h | .Var _ _, .OffsetOf _ _ _, h
    | .Var _ _, .Unsupported _, h
    | .SizeOf _, .Bool _, h | .SizeOf _, .Int _ _, h | .SizeOf _, .Var _ _, h
    | .SizeOf _, .AlignOf _, h | .SizeOf _, .FnPtr _ _ _ _, h | .SizeOf _, .TraitFnPtr _ _ _ _ _ _, h
    | .SizeOf _, .PtrNoProvenance _, h | .SizeOf _, .GlobalRef _ _ _, h
    | .SizeOf _, .VTablePtr _ _ _ _ _, h | .SizeOf _, .TraitVTablePtr _ _, h
    | .SizeOf _, .TraitConst _ _, h | .SizeOf _, .TypeId _, h | .SizeOf _, .OffsetOf _ _ _, h
    | .SizeOf _, .Unsupported _, h
    | .AlignOf _, .Bool _, h | .AlignOf _, .Int _ _, h | .AlignOf _, .Var _ _, h
    | .AlignOf _, .SizeOf _, h | .AlignOf _, .FnPtr _ _ _ _, h | .AlignOf _, .TraitFnPtr _ _ _ _ _ _, h
    | .AlignOf _, .PtrNoProvenance _, h | .AlignOf _, .GlobalRef _ _ _, h
    | .AlignOf _, .VTablePtr _ _ _ _ _, h | .AlignOf _, .TraitVTablePtr _ _, h
    | .AlignOf _, .TraitConst _ _, h | .AlignOf _, .TypeId _, h | .AlignOf _, .OffsetOf _ _ _, h
    | .AlignOf _, .Unsupported _, h
    | .FnPtr _ _ _ _, .Bool _, h | .FnPtr _ _ _ _, .Int _ _, h | .FnPtr _ _ _ _, .Var _ _, h
    | .FnPtr _ _ _ _, .SizeOf _, h | .FnPtr _ _ _ _, .AlignOf _, h
    | .FnPtr _ _ _ _, .TraitFnPtr _ _ _ _ _ _, h | .FnPtr _ _ _ _, .PtrNoProvenance _, h
    | .FnPtr _ _ _ _, .GlobalRef _ _ _, h | .FnPtr _ _ _ _, .VTablePtr _ _ _ _ _, h
    | .FnPtr _ _ _ _, .TraitVTablePtr _ _, h | .FnPtr _ _ _ _, .TraitConst _ _, h
    | .FnPtr _ _ _ _, .TypeId _, h | .FnPtr _ _ _ _, .OffsetOf _ _ _, h
    | .FnPtr _ _ _ _, .Unsupported _, h
    | .TraitFnPtr _ _ _ _ _ _, .Bool _, h | .TraitFnPtr _ _ _ _ _ _, .Int _ _, h
    | .TraitFnPtr _ _ _ _ _ _, .Var _ _, h | .TraitFnPtr _ _ _ _ _ _, .SizeOf _, h
    | .TraitFnPtr _ _ _ _ _ _, .AlignOf _, h | .TraitFnPtr _ _ _ _ _ _, .FnPtr _ _ _ _, h
    | .TraitFnPtr _ _ _ _ _ _, .PtrNoProvenance _, h | .TraitFnPtr _ _ _ _ _ _, .GlobalRef _ _ _, h
    | .TraitFnPtr _ _ _ _ _ _, .VTablePtr _ _ _ _ _, h | .TraitFnPtr _ _ _ _ _ _, .TraitVTablePtr _ _, h
    | .TraitFnPtr _ _ _ _ _ _, .TraitConst _ _, h | .TraitFnPtr _ _ _ _ _ _, .TypeId _, h
    | .TraitFnPtr _ _ _ _ _ _, .OffsetOf _ _ _, h | .TraitFnPtr _ _ _ _ _ _, .Unsupported _, h
    | .PtrNoProvenance _, .Bool _, h | .PtrNoProvenance _, .Int _ _, h
    | .PtrNoProvenance _, .Var _ _, h | .PtrNoProvenance _, .SizeOf _, h
    | .PtrNoProvenance _, .AlignOf _, h | .PtrNoProvenance _, .FnPtr _ _ _ _, h
    | .PtrNoProvenance _, .TraitFnPtr _ _ _ _ _ _, h | .PtrNoProvenance _, .GlobalRef _ _ _, h
    | .PtrNoProvenance _, .VTablePtr _ _ _ _ _, h | .PtrNoProvenance _, .TraitVTablePtr _ _, h
    | .PtrNoProvenance _, .TraitConst _ _, h | .PtrNoProvenance _, .TypeId _, h
    | .PtrNoProvenance _, .OffsetOf _ _ _, h | .PtrNoProvenance _, .Unsupported _, h
    | .GlobalRef _ _ _, .Bool _, h | .GlobalRef _ _ _, .Int _ _, h
    | .GlobalRef _ _ _, .Var _ _, h | .GlobalRef _ _ _, .SizeOf _, h
    | .GlobalRef _ _ _, .AlignOf _, h | .GlobalRef _ _ _, .FnPtr _ _ _ _, h
    | .GlobalRef _ _ _, .TraitFnPtr _ _ _ _ _ _, h | .GlobalRef _ _ _, .PtrNoProvenance _, h
    | .GlobalRef _ _ _, .VTablePtr _ _ _ _ _, h | .GlobalRef _ _ _, .TraitVTablePtr _ _, h
    | .GlobalRef _ _ _, .TraitConst _ _, h | .GlobalRef _ _ _, .TypeId _, h
    | .GlobalRef _ _ _, .OffsetOf _ _ _, h | .GlobalRef _ _ _, .Unsupported _, h
    | .VTablePtr _ _ _ _ _, .Bool _, h | .VTablePtr _ _ _ _ _, .Int _ _, h
    | .VTablePtr _ _ _ _ _, .Var _ _, h | .VTablePtr _ _ _ _ _, .SizeOf _, h
    | .VTablePtr _ _ _ _ _, .AlignOf _, h | .VTablePtr _ _ _ _ _, .FnPtr _ _ _ _, h
    | .VTablePtr _ _ _ _ _, .TraitFnPtr _ _ _ _ _ _, h | .VTablePtr _ _ _ _ _, .PtrNoProvenance _, h
    | .VTablePtr _ _ _ _ _, .GlobalRef _ _ _, h | .VTablePtr _ _ _ _ _, .TraitVTablePtr _ _, h
    | .VTablePtr _ _ _ _ _, .TraitConst _ _, h | .VTablePtr _ _ _ _ _, .TypeId _, h
    | .VTablePtr _ _ _ _ _, .OffsetOf _ _ _, h | .VTablePtr _ _ _ _ _, .Unsupported _, h
    | .TraitVTablePtr _ _, .Bool _, h | .TraitVTablePtr _ _, .Int _ _, h
    | .TraitVTablePtr _ _, .Var _ _, h | .TraitVTablePtr _ _, .SizeOf _, h
    | .TraitVTablePtr _ _, .AlignOf _, h | .TraitVTablePtr _ _, .FnPtr _ _ _ _, h
    | .TraitVTablePtr _ _, .TraitFnPtr _ _ _ _ _ _, h | .TraitVTablePtr _ _, .PtrNoProvenance _, h
    | .TraitVTablePtr _ _, .GlobalRef _ _ _, h | .TraitVTablePtr _ _, .VTablePtr _ _ _ _ _, h
    | .TraitVTablePtr _ _, .TraitConst _ _, h | .TraitVTablePtr _ _, .TypeId _, h
    | .TraitVTablePtr _ _, .OffsetOf _ _ _, h | .TraitVTablePtr _ _, .Unsupported _, h
    | .TraitConst _ _, .Bool _, h | .TraitConst _ _, .Int _ _, h
    | .TraitConst _ _, .Var _ _, h | .TraitConst _ _, .SizeOf _, h
    | .TraitConst _ _, .AlignOf _, h | .TraitConst _ _, .FnPtr _ _ _ _, h
    | .TraitConst _ _, .TraitFnPtr _ _ _ _ _ _, h | .TraitConst _ _, .PtrNoProvenance _, h
    | .TraitConst _ _, .GlobalRef _ _ _, h | .TraitConst _ _, .VTablePtr _ _ _ _ _, h
    | .TraitConst _ _, .TraitVTablePtr _ _, h | .TraitConst _ _, .TypeId _, h
    | .TraitConst _ _, .OffsetOf _ _ _, h | .TraitConst _ _, .Unsupported _, h
    | .TypeId _, .Bool _, h | .TypeId _, .Int _ _, h | .TypeId _, .Var _ _, h
    | .TypeId _, .SizeOf _, h | .TypeId _, .AlignOf _, h | .TypeId _, .FnPtr _ _ _ _, h
    | .TypeId _, .TraitFnPtr _ _ _ _ _ _, h | .TypeId _, .PtrNoProvenance _, h
    | .TypeId _, .GlobalRef _ _ _, h | .TypeId _, .VTablePtr _ _ _ _ _, h
    | .TypeId _, .TraitVTablePtr _ _, h | .TypeId _, .TraitConst _ _, h
    | .TypeId _, .OffsetOf _ _ _, h | .TypeId _, .Unsupported _, h
    | .OffsetOf _ _ _, .Bool _, h | .OffsetOf _ _ _, .Int _ _, h
    | .OffsetOf _ _ _, .Var _ _, h | .OffsetOf _ _ _, .SizeOf _, h
    | .OffsetOf _ _ _, .AlignOf _, h | .OffsetOf _ _ _, .FnPtr _ _ _ _, h
    | .OffsetOf _ _ _, .TraitFnPtr _ _ _ _ _ _, h | .OffsetOf _ _ _, .PtrNoProvenance _, h
    | .OffsetOf _ _ _, .GlobalRef _ _ _, h | .OffsetOf _ _ _, .VTablePtr _ _ _ _ _, h
    | .OffsetOf _ _ _, .TraitVTablePtr _ _, h | .OffsetOf _ _ _, .TraitConst _ _, h
    | .OffsetOf _ _ _, .TypeId _, h | .OffsetOf _ _ _, .Unsupported _, h
    | .Unsupported _, .Bool _, h | .Unsupported _, .Int _ _, h
    | .Unsupported _, .Var _ _, h | .Unsupported _, .SizeOf _, h
    | .Unsupported _, .AlignOf _, h | .Unsupported _, .FnPtr _ _ _ _, h
    | .Unsupported _, .TraitFnPtr _ _ _ _ _ _, h | .Unsupported _, .PtrNoProvenance _, h
    | .Unsupported _, .GlobalRef _ _ _, h | .Unsupported _, .VTablePtr _ _ _ _ _, h
    | .Unsupported _, .TraitVTablePtr _ _, h | .Unsupported _, .TraitConst _ _, h
    | .Unsupported _, .TypeId _, h | .Unsupported _, .OffsetOf _ _ _, h =>
      by cases h

  theorem polyConstListEqb_eq : ∀ {xs ys : List PolyConst}, polyConstListEqb xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [polyConstListEqb, Bool.and_eq_true] at h
      rw [polyConstEqb_eq h.1, polyConstListEqb_eq h.2]
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
end

theorem polyFunRefEqb_eq {a b : PolyFunRef} (h : polyFunRefEqb a b = true) : a = b := by
  rcases a with ⟨f1, ts1, cs1, trs1⟩
  rcases b with ⟨f2, ts2, cs2, trs2⟩
  simp only [polyFunRefEqb, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, hcs⟩, rfl⟩
  rw [polyConstListEqb_eq hcs]

theorem polyCalleeEqb_eq {a b : PolyCallee} (h : polyCalleeEqb a b = true) : a = b := by
  cases a <;> cases b <;> try (cases h; done)
  case Fun.Fun r1 r2 =>
    have hr := polyFunRefEqb_eq h
    subst hr; rfl
  case Trait.Trait tr1 m1 ts1 cs1 trs1 st1 tr2 m2 ts2 cs2 trs2 st2 =>
    simp only [polyCalleeEqb, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcs⟩, rfl⟩, rfl⟩
    rw [polyConstListEqb_eq hcs]
  case TraitConstInit.TraitConstInit tr1 c1 tr2 c2 =>
    simp only [polyCalleeEqb, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  case StaticInitAddr.StaticInitAddr g1 g2 =>
    simp only [polyCalleeEqb, beq_iff_eq] at h
    subst h; rfl

/-- Extract and validate `WrapOrDirect` wrapper `StorageDead` statements for `tgt → nextBb`. -/
def extractWrapDeadStmts? (blocks : PolyBlockMap) (kind : BbKind)
    (tgt nextBb : Nat) : Option (List PolyStatement) :=
  if tgt == nextBb then some []
  else
    match lookupBlock? blocks tgt with
    | some blk =>
      if blk.kind == kind && isStorageDeadList blk.statements then
        match blk.terminator with
        | .Goto n => if n == nextBb then some blk.statements else none
        | _ => none
      else none
    | none => none

theorem extractWrapDeadStmts?_sound {blocks : PolyBlockMap} {kind : BbKind}
    {tgt nextBb : Nat} {deadStmts : List PolyStatement}
    (h : extractWrapDeadStmts? blocks kind tgt nextBb = some deadStmts) :
    WrapOrDirect blocks kind tgt nextBb deadStmts := by
  simp only [extractWrapDeadStmts?] at h
  split at h
  · rename_i heq
    cases h
    exact Or.inl ⟨beq_iff_eq.mp heq, rfl⟩
  · rcases hblk : lookupBlock? blocks tgt with _ | ⟨ss, term, k⟩
    · rw [hblk] at h; simp at h
    · rw [hblk] at h
      by_cases hkd : (k == kind && isStorageDeadList ss) = true
      · simp only [hkd, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at hkd
        cases term <;> simp at h
        rcases h with ⟨hn, rfl⟩
        have hkeq : k = kind := bbKind_beq_eq hkd.1
        subst hkeq; subst hn
        exact Or.inr ⟨hkd.2, hblk⟩
      · simp [hkd] at h

/-- Extract and validate `SwitchCasesMatch` along `casePairs` and `cases`, returning per-case
    wrapper `StorageDead` lists. -/
def extractSwitchCasesDead? (blocks : PolyBlockMap) (kind : BbKind) (branchBbs : List Nat) :
    List (Int × Nat) → List (Int × Nat) → Option (List (List PolyStatement))
  | [], [] => some []
  | (iv1, brIdx) :: ps, (iv2, tgtBb) :: cs =>
    if iv1 == iv2 then
      match branchBbs[brIdx]? with
      | some brBb =>
        match extractWrapDeadStmts? blocks kind tgtBb brBb,
              extractSwitchCasesDead? blocks kind branchBbs ps cs with
        | some ds, some rest => some (ds :: rest)
        | _, _ => none
      | none => none
    else none
  | _, _ => none

theorem extractSwitchCasesDead?_sound {blocks : PolyBlockMap} {kind : BbKind}
    {branchBbs : List Nat} {casePairs cases : List (Int × Nat)}
    {caseDeads : List (List PolyStatement)}
    (h : extractSwitchCasesDead? blocks kind branchBbs casePairs cases = some caseDeads) :
    SwitchCasesMatch blocks kind branchBbs casePairs cases caseDeads := by
  induction casePairs generalizing cases caseDeads with
  | nil =>
    cases cases with
    | nil =>
      simp only [extractSwitchCasesDead?, Option.some.injEq] at h
      subst h
      trivial
    | cons => simp [extractSwitchCasesDead?] at h
  | cons p ps ih =>
    cases cases with
    | nil => simp [extractSwitchCasesDead?] at h
    | cons c cs =>
      rcases p with ⟨iv1, brIdx⟩
      rcases c with ⟨iv2, tgtBb⟩
      simp only [extractSwitchCasesDead?] at h
      split at h
      · rename_i hiv
        rcases hbr : branchBbs[brIdx]? with _ | brBb
        · rw [hbr] at h; simp at h
        · simp only [hbr] at h
          rcases hw : extractWrapDeadStmts? blocks kind tgtBb brBb with _ | ds
          · rw [hw] at h; simp at h
          · rcases hrest : extractSwitchCasesDead? blocks kind branchBbs ps cs with _ | rest
            · rw [hw, hrest] at h; simp at h
            · rw [hw, hrest] at h
              simp only [Option.some.injEq] at h
              subst h
              exact ⟨beq_iff_eq.mp hiv, ⟨brBb, hbr, extractWrapDeadStmts?_sound hw⟩, ih hrest⟩
      · simp at h

/-- Check whether a statement list is `[.StorageLive retLoc]`. -/
def isSingleStorageLive (retLoc : Nat) : List PolyStatement → Bool
  | [.StorageLive loc] => loc == retLoc
  | _ => false

theorem isSingleStorageLive_eq {retLoc : Nat} {ss : List PolyStatement}
    (h : isSingleStorageLive retLoc ss = true) :
    ss = [.StorageLive retLoc] := by
  cases ss with
  | nil => simp [isSingleStorageLive] at h
  | cons st tl =>
    cases tl with
    | cons => simp [isSingleStorageLive] at h
    | nil =>
      cases st with
      | StorageLive loc =>
        simp only [isSingleStorageLive, beq_iff_eq] at h
        subst h
        rfl
      | _ => simp [isSingleStorageLive] at h

/-- Check whether a statement list is `[.StorageDead retLoc]`. -/
def isSingleStorageDead (retLoc : Nat) : List PolyStatement → Bool
  | [.StorageDead loc] => loc == retLoc
  | _ => false

theorem isSingleStorageDead_eq {retLoc : Nat} {ss : List PolyStatement}
    (h : isSingleStorageDead retLoc ss = true) :
    ss = [.StorageDead retLoc] := by
  cases ss with
  | nil => simp [isSingleStorageDead] at h
  | cons st tl =>
    cases tl with
    | cons => simp [isSingleStorageDead] at h
    | nil =>
      cases st with
      | StorageDead loc =>
        simp only [isSingleStorageDead, beq_iff_eq] at h
        subst h
        rfl
      | _ => simp [isSingleStorageDead] at h

/-- Extract and validate `CallWrapOrDirect` for a `Call`/`CallIndirect` continuation target `tgt`. -/
def extractCallPostStmts? (blocks : PolyBlockMap) (kind : BbKind)
    (tgt nextBb : Nat) : Option (List PolyStatement) :=
  if tgt == nextBb then some []
  else
    match lookupBlock? blocks tgt with
    | some blk =>
      if blk.kind == kind then
        match blk.terminator with
        | .Goto n => if n == nextBb then some blk.statements else none
        | _ => none
      else none
    | none => none

theorem extractCallPostStmts?_sound {blocks : PolyBlockMap} {kind : BbKind}
    {tgt nextBb : Nat} {postStmts : List PolyStatement}
    (h : extractCallPostStmts? blocks kind tgt nextBb = some postStmts) :
    CallWrapOrDirect blocks kind tgt nextBb postStmts := by
  simp only [extractCallPostStmts?] at h
  split at h
  · rename_i heq
    cases h
    exact Or.inl ⟨beq_iff_eq.mp heq, rfl⟩
  · rcases hblk : lookupBlock? blocks tgt with _ | ⟨ss, term, k⟩
    · rw [hblk] at h; simp at h
    · rw [hblk] at h
      by_cases hk : (k == kind) = true
      · simp only [hk, ↓reduceIte] at h
        cases term <;> simp at h
        rcases h with ⟨hn, rfl⟩
        have hkeq : k = kind := bbKind_beq_eq hk
        subst hkeq; subst hn
        exact Or.inr hblk
      · simp [hk] at h

/-- Split a statement list ending in `.StorageLive retLoc` into `(prefix, retLoc)`. -/
def splitLastStorageLive? (retLoc : Nat) : List PolyStatement → Option (List PolyStatement)
  | [] => none
  | [.StorageLive loc] => if loc == retLoc then some [] else none
  | [_] => none
  | st :: hd :: tl =>
    (splitLastStorageLive? retLoc (hd :: tl)).map (st :: ·)

theorem splitLastStorageLive?_eq {retLoc : Nat} {ss pre : List PolyStatement}
    (h : splitLastStorageLive? retLoc ss = some pre) :
    ss = pre ++ [.StorageLive retLoc] := by
  match ss with
  | [] => simp [splitLastStorageLive?] at h
  | [st] =>
    cases st with
    | StorageLive loc =>
      simp only [splitLastStorageLive?] at h
      split at h
      · rename_i heq
        cases h
        have hloc : loc = retLoc := beq_iff_eq.mp heq
        subst hloc
        rfl
      · simp at h
    | _ => simp [splitLastStorageLive?] at h
  | st :: hd :: tl =>
    simp only [splitLastStorageLive?] at h
    cases hrec : splitLastStorageLive? retLoc (hd :: tl) with
    | none => simp [hrec] at h
    | some pre' =>
      simp only [hrec, Option.map_some, Option.some.injEq] at h
      subst h
      simpa [List.cons_append] using congrArg (st :: ·) (splitLastStorageLive?_eq hrec)

/-- Extract and validate a `SplitChain` along `nextBbs` (must be non-empty), returning
    `(steps, finalBb, finalBlk)`. -/
def extractSplitChain (blocks : PolyBlockMap) (kind : BbKind)
    (curTerm : PolyTerminator) (step0Stmts : List PolyStatement) :
    List Nat → Option (List (List PolyStatement × PolyTerminator) × Nat × PolyBasicBlock)
  | [] => none
  | [finalBb] =>
    if termNextCont? curTerm == some finalBb then
      match lookupBlock? blocks finalBb with
      | some fblk =>
        if fblk.kind == kind then
          some ([(step0Stmts, curTerm)], finalBb, fblk)
        else none
      | none => none
    else none
  | mid :: restBbs =>
    if termNextCont? curTerm == some mid then
      match lookupBlock? blocks mid with
      | some mblk =>
        if mblk.kind == kind then
          match extractSplitChain blocks kind mblk.terminator mblk.statements restBbs with
          | some (restSteps, finalBb, fblk) =>
            some ((step0Stmts, curTerm) :: restSteps, finalBb, fblk)
          | none => none
        else none
      | none => none
    else none

theorem extractSplitChain_sound {blocks : PolyBlockMap} {kind : BbKind}
    {curBb : Nat} {curTerm : PolyTerminator} {consumed step0Stmts : List PolyStatement}
    {nextBbs : List Nat}
    {steps : List (List PolyStatement × PolyTerminator)} {finalBb : Nat} {fblk : PolyBasicBlock}
    (hcur : lookupBlock? blocks curBb =
      some { statements := consumed ++ step0Stmts, terminator := curTerm, kind })
    (hex : extractSplitChain blocks kind curTerm step0Stmts nextBbs =
      some (steps, finalBb, fblk)) :
    ∃ s0 ss, steps = s0 :: ss ∧ s0 = (step0Stmts, curTerm) ∧
      SplitChain blocks kind curBb consumed steps finalBb ∧
      lookupBlock? blocks finalBb = some fblk ∧ fblk.kind = kind := by
  induction nextBbs generalizing curBb curTerm consumed step0Stmts steps with
  | nil => simp [extractSplitChain] at hex
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [extractSplitChain] at hex
      split at hex
      · rename_i hcont
        rcases hf : lookupBlock? blocks hd with _ | fblk'
        · rw [hf] at hex; simp at hex
        · rw [hf] at hex
          by_cases hfk : fblk'.kind == kind
          · simp only [hfk, ↓reduceIte] at hex
            cases hex
            have hcont' : termNextCont? curTerm = some finalBb := beq_iff_eq.mp hcont
            refine ⟨(step0Stmts, curTerm), [], rfl, rfl, ?_, hf, bbKind_beq_eq hfk⟩
            exact .cons curBb finalBb finalBb consumed step0Stmts curTerm [] hcur hcont'
              (.nil finalBb [])
          · simp [hfk] at hex
      · simp at hex
    | cons hd2 tl2 =>
      simp only [extractSplitChain] at hex
      split at hex
      · rename_i hcont
        cases hm : lookupBlock? blocks hd with
        | none => simp only [hm] at hex; simp at hex
        | some mblk =>
          simp only [hm] at hex
          by_cases hmk : mblk.kind == kind
          · simp only [hmk, ↓reduceIte] at hex
            cases hrec : extractSplitChain blocks kind mblk.terminator mblk.statements
                (hd2 :: tl2) with
            | none => simp only [hrec] at hex; simp at hex
            | some res =>
              rcases res with ⟨restSteps, fb', fblk'⟩
              simp only [hrec] at hex
              cases hex
              have hmblk' : lookupBlock? blocks hd =
                  some { statements := [] ++ mblk.statements
                         terminator := mblk.terminator
                         kind } := by
                have hkeq : mblk.kind = kind := bbKind_beq_eq hmk
                rcases mblk with ⟨mss, mterm, mk⟩
                simp at hkeq
                subst hkeq
                simp [hm]
              obtain ⟨s0', ss', _, _, hchain', hfb', hfk'⟩ := ih hmblk' hrec
              have hcont' : termNextCont? curTerm = some hd := beq_iff_eq.mp hcont
              refine ⟨(step0Stmts, curTerm), restSteps, rfl, rfl, ?_, hfb', hfk'⟩
              exact .cons curBb hd finalBb consumed step0Stmts curTerm restSteps hcur hcont' hchain'
          · simp [hmk] at hex
      · simp at hex

/-- Extract an optional `SplitChain` prefix along `splitBbs`, returning
    `(steps, finalBb, finalTerm, preStmts)`. -/
def extractPrefixSplit (blocks : PolyBlockMap) (kind : BbKind)
    (curBb : Nat) (curTerm : PolyTerminator) (rem : List PolyStatement) :
    List Nat →
    Option (List (List PolyStatement × PolyTerminator) × Nat × PolyTerminator × List PolyStatement)
  | [] => some ([], curBb, curTerm, rem)
  | splitBbs@(_ :: _) =>
    match extractSplitChain blocks kind curTerm rem splitBbs with
    | some (steps, finalBb, fblk) => some (steps, finalBb, fblk.terminator, fblk.statements)
    | none => none

theorem extractPrefixSplit_sound {blocks : PolyBlockMap} {kind : BbKind}
    {curBb finalBb : Nat} {curTerm fterm : PolyTerminator}
    {consumed rem preStmts : List PolyStatement} {splitBbs : List Nat}
    {steps : List (List PolyStatement × PolyTerminator)}
    (hcur : lookupBlock? blocks curBb =
      some { statements := consumed ++ rem, terminator := curTerm, kind })
    (hex : extractPrefixSplit blocks kind curBb curTerm rem splitBbs =
      some (steps, finalBb, fterm, preStmts)) :
    ∃ finalPrefix,
      PrefixSplit blocks kind curBb consumed rem steps finalBb finalPrefix ∧
      lookupBlock? blocks finalBb =
        some { statements := finalPrefix ++ preStmts, terminator := fterm, kind } := by
  cases splitBbs with
  | nil =>
    simp only [extractPrefixSplit, Option.some.injEq, Prod.mk.injEq] at hex
    rcases hex with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨consumed, .none curBb consumed rem, hcur⟩
  | cons hd tl =>
    simp only [extractPrefixSplit] at hex
    cases hchain : extractSplitChain blocks kind curTerm rem (hd :: tl) with
    | none => simp [hchain] at hex
    | some res =>
      rcases res with ⟨steps', fb', fblk⟩
      simp only [hchain, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨s0, ss, hsteps, hs0, hsc, hfb, hfk⟩ := extractSplitChain_sound hcur hchain
      subst hsteps; subst hs0
      refine ⟨[], .some curBb fb' consumed (rem, curTerm) ss hsc, ?_⟩
      rcases fblk with ⟨fss, ft0, fk0⟩
      simp at hfk
      subst hfk
      simpa using hfb

mutual
  /-- Translation-validation certificate for a single `MiniRust.LLBC.Statement`. -/
  inductive LowerStmtCert where
    | basic (nStmts : Nat)
    | basicSplit (nextBbs : List Nat) (nPost : Nat)
    | ret
    | ub
    | uwResume
    | uwTerm
    | brk (target : Nat)
    | cont (target : Nat)
    | panic
    | call (nextBb : Nat) (uwBb? : Option Nat) (uwBody : LowerCert) (splitBbs : List Nat := [])
    | dropCond (nextBb : Nat)
    | dropPrecise (afterBb nextBb retLoc : Nat)
        (uwBb? : Option Nat) (uwBody : LowerCert) (splitBbs : List Nat := [])
    | dropPrecisePacked (directBb afterDirectBb stagedBb afterStagedBb nextBb retLoc tmpLoc : Nat)
        (uwDirectBb? uwStagedBb? : Option Nat) (uwBody : LowerCert) (splitBbs : List Nat := [])
    | assert (nextBb failBb : Nat) (splitBbs : List Nat := [])
    | loop (headBb : Nat) (afterBb? : Option Nat) (body : LowerCert)
    | loopDiverge (headBb brkBb : Nat) (body : LowerCert)
    | switch (casePairs : List (Int × Nat)) (branchBbs : List Nat) (joinBb? : Option Nat)
        (branches : LowerBranchCerts) (splitBbs : List Nat := [])
    deriving Inhabited

  /-- Top-level certificate list for `LowersToBlock` / `LowersToFun`. -/
  inductive LowerCert where
    | nil
    | cons (hd : LowerStmtCert) (tl : LowerCert)
    deriving Inhabited

  /-- Branch certificate list for `Switch` statements. -/
  inductive LowerBranchCerts where
    | nil
    | cons (hd : LowerCert) (tl : LowerBranchCerts)
    deriving Inhabited
end

/-- Check whether a `LowerCert` is empty. -/
def LowerCert.isEmpty : LowerCert → Bool
  | .nil => true
  | .cons _ _ => false

theorem LowerCert.isEmpty_eq_nil {c : LowerCert} (h : c.isEmpty = true) : c = .nil := by
  cases c <;> simp [LowerCert.isEmpty] at h ⊢

/-- Convert a `List LowerStmtCert` into `LowerCert`. -/
def LowerCert.ofList : List LowerStmtCert → LowerCert
  | [] => .nil
  | c :: cs => .cons c (LowerCert.ofList cs)

/-- Convert a `List (List LowerStmtCert)` into `LowerBranchCerts`. -/
def LowerBranchCerts.ofList : List (List LowerStmtCert) → LowerBranchCerts
  | [] => .nil
  | c :: cs => .cons (LowerCert.ofList c) (LowerBranchCerts.ofList cs)

/-- Check if `curTerm` is an `Abort` terminator with `(.Local 0)`. -/
def isAbortLocal0 : PolyTerminator → Bool
  | .Intrinsic .Abort [] (.Local 0) none => true
  | _ => false

theorem isAbortLocal0_eq {t : PolyTerminator} (h : isAbortLocal0 t = true) :
    t = .Intrinsic .Abort [] (.Local 0) none := by
  cases t with
  | Intrinsic op args ret nextOpt =>
    cases op with
    | Abort =>
      cases args with
      | cons => simp [isAbortLocal0] at h
      | nil =>
        cases ret with
        | Local id =>
          cases id with
          | zero =>
            cases nextOpt with
            | none => rfl
            | some => simp [isAbortLocal0] at h
          | succ => simp [isAbortLocal0] at h
        | _ => simp [isAbortLocal0] at h
    | _ => simp [isAbortLocal0] at h
  | _ => simp [isAbortLocal0] at h

/-- Check whether `curTerm` matches the expected fallthrough terminator for `(kind, exits, ft)`. -/
def checkFallthroughTerm (kind : BbKind) (exits : PolyStructuredExits)
    (ft : FallthroughKind) (curTerm : PolyTerminator) : Bool :=
  match ft with
  | .normal | .loopEntry =>
    match exits.normal, curTerm with
    | some nextBb, .Goto tgt => tgt == nextBb
    | _, _ => false
  | .ret =>
    if kind == .Regular then
      match curTerm with | .Return => true | _ => false
    else
      isAbortLocal0 curTerm
  | .resume =>
    if kind == .Cleanup then
      match curTerm with | .ResumeUnwind => true | _ => false
    else
      isAbortLocal0 curTerm
  | .diverge => false

/-- Helper validating an optional current block `(curBb, curBlk?)` with invariant
    `curBlk?.map (·.statements) = some rem` (when starting a fresh block, `consumed = []`). -/
def enterBlockOpt (blocks : PolyBlockMap) (kind : BbKind) (bb : Nat) :
    Option (PolyTerminator × List PolyStatement) :=
  match lookupBlock? blocks bb with
  | some blk =>
    if blk.kind == kind then some (blk.terminator, blk.statements)
    else none
  | none => none

theorem enterBlockOpt_sound {blocks : PolyBlockMap} {kind : BbKind} {bb : Nat}
    {term : PolyTerminator} {ss : List PolyStatement}
    (h : enterBlockOpt blocks kind bb = some (term, ss)) :
    lookupBlock? blocks bb = some { statements := [] ++ ss, terminator := term, kind } := by
  simp only [enterBlockOpt] at h
  cases hblk : lookupBlock? blocks bb with
  | none => simp [hblk] at h
  | some blk =>
    simp only [hblk] at h
    split at h
    · rename_i hk
      cases h
      have hkeq : blk.kind = kind := bbKind_beq_eq hk
      rcases blk with ⟨bss, bterm, bk⟩
      simp at hkeq
      subst hkeq
      simp
    · simp at h

/-- Active block state when checking `LowersToStmtList`: either inside an existing
    `PolyBasicBlock` with `terminator = term` and `statements = consumed ++ rem`,
    or at an unallocated `empty` normal-exit block (`consumed = []`, `rem = []`). -/
inductive BlockCursor where
  | block (term : PolyTerminator) (consumed rem : List PolyStatement)
  | emptyNormal
  deriving Repr

/-- Build initial `BlockCursor` at block `bb`.
    For `ft = .normal` with `exits.normal = some n` and `bb == n`, returns `.emptyNormal` directly
    so empty normal-exit branches (e.g. empty `Switch` branches jumping directly to `joinBb`)
    succeed without requiring `bb` to be a `Goto n` block. For `ft = .loopEntry`, `.emptyNormal`
    is never returned so the loop header block must strictly exist with matching `kind`. -/
def initBlockCursor (blocks : PolyBlockMap) (kind : BbKind) (bb : Nat)
    (exits : PolyStructuredExits) (ft : FallthroughKind) : Option BlockCursor :=
  match ft, exits.normal with
  | .normal, some n =>
    if bb == n then some .emptyNormal
    else (enterBlockOpt blocks kind bb).map fun (term, ss) => .block term [] ss
  | _, _ =>
    (enterBlockOpt blocks kind bb).map fun (term, ss) => .block term [] ss

/-- Validate and enter a non-empty `onUnwind` block cursor, returning `(uwBb, uwCur, uwDeads)`. -/
def checkUnwindCursor? (blocks : PolyBlockMap) (kind : BbKind)
    (exits : PolyStructuredExits) (onUnwind : LLBCBlock)
    (uwOpt uwBb? : Option Nat) : Option (Nat × BlockCursor × List PolyStatement) :=
  match uwOpt, uwBb? with
  | some uwTgt, some uwBb =>
    if !onUnwind.statements.isEmpty then
      match extractWrapDeadStmts? blocks (uwKind kind) uwTgt uwBb with
      | some uwDeads =>
        (initBlockCursor blocks (uwKind kind) uwBb (exits.withNormal none) .resume).map
          fun cur => (uwBb, cur, uwDeads)
      | none => none
    else none
  | _, _ => none

mutual
  /-- Kernel-reducible checker for `LowersToStmtList`, structurally recursive on `certs`. -/
  def checkLowersToStmtList (dec : DecLoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
      (pfLocals : List (Nat × PolyTyId))
      (kind : BbKind) (curBb : Nat) (cur : BlockCursor)
      (exits : PolyStructuredExits) (ft : FallthroughKind)
      (stmts : List LLBCStmt) (certs : LowerCert) : Bool :=
    match certs with
    | .nil =>
      match stmts with
      | [] =>
        match cur with
        | .emptyNormal =>
          match ft, exits.normal with
          | .normal, some n => curBb == n
          | _, _ => false
        | .block curTerm _ rem =>
          rem.isEmpty && checkFallthroughTerm kind exits ft curTerm
      | _ :: _ => false
    | .cons cert restCerts =>
      match stmts with
      | [] => false
      | s :: restStmts =>
        match cur with
        | .emptyNormal => false
        | .block curTerm consumed rem =>
          match cert, s with
          | .basic nStmts, _ =>
            let sPolys := rem.take nStmts
            let rem' := rem.drop nStmts
            dec.stmtLowersWithLocals pfLocals argCount s sPolys &&
            checkLowersToStmtList dec blocks argCount pfLocals kind curBb
              (.block curTerm (consumed ++ sPolys) rem') exits ft restStmts restCerts
          | .basicSplit nextBbs nPost, _ =>
            match extractSplitChain blocks kind curTerm rem nextBbs with
            | some (steps, finalBb, fblk) =>
              let postStmts := fblk.statements.take nPost
              let rem' := fblk.statements.drop nPost
              dec.stmtSplitLowersWithLocals pfLocals argCount s steps postStmts &&
              checkLowersToStmtList dec blocks argCount pfLocals kind finalBb
                (.block fblk.terminator postStmts rem') exits ft.afterStep restStmts restCerts
            | none => false
          | .ret, .Return =>
            restCerts.isEmpty && rem.isEmpty &&
            checkFallthroughTerm kind exits .ret curTerm
          | .ub, .UndefinedBehavior =>
            restCerts.isEmpty && rem.isEmpty &&
            match curTerm with | .Unreachable => true | _ => false
          | .uwResume, .UnwindResume =>
            restCerts.isEmpty && rem.isEmpty &&
            checkFallthroughTerm kind exits .resume curTerm
          | .uwTerm, .UnwindTerminate _ =>
            restCerts.isEmpty && rem.isEmpty && isAbortLocal0 curTerm
          | .brk target, .Break depth =>
            restCerts.isEmpty && rem.isEmpty &&
            (exits.brk[depth]? == some target) &&
            match curTerm with | .Goto tgt => tgt == target | _ => false
          | .cont target, .Continue depth =>
            restCerts.isEmpty && rem.isEmpty &&
            (exits.cont[depth]? == some target) &&
            match curTerm with | .Goto tgt => tgt == target | _ => false
          | .panic, .Panic _ _ =>
            restCerts.isEmpty && rem.isEmpty && isAbortLocal0 curTerm
          | .call nextBb uwBb? uwBody splitBbs, .Call c dest onUnwind =>
            match extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
            | none => false
            | some (steps, _, callTerm, preStmts) =>
              match callTerm with
              | .Call callee cc args retPlace (some nextTgt) uwOpt =>
                (match extractCallPostStmts? blocks kind nextTgt nextBb with
                 | some postStmts =>
                   if uwBody.isEmpty then
                     onUnwind.statements.isEmpty && uwOpt.isNone && uwBb?.isNone &&
                     dec.callFullLowersWithLocals pfLocals c dest steps preStmts callee cc args retPlace postStmts []
                   else
                     match checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? with
                     | some (uwBb, uwCur, uwDeads) =>
                       dec.callFullLowersWithLocals pfLocals c dest steps preStmts callee cc args retPlace
                         postStmts uwDeads &&
                       checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
                         (exits.withNormal none) .resume onUnwind.statements uwBody
                     | none => false
                 | none => false) &&
                match initBlockCursor blocks kind nextBb exits ft.afterStep with
                | some nextCur =>
                  checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
                    restStmts restCerts
                | none => false
              | .CallIndirect fnVal cc args retPlace (some nextTgt) uwOpt =>
                (match extractCallPostStmts? blocks kind nextTgt nextBb with
                 | some postStmts =>
                   if uwBody.isEmpty then
                     onUnwind.statements.isEmpty && uwOpt.isNone && uwBb?.isNone &&
                     dec.callIndFullLowersWithLocals pfLocals c dest steps preStmts fnVal cc args retPlace postStmts []
                   else
                     match checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? with
                     | some (uwBb, uwCur, uwDeads) =>
                       dec.callIndFullLowersWithLocals pfLocals c dest steps preStmts fnVal cc args retPlace
                         postStmts uwDeads &&
                       checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
                         (exits.withNormal none) .resume onUnwind.statements uwBody
                     | none => false
                 | none => false) &&
                match initBlockCursor blocks kind nextBb exits ft.afterStep with
                | some nextCur =>
                  checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
                    restStmts restCerts
                | none => false
              | _ => false
          | .dropCond nextBb, .Drop place fnPtr .Conditional _ =>
            rem.isEmpty &&
            dec.dropLowers place fnPtr .Conditional none &&
            match curTerm with
            | .Goto tgt =>
              (tgt == nextBb) &&
              match initBlockCursor blocks kind nextBb exits ft.afterStep with
              | some nextCur =>
                checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
                  restStmts restCerts
              | none => false
            | _ => false
          | .dropPrecise afterBb nextBb retLoc uwBb? uwBody splitBbs,
            .Drop place fnPtr .Precise onUnwind =>
            match extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
            | none => false
            | some (steps, _, dropTerm, preStmts) =>
              isSingleStorageLive retLoc preStmts &&
              match dropTerm with
              | .Call callee .Rust [arg] (.Local retLoc') (some afterBb') uwOpt =>
                (retLoc' == retLoc) && (afterBb' == afterBb) &&
                (match enterBlockOpt blocks kind afterBb with
                 | some (.Goto tgt, afterStmts) =>
                   (tgt == nextBb) &&
                   match afterStmts with
                   | .StorageDead loc :: placeDeadStmts =>
                     (loc == retLoc) &&
                     isStorageDeadList placeDeadStmts &&
                     if uwBody.isEmpty then
                       onUnwind.statements.isEmpty && uwOpt.isNone && uwBb?.isNone &&
                       dec.dropPreciseWithStepsLowersWithLocals pfLocals place fnPtr steps (.StorageLive retLoc)
                         callee arg retLoc placeDeadStmts []
                     else
                       match checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? with
                       | some (uwBb, uwCur, uwDeads) =>
                         dec.dropPreciseWithStepsLowersWithLocals pfLocals place fnPtr steps (.StorageLive retLoc)
                           callee arg retLoc placeDeadStmts uwDeads &&
                         checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
                           (exits.withNormal none) .resume onUnwind.statements uwBody
                       | none => false
                   | _ => false
                 | _ => false) &&
                match initBlockCursor blocks kind nextBb exits ft.afterStep with
                | some nextCur =>
                  checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
                    restStmts restCerts
                | none => false
              | _ => false
          | .dropPrecisePacked directBb afterDirectBb stagedBb afterStagedBb nextBb
              retLoc tmpLoc uwDirectBb? uwStagedBb? uwBody splitBbs,
            .Drop place fnPtr .Precise onUnwind =>
            match extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
            | none => false
            | some (steps, _, dropTerm, preStmts) =>
              preStmts.isEmpty &&
              match dropTerm with
              | .Switch needStageCond [(1, stagedBb')] directBb' =>
                (stagedBb' == stagedBb) && (directBb' == directBb) &&
                match enterBlockOpt blocks kind directBb,
                      enterBlockOpt blocks kind afterDirectBb,
                      enterBlockOpt blocks kind stagedBb,
                      enterBlockOpt blocks kind afterStagedBb with
                | some (.Call callee .Rust [directArg] (.Local retLocD) (some afterDirectBb') uwDirectOpt, directStmts),
                  some (.Goto tgtD, adStmts),
                  some (.Call stagedCallee .Rust [stagedArg] (.Local retLocS) (some afterStagedBb') uwStagedOpt, sStmts),
                  some (.Goto tgtS, asStmts) =>
                  polyCalleeEqb callee stagedCallee &&
                  (retLocD == retLoc) && (afterDirectBb' == afterDirectBb) &&
                  isSingleStorageLive retLoc directStmts &&
                  (tgtD == nextBb) &&
                  (retLocS == retLoc) && (afterStagedBb' == afterStagedBb) &&
                  (tgtS == nextBb) &&
                  (match adStmts, splitLastStorageLive? retLoc sStmts, asStmts with
                   | .StorageDead rLocD :: directDeadTail,
                     some stagedStmts,
                     .StorageDead tLocS :: .StorageDead rLocS :: stagedDeadTail =>
                     (rLocD == retLoc) && (tLocS == tmpLoc) && (rLocS == retLoc) &&
                     isStorageDeadList directDeadTail &&
                     isStorageDeadList stagedDeadTail &&
                     if uwBody.isEmpty then
                       onUnwind.statements.isEmpty &&
                       uwDirectOpt.isNone && uwDirectBb?.isNone &&
                       uwStagedOpt.isNone && uwStagedBb?.isNone &&
                       dec.dropPackedLowersWithLocals pfLocals place fnPtr steps needStageCond callee directArg retLoc
                         stagedStmts stagedArg tmpLoc directDeadTail stagedDeadTail [] []
                     else
                       match checkUnwindCursor? blocks kind exits onUnwind uwDirectOpt uwDirectBb?,
                             checkUnwindCursor? blocks kind exits onUnwind uwStagedOpt uwStagedBb? with
                       | some (uwBbD, uwCurD, uwDeadsD), some (uwBbS, uwCurS, uwDeadsS) =>
                         dec.dropPackedLowersWithLocals pfLocals place fnPtr steps needStageCond callee directArg retLoc
                           stagedStmts stagedArg tmpLoc directDeadTail stagedDeadTail
                           uwDeadsD uwDeadsS &&
                         checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBbD uwCurD
                           (exits.withNormal none) .resume onUnwind.statements uwBody &&
                         checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBbS uwCurS
                           (exits.withNormal none) .resume onUnwind.statements uwBody
                       | _, _ => false
                   | _, _, _ => false) &&
                  match initBlockCursor blocks kind nextBb exits ft.afterStep with
                  | some nextCur =>
                    checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
                      restStmts restCerts
                  | none => false
                | _, _, _, _ => false
              | _ => false
          | .assert nextBb failBb splitBbs, .Assert data onUnwind =>
            match extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
            | none => false
            | some (steps, _, assertTerm, preStmts) =>
              preStmts.isEmpty &&
              match assertTerm with
              | .Switch cond [(okTag, okTgt)] failBb' =>
                (failBb' == failBb) &&
                (okTag == if data.expected then 1 else 0) &&
                (match enterBlockOpt blocks kind failBb,
                       extractWrapDeadStmts? blocks kind okTgt nextBb with
                 | some (fterm, failStmts), some okDeads =>
                   isAbortLocal0 fterm && isStorageDeadList failStmts &&
                   dec.assertWithStepsLowersWithLocals pfLocals data onUnwind steps cond okDeads failStmts
                 | _, _ => false) &&
                match initBlockCursor blocks kind nextBb exits ft.afterStep with
                | some nextCur =>
                  checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
                    restStmts restCerts
                | none => false
              | _ => false
          | .loop headBb (some afterBb) bodyCerts, .Loop body =>
            rem.isEmpty &&
            match curTerm with
            | .Goto tgt =>
              (tgt == headBb) &&
              (match initBlockCursor blocks kind headBb
                  (exits.enterLoop afterBb headBb) .loopEntry with
               | some headCur =>
                 checkLowersToStmtList dec blocks argCount pfLocals kind headBb headCur
                   (exits.enterLoop afterBb headBb) .loopEntry body.statements bodyCerts
               | none => false) &&
              (match initBlockCursor blocks kind afterBb exits ft.afterStep with
               | some afterCur =>
                 checkLowersToStmtList dec blocks argCount pfLocals kind afterBb afterCur
                   exits ft.afterStep restStmts restCerts
               | none => false)
            | _ => false
          | .loopDiverge headBb brkBb bodyCerts, .Loop body =>
            restCerts.isEmpty && rem.isEmpty &&
            noBreakAtDepth 0 body &&
            (match exits.normal with | some n => brkBb == n | none => true) &&
            match curTerm with
            | .Goto tgt =>
              (tgt == headBb) &&
              match initBlockCursor blocks kind headBb
                  (exits.enterLoop brkBb headBb) .loopEntry with
              | some headCur =>
                checkLowersToStmtList dec blocks argCount pfLocals kind headBb headCur
                  (exits.enterLoop brkBb headBb) .loopEntry body.statements bodyCerts
              | none => false
            | _ => false
          | .switch casePairs branchBbs (some joinBb) branchCerts splitBbs, .Switch data branches =>
            match extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
            | none => false
            | some (steps, _, swTerm, preStmts) =>
              preStmts.isEmpty &&
              match swTerm with
              | .Switch scrut cases fbTgt =>
                (match extractSwitchCasesDead? blocks kind branchBbs casePairs cases,
                       branchBbs[data.fallback]?.bind
                         (extractWrapDeadStmts? blocks kind fbTgt ·) with
                 | some caseDeads, some fbDeads =>
                   dec.switchWithStepsLowersWithLocals pfLocals data branches steps scrut casePairs (fbDeads :: caseDeads)
                 | _, _ => false) &&
                checkLowersToBranches dec blocks argCount pfLocals kind branchBbs
                  (exits.withNormal (some joinBb)) .normal branches branchCerts &&
                match initBlockCursor blocks kind joinBb exits ft.afterStep with
                | some joinCur =>
                  checkLowersToStmtList dec blocks argCount pfLocals kind joinBb joinCur
                    exits ft.afterStep restStmts restCerts
                | none => false
              | _ => false
          | .switch casePairs branchBbs none branchCerts splitBbs, .Switch data branches =>
            restCerts.isEmpty &&
            match extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
            | none => false
            | some (steps, _, swTerm, preStmts) =>
              preStmts.isEmpty &&
              match swTerm with
              | .Switch scrut cases fbTgt =>
                (match extractSwitchCasesDead? blocks kind branchBbs casePairs cases,
                       branchBbs[data.fallback]?.bind
                         (extractWrapDeadStmts? blocks kind fbTgt ·) with
                 | some caseDeads, some fbDeads =>
                   dec.switchWithStepsLowersWithLocals pfLocals data branches steps scrut casePairs (fbDeads :: caseDeads)
                 | _, _ => false) &&
                checkLowersToBranches dec blocks argCount pfLocals kind branchBbs
                  (if restStmts.isEmpty then exits else exits.withNormal none)
                  (if restStmts.isEmpty then ft.afterStep else .diverge)
                  branches branchCerts
              | _ => false
          | _, _ => false

  /-- Pairwise checker for `Switch` branches, structurally recursive on `branchCerts`. -/
  def checkLowersToBranches (dec : DecLoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
      (pfLocals : List (Nat × PolyTyId))
      (kind : BbKind) (branchBbs : List Nat) (exits : PolyStructuredExits) (ft : FallthroughKind)
      (branches : List LLBCBlock) (branchCerts : LowerBranchCerts) : Bool :=
    match branchCerts with
    | .nil =>
      match branchBbs, branches with
      | [], [] => true
      | _, _ => false
    | .cons bCert restCerts =>
      match branchBbs, branches with
      | brBb :: restBbs, br :: restBrs =>
        (match initBlockCursor blocks kind brBb exits ft with
         | some brCur =>
           checkLowersToStmtList dec blocks argCount pfLocals kind brBb brCur exits ft br.statements bCert
         | none => false) &&
        checkLowersToBranches dec blocks argCount pfLocals kind restBbs exits ft restBrs restCerts
      | _, _ => false
end

/-- Well-formedness invariant relating `BlockCursor` to `lookupBlock?`. -/
def BlockCursor.Inv (blocks : PolyBlockMap) (kind : BbKind) (bb : Nat)
    (exits : PolyStructuredExits) (ft : FallthroughKind) : BlockCursor → Prop
  | .emptyNormal => ft = .normal ∧ ∃ n, exits.normal = some n ∧ bb = n
  | .block term consumed rem =>
    lookupBlock? blocks bb = some { statements := consumed ++ rem, terminator := term, kind }

theorem initBlockCursor_inv {blocks : PolyBlockMap} {kind : BbKind} {bb : Nat}
    {exits : PolyStructuredExits} {ft : FallthroughKind} {cur : BlockCursor}
    (h : initBlockCursor blocks kind bb exits ft = some cur) :
    cur.Inv blocks kind bb exits ft := by
  unfold initBlockCursor at h
  cases ft with
  | normal =>
    dsimp only at h
    cases hn : exits.normal with
    | none =>
      rw [hn] at h; dsimp only at h
      rcases he : enterBlockOpt blocks kind bb with _ | ⟨term, ss⟩
      · simp [he] at h
      · simp only [he, Option.map_some, Option.some.injEq] at h
        subst h
        exact enterBlockOpt_sound he
    | some n =>
      rw [hn] at h; dsimp only at h
      by_cases hbb : bb = n
      · simp only [hbb, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨rfl, n, hn, hbb⟩
      · simp only [beq_iff_eq, hbb, ↓reduceIte] at h
        rcases he : enterBlockOpt blocks kind bb with _ | ⟨term, ss⟩
        · simp [he] at h
        · simp only [he, Option.map_some, Option.some.injEq] at h
          subst h
          exact enterBlockOpt_sound he
  | loopEntry | ret | resume | diverge =>
    dsimp only at h
    rcases he : enterBlockOpt blocks kind bb with _ | ⟨term, ss⟩
    · simp [he] at h
    · simp only [he, Option.map_some, Option.some.injEq] at h
      subst h
      exact enterBlockOpt_sound he

theorem initBlockCursor_consumed {blocks : PolyBlockMap} {kind : BbKind} {bb : Nat}
    {exits : PolyStructuredExits} {ft : FallthroughKind} {cur : BlockCursor}
    (h : initBlockCursor blocks kind bb exits ft = some cur) :
    match cur with | .emptyNormal => True | .block _ c _ => c = [] := by
  unfold initBlockCursor at h
  cases ft with
  | normal =>
    dsimp only at h
    cases hn : exits.normal with
    | none =>
      rw [hn] at h; dsimp only at h
      cases he : enterBlockOpt blocks kind bb with
      | none => simp [he] at h
      | some p => simp only [he, Option.map_some, Option.some.injEq] at h; subst h; rfl
    | some n =>
      rw [hn] at h; dsimp only at h
      by_cases hbb : bb = n
      · simp only [hbb, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; trivial
      · simp only [beq_iff_eq, hbb, ↓reduceIte] at h
        cases he : enterBlockOpt blocks kind bb with
        | none => simp [he] at h
        | some p => simp only [he, Option.map_some, Option.some.injEq] at h; subst h; rfl
  | loopEntry | ret | resume | diverge =>
    dsimp only at h
    cases he : enterBlockOpt blocks kind bb with
    | none => simp [he] at h
    | some p => simp only [he, Option.map_some, Option.some.injEq] at h; subst h; rfl

private theorem checkFallthroughTerm_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb : Nat} {consumed : List PolyStatement} {curTerm : PolyTerminator}
    {exits : PolyStructuredExits} {ft : FallthroughKind}
    (hblk : lookupBlock? blocks curBb =
      some { statements := consumed ++ [], terminator := curTerm, kind })
    (hft : checkFallthroughTerm kind exits ft curTerm = true) :
    LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed [] exits ft [] := by
  simp only [List.append_nil] at hblk
  cases ft with
  | normal =>
    simp only [checkFallthroughTerm] at hft
    rcases hn : exits.normal with _ | nextBb
    · rw [hn] at hft; simp at hft
    · rw [hn] at hft
      cases curTerm <;> simp at hft
      subst hft
      exact .fallthroughNormal kind curBb _ consumed exits hn (Or.inr hblk)
  | loopEntry =>
    simp only [checkFallthroughTerm] at hft
    rcases hn : exits.normal with _ | nextBb
    · rw [hn] at hft; simp at hft
    · rw [hn] at hft
      cases curTerm <;> simp at hft
      subst hft
      exact .fallthroughLoopEntry kind curBb _ consumed exits hn hblk
  | ret =>
    simp only [checkFallthroughTerm] at hft
    cases kind
    · have hreg : (BbKind.Regular == .Regular) = true := rfl
      simp only [hreg, ↓reduceIte] at hft
      cases curTerm <;> simp at hft
      exact .fallthroughRet .Regular curBb consumed exits (by simpa [hreg] using hblk)
    · have hcl : (BbKind.Cleanup == .Regular) = false := rfl
      simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hft
      have hterm := isAbortLocal0_eq hft
      subst hterm
      exact .fallthroughRet .Cleanup curBb consumed exits (by simpa [hcl] using hblk)
    · have hca : (BbKind.Catch == .Regular) = false := rfl
      simp only [hca, Bool.false_eq_true, ↓reduceIte] at hft
      have hterm := isAbortLocal0_eq hft
      subst hterm
      exact .fallthroughRet .Catch curBb consumed exits (by simpa [hca] using hblk)
    · have hte : (BbKind.Terminate == .Regular) = false := rfl
      simp only [hte, Bool.false_eq_true, ↓reduceIte] at hft
      have hterm := isAbortLocal0_eq hft
      subst hterm
      exact .fallthroughRet .Terminate curBb consumed exits (by simpa [hte] using hblk)
  | resume =>
    simp only [checkFallthroughTerm] at hft
    cases kind
    · have hreg : (BbKind.Regular == .Cleanup) = false := rfl
      simp only [hreg, Bool.false_eq_true, ↓reduceIte] at hft
      have hterm := isAbortLocal0_eq hft
      subst hterm
      exact .fallthroughResume .Regular curBb consumed exits (by simpa [hreg] using hblk)
    · have hcl : (BbKind.Cleanup == .Cleanup) = true := rfl
      simp only [hcl, ↓reduceIte] at hft
      cases curTerm <;> simp at hft
      exact .fallthroughResume .Cleanup curBb consumed exits (by simpa [hcl] using hblk)
    · have hca : (BbKind.Catch == .Cleanup) = false := rfl
      simp only [hca, Bool.false_eq_true, ↓reduceIte] at hft
      have hterm := isAbortLocal0_eq hft
      subst hterm
      exact .fallthroughResume .Catch curBb consumed exits (by simpa [hca] using hblk)
    · have hte : (BbKind.Terminate == .Cleanup) = false := rfl
      simp only [hte, Bool.false_eq_true, ↓reduceIte] at hft
      have hterm := isAbortLocal0_eq hft
      subst hterm
      exact .fallthroughResume .Terminate curBb consumed exits (by simpa [hte] using hblk)
  | diverge => simp [checkFallthroughTerm] at hft

private theorem checkRetStep_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {restCerts : LowerCert} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : (restCerts.isEmpty && rem.isEmpty && checkFallthroughTerm kind exits .ret curTerm) = true) :
    ∃ c r, (c = consumed ∧ r = rem) ∧
      LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb c r exits ft (.Return :: restStmts) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨_, rfl⟩, hft⟩
  have hlow := checkFallthroughTerm_sound (dec := dec) (argCount := argCount) (pfLocals := pfLocals) hinv hft
  cases hlow with
  | fallthroughRet _ _ _ _ hblk =>
    exact ⟨consumed, [], ⟨rfl, rfl⟩, .ret kind curBb consumed exits ft restStmts hblk⟩

private theorem checkUbStep_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {restCerts : LowerCert} {restStmts : List LLBCStmt}
    (h : (restCerts.isEmpty && rem.isEmpty &&
      match curTerm with | .Unreachable => true | _ => false) = true)
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem)) :
    ∃ c r, (c = consumed ∧ r = rem) ∧
      LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb c r exits ft
        (.UndefinedBehavior :: restStmts) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨_, rfl⟩, ht⟩
  cases curTerm <;> simp at ht
  simp only [BlockCursor.Inv, List.append_nil] at hinv
  exact ⟨consumed, [], ⟨rfl, rfl⟩, .ub kind curBb consumed exits ft restStmts hinv⟩

private theorem checkUwResumeStep_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {restCerts : LowerCert} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : (restCerts.isEmpty && rem.isEmpty &&
      checkFallthroughTerm kind exits .resume curTerm) = true) :
    ∃ c r, (c = consumed ∧ r = rem) ∧
      LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb c r exits ft
        (.UnwindResume :: restStmts) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨_, rfl⟩, hft⟩
  have hlow := checkFallthroughTerm_sound (dec := dec) (argCount := argCount) (pfLocals := pfLocals) hinv hft
  cases hlow with
  | fallthroughResume _ _ _ _ hblk =>
    exact ⟨consumed, [], ⟨rfl, rfl⟩, .uwResume kind curBb consumed exits ft restStmts hblk⟩

private theorem checkUwTermStep_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {restCerts : LowerCert} {funId : MiniRust.LLBC.FunDeclId} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : (restCerts.isEmpty && rem.isEmpty && isAbortLocal0 curTerm) = true) :
    ∃ c r, (c = consumed ∧ r = rem) ∧
      LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb c r exits ft
        (.UnwindTerminate funId :: restStmts) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨_, rfl⟩, ht⟩
  have hterm := isAbortLocal0_eq ht
  subst hterm
  simp only [BlockCursor.Inv, List.append_nil] at hinv
  exact ⟨consumed, [], ⟨rfl, rfl⟩, .uwTerminate kind curBb consumed exits ft funId restStmts hinv⟩

private theorem checkBrkStep_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb depth target : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {restCerts : LowerCert} {restStmts : List LLBCStmt}
    (h : (restCerts.isEmpty && rem.isEmpty && (exits.brk[depth]? == some target) &&
      match curTerm with | .Goto tgt => tgt == target | _ => false) = true)
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem)) :
    ∃ c r, (c = consumed ∧ r = rem) ∧
      LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb c r exits ft
        (.Break depth :: restStmts) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, rfl⟩, hget⟩, ht⟩
  cases curTerm <;> simp at ht
  subst ht
  simp only [BlockCursor.Inv, List.append_nil] at hinv
  exact ⟨consumed, [], ⟨rfl, rfl⟩, .brk kind curBb depth _ consumed exits ft restStmts hget hinv⟩

private theorem checkContStep_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb depth target : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {restCerts : LowerCert} {restStmts : List LLBCStmt}
    (h : (restCerts.isEmpty && rem.isEmpty && (exits.cont[depth]? == some target) &&
      match curTerm with | .Goto tgt => tgt == target | _ => false) = true)
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem)) :
    ∃ c r, (c = consumed ∧ r = rem) ∧
      LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb c r exits ft
        (.Continue depth :: restStmts) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, rfl⟩, hget⟩, ht⟩
  cases curTerm <;> simp at ht
  subst ht
  simp only [BlockCursor.Inv, List.append_nil] at hinv
  exact ⟨consumed, [], ⟨rfl, rfl⟩, .cont kind curBb depth _ consumed exits ft restStmts hget hinv⟩

private theorem checkPanicStep_sound {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {restCerts : LowerCert} {c0 : LLBCCall} {onUnwind : LLBCBlock}
    {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : (restCerts.isEmpty && rem.isEmpty && isAbortLocal0 curTerm) = true) :
    ∃ c r, (c = consumed ∧ r = rem) ∧
      LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb c r exits ft
        (.Panic c0 onUnwind :: restStmts) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨_, rfl⟩, ht⟩
  have hterm := isAbortLocal0_eq ht
  subst hterm
  simp only [BlockCursor.Inv, List.append_nil] at hinv
  exact ⟨consumed, [], ⟨rfl, rfl⟩, .panic kind curBb consumed exits ft c0 onUnwind restStmts hinv⟩

private theorem cursorConsumedNil {oracle : LoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {bb : Nat}
    {exits : PolyStructuredExits} {ft : FallthroughKind} {cur : BlockCursor}
    {c r : List PolyStatement} {stmts : List LLBCStmt}
    (hnc : match cur with | .emptyNormal => c = [] ∧ r = [] | .block _ c0 r0 => c = c0 ∧ r = r0)
    (hinit : initBlockCursor blocks kind bb exits ft = some cur)
    (hlow : LowersToStmtList oracle blocks argCount pfLocals kind bb c r exits ft stmts) :
    LowersToStmtList oracle blocks argCount pfLocals kind bb [] r exits ft stmts := by
  have hcon := initBlockCursor_consumed hinit
  cases cur with
  | emptyNormal => rcases hnc with ⟨rfl, rfl⟩; exact hlow
  | block _ _ _ =>
    simp only at hcon; subst hcon
    rcases hnc with ⟨rfl, rfl⟩; exact hlow

private theorem checkBasicSplit_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb : Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    {nextBbs : List Nat} {nPost : Nat} {restCerts : LowerCert}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts) (.cons (.basicSplit nextBbs nPost) restCerts) = true) :
    ∃ (steps : List (List PolyStatement × PolyTerminator)) (finalBb : Nat) (fblk : PolyBasicBlock),
      ∃ s0 ss, steps = s0 :: ss ∧ s0 = (rem, curTerm) ∧
      dec.stmtSplitLowersWithLocals pfLocals argCount s steps (fblk.statements.take nPost) = true ∧
      SplitChain blocks kind curBb consumed steps finalBb ∧
      BlockCursor.Inv blocks kind finalBb exits ft.afterStep
        (.block fblk.terminator (fblk.statements.take nPost) (fblk.statements.drop nPost)) ∧
      checkLowersToStmtList dec blocks argCount pfLocals kind finalBb
        (.block fblk.terminator (fblk.statements.take nPost) (fblk.statements.drop nPost))
        exits ft.afterStep restStmts restCerts = true := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases hex : extractSplitChain blocks kind curTerm rem nextBbs with
  | none => rw [hex] at h; simp at h
  | some res =>
    rcases res with ⟨steps, finalBb, fblk⟩
    rw [hex] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hsplit, hrest⟩
    obtain ⟨s0, ss, hs, hs0, hchain, hfblk, hfk⟩ := extractSplitChain_sound hinv hex
    have hinv' : BlockCursor.Inv blocks kind finalBb exits ft.afterStep
        (.block fblk.terminator (fblk.statements.take nPost) (fblk.statements.drop nPost)) := by
      rcases fblk with ⟨fss, fterm, fk⟩
      simp at hfk; subst hfk
      simpa [BlockCursor.Inv, List.take_append_drop] using hfblk
    exact ⟨steps, finalBb, fblk, s0, ss, hs, hs0, hsplit, hchain, hinv', hrest⟩

private theorem checkUnwindCursor?_sound {oracle : LoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {exits : PolyStructuredExits} {onUnwind : LLBCBlock}
    {uwOpt uwBb? : Option Nat} {uwBb : Nat} {uwCur : BlockCursor} {uwDeads : List PolyStatement}
    (h : checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? = some (uwBb, uwCur, uwDeads)) :
    initBlockCursor blocks (uwKind kind) uwBb (exits.withNormal none) .resume = some uwCur ∧
    (∀ uwRem,
      LowersToStmtList oracle blocks argCount pfLocals (uwKind kind) uwBb [] uwRem
        (exits.withNormal none) .resume onUnwind.statements →
      LowersToUnwind oracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads) := by
  unfold checkUnwindCursor? at h
  cases uwOpt with
  | none => simp at h
  | some uwTgt =>
    cases uwBb? with
    | none => simp at h
    | some uwBb' =>
      dsimp only at h
      split at h
      · rename_i hne
        simp only [Bool.not_eq_true'] at hne
        have hst : onUnwind.statements ≠ [] := by
          intro heq
          simp [heq] at hne
        rcases hw : extractWrapDeadStmts? blocks (uwKind kind) uwTgt uwBb' with _ | ds
        · rw [hw] at h; simp at h
        · rw [hw] at h
          rcases hinit : initBlockCursor blocks (uwKind kind) uwBb'
              (exits.withNormal none) .resume with _ | c
          · rw [hinit] at h; simp at h
          · rw [hinit] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hbb, hcur, hds⟩
            subst hbb hcur hds
            refine ⟨hinit, ?_⟩
            intro uwRem hbody0
            exact .some kind uwTgt _ uwRem _ exits onUnwind hst
              (extractWrapDeadStmts?_sound hw) hbody0
      · simp at h

private theorem checkCallCert_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb nextBb : Nat} {uwBb? : Option Nat}
    {uwBody restCerts : LowerCert} {splitBbs : List Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts) (.cons (.call nextBb uwBb? uwBody splitBbs) restCerts) = true) :
    ∃ (c : LLBCCall) (dest : LLBCPlace) (onUnwind : LLBCBlock),
      s = .Call c dest onUnwind ∧
      ∃ (nextCur : BlockCursor) (uwOpt : Option Nat) (uwDeads : List PolyStatement),
        initBlockCursor blocks kind nextBb exits ft.afterStep = some nextCur ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
          restStmts restCerts = true ∧
        (if uwBody.isEmpty then
           onUnwind.statements = [] ∧ uwOpt = none ∧ uwDeads = []
         else
           ∃ uwBb uwCur,
             checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? = some (uwBb, uwCur, uwDeads) ∧
             checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
               (exits.withNormal none) .resume onUnwind.statements uwBody = true) ∧
        (LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads →
          ∀ nextRem,
            LowersToStmtList dec.toOracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep
              restStmts →
            LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed rem exits ft
              (.Call c dest onUnwind :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Call c dest onUnwind =>
    dsimp only at h
    rcases hex : extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
      _ | ⟨steps, callBb, callTerm, preStmts⟩
    · rw [hex] at h; simp at h
    · rw [hex] at h; dsimp only at h
      obtain ⟨finalPrefix, hp, hcallBlk⟩ := extractPrefixSplit_sound hinv hex
      cases callTerm with
      | Call callee cc args retPlace nextOpt uwOpt =>
        cases nextOpt with
        | none => simp at h
        | some nextTgt =>
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨hcall, hnext⟩
          rcases hpost : extractCallPostStmts? blocks kind nextTgt nextBb with _ | postStmts
          · rw [hpost] at hcall; simp at hcall
          · rw [hpost] at hcall
            rcases hinit : initBlockCursor blocks kind nextBb exits ft.afterStep with _ | nextCur
            · rw [hinit] at hnext; simp at hnext
            · simp only [hinit] at hnext
              by_cases huwE : uwBody.isEmpty = true
              · simp only [huwE, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff,
                  Option.isNone_iff_eq_none] at hcall
                rcases hcall with ⟨⟨⟨hst, huwNone⟩, _⟩, hfull⟩
                refine ⟨c, dest, onUnwind, rfl, nextCur, uwOpt, [], rfl, hnext, ?_, ?_⟩
                · simp only [huwE, ↓reduceIte]
                  exact ⟨hst, huwNone, trivial⟩
                · intro huwLow nextRem hrest0
                  exact .call kind curBb callBb nextTgt nextBb uwOpt consumed rem finalPrefix
                    preStmts postStmts [] nextRem steps callee cc args retPlace exits ft c dest
                    onUnwind restStmts (toOracle_callFullLowersWithLocals.mpr hfull) hp hcallBlk (extractCallPostStmts?_sound hpost)
                    huwLow hrest0
              · simp only [huwE, Bool.false_eq_true, ↓reduceIte] at hcall
                rcases hcur : checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? with
                  _ | ⟨uwBb, uwCur, uwDeads⟩
                · rw [hcur] at hcall; simp at hcall
                · rw [hcur] at hcall
                  simp only [Bool.and_eq_true] at hcall
                  rcases hcall with ⟨hfull, hbody⟩
                  refine ⟨c, dest, onUnwind, rfl, nextCur, uwOpt, uwDeads, rfl, hnext, ?_, ?_⟩
                  · simp only [huwE, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨uwBb, uwCur, hcur, hbody⟩
                  · intro huwLow nextRem hrest0
                    exact .call kind curBb callBb nextTgt nextBb uwOpt consumed rem finalPrefix
                      preStmts postStmts uwDeads nextRem steps callee cc args retPlace exits ft c dest
                      onUnwind restStmts (toOracle_callFullLowersWithLocals.mpr hfull) hp hcallBlk (extractCallPostStmts?_sound hpost)
                      huwLow hrest0
      | CallIndirect fnVal cc args retPlace nextOpt uwOpt =>
        cases nextOpt with
        | none => simp at h
        | some nextTgt =>
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨hcall, hnext⟩
          rcases hpost : extractCallPostStmts? blocks kind nextTgt nextBb with _ | postStmts
          · rw [hpost] at hcall; simp at hcall
          · rw [hpost] at hcall
            rcases hinit : initBlockCursor blocks kind nextBb exits ft.afterStep with _ | nextCur
            · rw [hinit] at hnext; simp at hnext
            · simp only [hinit] at hnext
              by_cases huwE : uwBody.isEmpty = true
              · simp only [huwE, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff,
                  Option.isNone_iff_eq_none] at hcall
                rcases hcall with ⟨⟨⟨hst, huwNone⟩, _⟩, hfull⟩
                refine ⟨c, dest, onUnwind, rfl, nextCur, uwOpt, [], rfl, hnext, ?_, ?_⟩
                · simp only [huwE, ↓reduceIte]
                  exact ⟨hst, huwNone, trivial⟩
                · intro huwLow nextRem hrest0
                  exact .callIndirect kind curBb callBb nextTgt nextBb uwOpt consumed rem finalPrefix
                    preStmts postStmts [] nextRem steps fnVal cc args retPlace exits ft c dest
                    onUnwind restStmts (toOracle_callIndFullLowersWithLocals.mpr hfull) hp hcallBlk (extractCallPostStmts?_sound hpost)
                    huwLow hrest0
              · simp only [huwE, Bool.false_eq_true, ↓reduceIte] at hcall
                rcases hcur : checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? with
                  _ | ⟨uwBb, uwCur, uwDeads⟩
                · rw [hcur] at hcall; simp at hcall
                · rw [hcur] at hcall
                  simp only [Bool.and_eq_true] at hcall
                  rcases hcall with ⟨hfull, hbody⟩
                  refine ⟨c, dest, onUnwind, rfl, nextCur, uwOpt, uwDeads, rfl, hnext, ?_, ?_⟩
                  · simp only [huwE, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨uwBb, uwCur, hcur, hbody⟩
                  · intro huwLow nextRem hrest0
                    exact .callIndirect kind curBb callBb nextTgt nextBb uwOpt consumed rem finalPrefix
                      preStmts postStmts uwDeads nextRem steps fnVal cc args retPlace exits ft c dest
                      onUnwind restStmts (toOracle_callIndFullLowersWithLocals.mpr hfull) hp hcallBlk (extractCallPostStmts?_sound hpost)
                      huwLow hrest0
      | _ => simp at h
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkDropCond_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb nextBb : Nat} {restCerts : LowerCert}
    {curTerm : PolyTerminator} {consumed rem : List PolyStatement}
    {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts) (.cons (.dropCond nextBb) restCerts) = true) :
    rem = [] ∧
    ∃ place fnPtr onUnwind,
      s = .Drop place fnPtr .Conditional onUnwind ∧
      ∃ nextCur, initBlockCursor blocks kind nextBb exits ft.afterStep = some nextCur ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
          restStmts restCerts = true ∧
        (∀ nextRem,
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep
            restStmts →
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed [] exits ft
            (.Drop place fnPtr .Conditional onUnwind :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Drop place fnPtr dk onUnwind =>
    cases dk with
    | Precise => dsimp only at h; exact False.elim (Bool.false_ne_true h)
    | Conditional =>
      dsimp only at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rcases h with ⟨⟨rfl, hdrop⟩, ht⟩
      simp only [BlockCursor.Inv, List.append_nil] at hinv
      cases curTerm with
      | Goto tgt =>
        simp at ht
        rcases ht with ⟨rfl, hnext⟩
        rcases hinit : initBlockCursor blocks kind tgt exits ft.afterStep with _ | nextCur
        · rw [hinit] at hnext; simp at hnext
        · simp only [hinit] at hnext
          refine ⟨rfl, place, fnPtr, onUnwind, rfl, nextCur, rfl, hnext, ?_⟩
          intro nextRem hrest0
          exact .dropCond kind curBb tgt consumed nextRem exits ft place fnPtr onUnwind
            restStmts hdrop hinv hrest0
      | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkDropPrecise_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb afterBb nextBb retLoc : Nat}
    {uwBb? : Option Nat} {uwBody restCerts : LowerCert} {splitBbs : List Nat}
    {curTerm : PolyTerminator} {consumed rem : List PolyStatement}
    {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts)
      (.cons (.dropPrecise afterBb nextBb retLoc uwBb? uwBody splitBbs) restCerts) = true) :
    ∃ place fnPtr onUnwind,
      s = .Drop place fnPtr .Precise onUnwind ∧
      ∃ (nextCur : BlockCursor) (uwOpt : Option Nat) (uwDeads : List PolyStatement),
        initBlockCursor blocks kind nextBb exits ft.afterStep = some nextCur ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
          restStmts restCerts = true ∧
        (if uwBody.isEmpty then
           onUnwind.statements = [] ∧ uwOpt = none ∧ uwDeads = []
         else
           ∃ uwBb uwCur,
             checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? = some (uwBb, uwCur, uwDeads) ∧
             checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
               (exits.withNormal none) .resume onUnwind.statements uwBody = true) ∧
        (LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads →
          ∀ nextRem,
            LowersToStmtList dec.toOracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep
              restStmts →
            LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed rem exits ft
              (.Drop place fnPtr .Precise onUnwind :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Drop place fnPtr dk onUnwind =>
    cases dk with
    | Conditional => dsimp only at h; exact False.elim (Bool.false_ne_true h)
    | Precise =>
      dsimp only at h
      rcases hex : extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
        _ | ⟨steps, dropBb, dropTerm, preStmts⟩
      · rw [hex] at h; simp at h
      · rw [hex] at h; dsimp only at h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨hsl, ht⟩
        have hpre : preStmts = [.StorageLive retLoc] := isSingleStorageLive_eq hsl
        subst hpre
        obtain ⟨finalPrefix, hp, hdropBlk⟩ := extractPrefixSplit_sound hinv hex
        cases dropTerm with
        | Call callee cc args retPlace nextOpt uwOpt =>
          cases cc <;> try (simp at ht; done)
          cases args with
          | nil => simp at ht
          | cons arg argsTl =>
            cases argsTl with
            | cons => simp at ht
            | nil =>
              cases retPlace with
              | Local retLoc' =>
                cases nextOpt with
                | none => simp at ht
                | some afterBb' =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at ht
                  rcases ht with ⟨⟨⟨rfl, rfl⟩, hafter⟩, hnext⟩
                  rcases hen : enterBlockOpt blocks kind afterBb' with _ | ⟨aterm, ass⟩
                  · rw [hen] at hafter; simp at hafter
                  · simp only [hen] at hafter
                    cases aterm with
                    | Goto tgt =>
                      cases ass with
                      | nil => simp at hafter
                      | cons st hdTail =>
                        cases st with
                        | StorageDead loc =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hafter
                          rcases hafter with ⟨htgtEq, ⟨hlocEq, hdead⟩, hdrop⟩
                          subst htgtEq; subst hlocEq
                          have hafterBlk := enterBlockOpt_sound hen
                          simp only [List.nil_append] at hafterBlk
                          rcases hinit : initBlockCursor blocks kind tgt exits ft.afterStep with _ | nextCur
                          · rw [hinit] at hnext; simp at hnext
                          · rw [hinit] at hnext
                            by_cases huwE : uwBody.isEmpty = true
                            · simp only [huwE, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff,
                                Option.isNone_iff_eq_none] at hdrop
                              rcases hdrop with ⟨⟨⟨hst, huwNone⟩, _⟩, hdropW⟩
                              refine ⟨place, fnPtr, onUnwind, rfl, nextCur, uwOpt, [], rfl, hnext, ?_, ?_⟩
                              · simp only [huwE, ↓reduceIte]
                                exact ⟨hst, huwNone, trivial⟩
                              · intro huwLow nextRem hrest0
                                exact .dropPrecise kind curBb dropBb afterBb' tgt loc uwOpt
                                  consumed rem finalPrefix hdTail [] nextRem steps callee arg
                                  exits ft place fnPtr onUnwind restStmts
                                  (toOracle_dropPreciseWithStepsLowersWithLocals.mpr hdropW) hdead hp hdropBlk hafterBlk huwLow hrest0
                            · simp only [huwE, Bool.false_eq_true, ↓reduceIte] at hdrop
                              rcases hcur : checkUnwindCursor? blocks kind exits onUnwind uwOpt uwBb? with
                                _ | ⟨uwBb, uwCur, uwDeads⟩
                              · rw [hcur] at hdrop; simp at hdrop
                              · rw [hcur] at hdrop
                                simp only [Bool.and_eq_true] at hdrop
                                rcases hdrop with ⟨hdropW, hbody⟩
                                refine ⟨place, fnPtr, onUnwind, rfl, nextCur, uwOpt, uwDeads,
                                  rfl, hnext, ?_, ?_⟩
                                · simp only [huwE, Bool.false_eq_true, ↓reduceIte]
                                  exact ⟨uwBb, uwCur, hcur, hbody⟩
                                · intro huwLow nextRem hrest0
                                  exact .dropPrecise kind curBb dropBb afterBb' tgt loc uwOpt
                                    consumed rem finalPrefix hdTail uwDeads nextRem steps callee arg
                                    exits ft place fnPtr onUnwind restStmts
                                    (toOracle_dropPreciseWithStepsLowersWithLocals.mpr hdropW) hdead hp hdropBlk hafterBlk huwLow hrest0
                        | _ => simp at hafter
                    | _ => simp at hafter
              | _ => simp at ht
        | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkDropPrecisePacked_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb directBb afterDirectBb stagedBb afterStagedBb nextBb retLoc tmpLoc : Nat}
    {uwDirectBb? uwStagedBb? : Option Nat} {uwBody restCerts : LowerCert} {splitBbs : List Nat}
    {curTerm : PolyTerminator} {consumed rem : List PolyStatement}
    {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts)
      (.cons (.dropPrecisePacked directBb afterDirectBb stagedBb afterStagedBb nextBb
        retLoc tmpLoc uwDirectBb? uwStagedBb? uwBody splitBbs) restCerts) = true) :
    ∃ place fnPtr onUnwind,
      s = .Drop place fnPtr .Precise onUnwind ∧
      ∃ (nextCur : BlockCursor) (uwDirectOpt uwStagedOpt : Option Nat)
        (uwDirectDeads uwStagedDeads : List PolyStatement),
        initBlockCursor blocks kind nextBb exits ft.afterStep = some nextCur ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
          restStmts restCerts = true ∧
        (if uwBody.isEmpty then
           onUnwind.statements = [] ∧ uwDirectOpt = none ∧ uwDirectDeads = []
         else
           ∃ uwBb uwCur,
             checkUnwindCursor? blocks kind exits onUnwind uwDirectOpt uwDirectBb? =
               some (uwBb, uwCur, uwDirectDeads) ∧
             checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
               (exits.withNormal none) .resume onUnwind.statements uwBody = true) ∧
        (if uwBody.isEmpty then
           onUnwind.statements = [] ∧ uwStagedOpt = none ∧ uwStagedDeads = []
         else
           ∃ uwBb uwCur,
             checkUnwindCursor? blocks kind exits onUnwind uwStagedOpt uwStagedBb? =
               some (uwBb, uwCur, uwStagedDeads) ∧
             checkLowersToStmtList dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
               (exits.withNormal none) .resume onUnwind.statements uwBody = true) ∧
        (LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwDirectOpt uwDirectDeads →
          LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwStagedOpt uwStagedDeads →
          ∀ nextRem,
            LowersToStmtList dec.toOracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep
              restStmts →
            LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed rem exits ft
              (.Drop place fnPtr .Precise onUnwind :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Drop place fnPtr dk onUnwind =>
    cases dk with
    | Conditional => dsimp only at h; exact False.elim (Bool.false_ne_true h)
    | Precise =>
      dsimp only at h
      rcases hex : extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
        _ | ⟨steps, dropBb, dropTerm, preStmts⟩
      · rw [hex] at h; simp at h
      · rw [hex] at h; dsimp only at h
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        rcases h with ⟨rfl, ht⟩
        obtain ⟨finalPrefix, hp, hdropBlk⟩ := extractPrefixSplit_sound hinv hex
        simp only [List.append_nil] at hdropBlk
        cases dropTerm with
        | Switch needStageCond cases fb =>
          cases cases with
          | nil => simp at ht
          | cons hd tl =>
            cases tl with
            | cons => simp at ht
            | nil =>
              rcases hd with ⟨tag, stagedBb'⟩
              by_cases htag : tag = 1
              · subst htag
                simp only [Bool.and_eq_true, beq_iff_eq] at ht
                rcases ht with ⟨⟨rfl, rfl⟩, hblocks⟩
                rcases henD : enterBlockOpt blocks kind fb with _ | ⟨dTerm, dStmts⟩
                · rw [henD] at hblocks; simp at hblocks
                · rcases henAD : enterBlockOpt blocks kind afterDirectBb with _ | ⟨adTerm, adStmts⟩
                  · rw [henD, henAD] at hblocks; simp at hblocks
                  · rcases henS : enterBlockOpt blocks kind stagedBb' with _ | ⟨sTerm, sStmts⟩
                    · rw [henD, henAD, henS] at hblocks; simp at hblocks
                    · rcases henAS : enterBlockOpt blocks kind afterStagedBb with _ | ⟨asTerm, asStmts⟩
                      · rw [henD, henAD, henS, henAS] at hblocks; simp at hblocks
                      · rw [henD, henAD, henS, henAS] at hblocks
                        cases dTerm <;> try (simp at hblocks; done)
                        case Call callee ccD argsD retPlaceD nextOptD uwDirectOpt =>
                          cases ccD <;> try (simp at hblocks; done)
                          cases argsD with
                          | nil => simp at hblocks
                          | cons directArg argsDTl =>
                            cases argsDTl with
                            | cons => simp at hblocks
                            | nil =>
                              cases retPlaceD <;> try (simp at hblocks; done)
                              case Local retLocD =>
                                cases nextOptD with
                                | none => simp at hblocks
                                | some afterDirectBb' =>
                                  cases adTerm <;> try (simp at hblocks; done)
                                  case Goto tgtD =>
                                    cases sTerm <;> try (simp at hblocks; done)
                                    case Call stagedCallee ccS argsS retPlaceS nextOptS uwStagedOpt =>
                                      cases ccS <;> try (simp at hblocks; done)
                                      cases argsS with
                                      | nil => simp at hblocks
                                      | cons stagedArg argsSTl =>
                                        cases argsSTl with
                                        | cons => simp at hblocks
                                        | nil =>
                                          cases retPlaceS <;> try (simp at hblocks; done)
                                          case Local retLocS =>
                                            cases nextOptS with
                                            | none => simp at hblocks
                                            | some afterStagedBb' =>
                                              cases asTerm <;> try (simp at hblocks; done)
                                              case Goto tgtS =>
                                                dsimp only at hblocks
                                                simp only [Bool.and_eq_true, beq_iff_eq] at hblocks
                                                rcases hblocks with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcalEq, hrlD⟩, hadEq⟩, hdLive⟩, htgtD⟩, hrlS⟩, hasEq⟩, htgtS⟩, htails⟩, hnext⟩
                                                have hcalEq' := polyCalleeEqb_eq hcalEq
                                                subst hcalEq'; subst hrlD; subst hadEq; subst htgtD; subst hrlS; subst hasEq; subst htgtS
                                                have hdStmts : dStmts = [.StorageLive retLocS] := isSingleStorageLive_eq hdLive
                                                subst hdStmts
                                                cases adStmts with
                                                | nil => simp at htails
                                                | cons adHd directDeadTail =>
                                                  cases adHd with
                                                  | StorageDead rLocD =>
                                                    rcases hsplitS : splitLastStorageLive? retLocS sStmts with _ | stagedStmts
                                                    · rw [hsplitS] at htails; simp at htails
                                                    · cases asStmts with
                                                      | nil => rw [hsplitS] at htails; simp at htails
                                                      | cons asHd1 asTl1 =>
                                                        cases asHd1 with
                                                        | StorageDead tLocS =>
                                                          cases asTl1 with
                                                          | nil => rw [hsplitS] at htails; simp at htails
                                                          | cons asHd2 stagedDeadTail =>
                                                            cases asHd2 with
                                                            | StorageDead rLocS =>
                                                              rw [hsplitS] at htails
                                                              dsimp only at htails
                                                              simp only [Bool.and_eq_true, beq_iff_eq] at htails
                                                              rcases htails with ⟨⟨⟨⟨⟨hr1, ht1⟩, hr2⟩, hdeadD⟩, hdeadS⟩, hpacked⟩
                                                              have hsStmts := splitLastStorageLive?_eq hsplitS
                                                              subst hsStmts
                                                              have hdirectBlk := enterBlockOpt_sound henD
                                                              have hadBlk := enterBlockOpt_sound henAD
                                                              have hstagedBlk := enterBlockOpt_sound henS
                                                              have hasBlk := enterBlockOpt_sound henAS
                                                              simp only [List.nil_append] at hdirectBlk hadBlk hstagedBlk hasBlk
                                                              rw [hr1] at hadBlk
                                                              rw [ht1, hr2] at hasBlk
                                                              rcases hinit : initBlockCursor blocks kind tgtS exits ft.afterStep with _ | nextCur
                                                              · rw [hinit] at hnext; simp at hnext
                                                              · rw [hinit] at hnext
                                                                by_cases huwE : uwBody.isEmpty = true
                                                                · simp only [huwE, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff,
                                                                    Option.isNone_iff_eq_none] at hpacked
                                                                  rcases hpacked with ⟨⟨⟨⟨⟨hst, hdn⟩, _⟩, hsn⟩, _⟩, hpk⟩
                                                                  refine ⟨place, fnPtr, onUnwind, rfl, nextCur, uwDirectOpt, uwStagedOpt,
                                                                    [], [], rfl, hnext, ?_, ?_, ?_⟩
                                                                  · simp only [huwE, ↓reduceIte]
                                                                    exact ⟨hst, hdn, trivial⟩
                                                                  · simp only [huwE, ↓reduceIte]
                                                                    exact ⟨hst, hsn, trivial⟩
                                                                  · intro huwDLow huwSLow nextRem hrest0
                                                                    exact .dropPrecisePacked kind curBb dropBb fb afterDirectBb' stagedBb'
                                                                      afterStagedBb' tgtS retLocS tmpLoc uwDirectOpt uwStagedOpt consumed rem
                                                                      finalPrefix stagedStmts directDeadTail stagedDeadTail [] [] nextRem steps
                                                                      needStageCond callee directArg stagedArg exits ft place fnPtr
                                                                      onUnwind restStmts (toOracle_dropPackedLowersWithLocals.mpr hpk) hdeadD hdeadS hp hdropBlk hdirectBlk hadBlk
                                                                      hstagedBlk hasBlk huwDLow huwSLow hrest0
                                                                · simp only [huwE, Bool.false_eq_true, ↓reduceIte] at hpacked
                                                                  rcases hcurD : checkUnwindCursor? blocks kind exits onUnwind uwDirectOpt uwDirectBb? with
                                                                    _ | ⟨uwBbD, uwCurD, uwDeadsD⟩
                                                                  · rw [hcurD] at hpacked; simp at hpacked
                                                                  · rcases hcurS : checkUnwindCursor? blocks kind exits onUnwind uwStagedOpt uwStagedBb? with
                                                                      _ | ⟨uwBbS, uwCurS, uwDeadsS⟩
                                                                    · rw [hcurD, hcurS] at hpacked; simp at hpacked
                                                                    · rw [hcurD, hcurS] at hpacked
                                                                      simp only [Bool.and_eq_true] at hpacked
                                                                      rcases hpacked with ⟨⟨hpk, hbodyD⟩, hbodyS⟩
                                                                      refine ⟨place, fnPtr, onUnwind, rfl, nextCur, uwDirectOpt, uwStagedOpt,
                                                                        uwDeadsD, uwDeadsS, rfl, hnext, ?_, ?_, ?_⟩
                                                                      · simp only [huwE, Bool.false_eq_true, ↓reduceIte]
                                                                        exact ⟨uwBbD, uwCurD, hcurD, hbodyD⟩
                                                                      · simp only [huwE, Bool.false_eq_true, ↓reduceIte]
                                                                        exact ⟨uwBbS, uwCurS, hcurS, hbodyS⟩
                                                                      · intro huwDLow huwSLow nextRem hrest0
                                                                        exact .dropPrecisePacked kind curBb dropBb fb afterDirectBb' stagedBb'
                                                                          afterStagedBb' tgtS retLocS tmpLoc uwDirectOpt uwStagedOpt consumed rem
                                                                          finalPrefix stagedStmts directDeadTail stagedDeadTail uwDeadsD uwDeadsS nextRem steps
                                                                          needStageCond callee directArg stagedArg exits ft place fnPtr
                                                                          onUnwind restStmts (toOracle_dropPackedLowersWithLocals.mpr hpk) hdeadD hdeadS hp hdropBlk hdirectBlk hadBlk
                                                                          hstagedBlk hasBlk huwDLow huwSLow hrest0
                                                            | _ => rw [hsplitS] at htails; simp at htails
                                                        | _ => rw [hsplitS] at htails; simp at htails
                                                  | _ => simp at htails
              · simp [htag] at ht
        | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkAssertCert_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb nextBb failBb : Nat}
    {restCerts : LowerCert} {splitBbs : List Nat} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts) (.cons (.assert nextBb failBb splitBbs) restCerts) = true) :
    ∃ data onUnwind,
      s = .Assert data onUnwind ∧
      ∃ nextCur, initBlockCursor blocks kind nextBb exits ft.afterStep = some nextCur ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind nextBb nextCur exits ft.afterStep
          restStmts restCerts = true ∧
        (∀ nextRem,
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind nextBb [] nextRem exits ft.afterStep
            restStmts →
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed rem exits ft
            (.Assert data onUnwind :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Assert data onUnwind =>
    dsimp only at h
    rcases hex : extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
      _ | ⟨steps, assertBb, assertTerm, preStmts⟩
    · rw [hex] at h; simp at h
    · rw [hex] at h; dsimp only at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rcases h with ⟨rfl, ht⟩
      obtain ⟨finalPrefix, hp, hassertBlk⟩ := extractPrefixSplit_sound hinv hex
      simp only [List.append_nil] at hassertBlk
      cases assertTerm with
      | Switch cond cases fb' =>
        cases cases with
        | nil => simp at ht
        | cons hd tl =>
          cases tl with
          | cons => simp at ht
          | nil =>
            rcases hd with ⟨okTag, okTgt⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at ht
            rcases ht with ⟨⟨⟨rfl, htag⟩, hchk⟩, hnext⟩
            rcases hen : enterBlockOpt blocks kind fb' with _ | ⟨fterm, failStmts⟩
            · rw [hen] at hchk; simp at hchk
            · rcases hok : extractWrapDeadStmts? blocks kind okTgt nextBb with _ | okDeads
              · rw [hen, hok] at hchk; simp at hchk
              · rw [hen, hok] at hchk
                simp only [Bool.and_eq_true] at hchk
                rcases hchk with ⟨⟨hfab, hdead⟩, hass⟩
                have hfterm := isAbortLocal0_eq hfab
                subst hfterm
                have hfailBlk := enterBlockOpt_sound hen
                simp only [List.nil_append] at hfailBlk
                rcases hinit : initBlockCursor blocks kind nextBb exits ft.afterStep with _ | nextCur
                · rw [hinit] at hnext; simp at hnext
                · simp only [hinit] at hnext
                  refine ⟨data, onUnwind, rfl, nextCur, rfl, hnext, ?_⟩
                  intro nextRem hrest0
                  subst htag
                  exact .assert kind curBb assertBb okTgt nextBb fb' consumed rem finalPrefix
                    okDeads failStmts nextRem steps cond exits ft data onUnwind restStmts (toOracle_assertWithStepsLowersWithLocals.mpr hass) hp
                    hassertBlk hfailBlk hdead (extractWrapDeadStmts?_sound hok) hrest0
      | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkLoopSome_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb headBb afterBb : Nat}
    {bodyCerts restCerts : LowerCert} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts) (.cons (.loop headBb (some afterBb) bodyCerts) restCerts) = true) :
    rem = [] ∧
    ∃ body,
      s = .Loop body ∧
      ∃ headCur afterCur,
        initBlockCursor blocks kind headBb (exits.enterLoop afterBb headBb) .loopEntry = some headCur ∧
        initBlockCursor blocks kind afterBb exits ft.afterStep = some afterCur ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind headBb headCur
          (exits.enterLoop afterBb headBb) .loopEntry body.statements bodyCerts = true ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind afterBb afterCur
          exits ft.afterStep restStmts restCerts = true ∧
        (∀ headRem afterRem,
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind headBb [] headRem
            (exits.enterLoop afterBb headBb) .loopEntry body.statements →
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind afterBb [] afterRem
            exits ft.afterStep restStmts →
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed [] exits ft
            (.Loop body :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Loop body =>
    dsimp only at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨rfl, ht⟩
    simp only [BlockCursor.Inv, List.append_nil] at hinv
    cases curTerm with
    | Goto tgt =>
      simp at ht
      rcases ht with ⟨⟨rfl, hbody⟩, hrest⟩
      rcases hinitB : initBlockCursor blocks kind tgt
          (exits.enterLoop afterBb tgt) .loopEntry with _ | headCur
      · rw [hinitB] at hbody; simp at hbody
      · simp only [hinitB] at hbody
        rcases hinitR : initBlockCursor blocks kind afterBb exits ft.afterStep with _ | afterCur
        · rw [hinitR] at hrest; simp at hrest
        · simp only [hinitR] at hrest
          refine ⟨rfl, body, rfl, headCur, afterCur, rfl, rfl, hbody, hrest, ?_⟩
          intro headRem afterRem hbody0 hrest0
          exact .loop kind curBb tgt afterBb consumed headRem afterRem exits ft body restStmts
            hinv hbody0 hrest0
    | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkLoopDiv_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind}
    {curBb headBb brkBb : Nat}
    {bodyCerts restCerts : LowerCert} {curTerm : PolyTerminator}
    {consumed rem : List PolyStatement} {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts) (.cons (.loopDiverge headBb brkBb bodyCerts) restCerts) = true) :
    rem = [] ∧
    ∃ body,
      s = .Loop body ∧
      ∃ headCur,
        initBlockCursor blocks kind headBb (exits.enterLoop brkBb headBb) .loopEntry = some headCur ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind headBb headCur
          (exits.enterLoop brkBb headBb) .loopEntry body.statements bodyCerts = true ∧
        (∀ headRem,
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind headBb [] headRem
            (exits.enterLoop brkBb headBb) .loopEntry body.statements →
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed [] exits ft
            (.Loop body :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Loop body =>
    dsimp only at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨⟨⟨⟨_, rfl⟩, hno⟩, hnorm⟩, ht⟩
    simp only [BlockCursor.Inv, List.append_nil] at hinv
    cases curTerm with
    | Goto tgt =>
      simp at ht
      rcases ht with ⟨rfl, hbody⟩
      rcases hinitB : initBlockCursor blocks kind tgt
          (exits.enterLoop brkBb tgt) .loopEntry with _ | headCur
      · rw [hinitB] at hbody; simp at hbody
      · simp only [hinitB] at hbody
        refine ⟨rfl, body, rfl, headCur, rfl, hbody, ?_⟩
        intro headRem hbody0
        refine .loopDiverge kind curBb tgt brkBb consumed headRem exits ft body restStmts
          hinv ?_ hno hbody0
        intro n hn
        rw [hn] at hnorm
        exact beq_iff_eq.mp hnorm
    | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkSwitchSome_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {curBb joinBb : Nat}
    {casePairs : List (Int × Nat)} {branchBbs : List Nat}
    {branchCerts : LowerBranchCerts} {restCerts : LowerCert} {splitBbs : List Nat}
    {curTerm : PolyTerminator} {consumed rem : List PolyStatement}
    {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts)
      (.cons (.switch casePairs branchBbs (some joinBb) branchCerts splitBbs) restCerts) = true) :
    ∃ data branches,
      s = .Switch data branches ∧
      ∃ joinCur,
        initBlockCursor blocks kind joinBb exits ft.afterStep = some joinCur ∧
        checkLowersToBranches dec blocks argCount pfLocals kind branchBbs
          (exits.withNormal (some joinBb)) .normal branches branchCerts = true ∧
        checkLowersToStmtList dec blocks argCount pfLocals kind joinBb joinCur
          exits ft.afterStep restStmts restCerts = true ∧
        (∀ joinRem,
          LowersToBranches dec.toOracle blocks argCount pfLocals kind branchBbs
            (exits.withNormal (some joinBb)) .normal branches →
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind joinBb [] joinRem
            exits ft.afterStep restStmts →
          LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed rem exits ft
            (.Switch data branches :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Switch data branches =>
    dsimp only at h
    rcases hex : extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
      _ | ⟨steps, swBb, swTerm, preStmts⟩
    · rw [hex] at h; simp at h
    · rw [hex] at h; dsimp only at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rcases h with ⟨rfl, ht⟩
      obtain ⟨finalPrefix, hp, hswBlk⟩ := extractPrefixSplit_sound hinv hex
      simp only [List.append_nil] at hswBlk
      cases swTerm with
      | Switch scrut cases fbTgt =>
        simp at ht
        rcases ht with ⟨⟨hsw, hbrs⟩, hrest⟩
        rcases hcs : extractSwitchCasesDead? blocks kind branchBbs casePairs cases with _ | caseDeads
        · rw [hcs] at hsw; simp at hsw
        · rcases hfbGet : branchBbs[data.fallback]? with _ | fbBb
          · simp only [hcs, hfbGet] at hsw; simp at hsw
          · simp only [hcs, hfbGet, Option.bind_some] at hsw
            rcases hfb : extractWrapDeadStmts? blocks kind fbTgt fbBb with _ | fbDeads
            · rw [hfb] at hsw; simp at hsw
            · rw [hfb] at hsw
              rcases hinitJ : initBlockCursor blocks kind joinBb exits ft.afterStep with _ | joinCur
              · rw [hinitJ] at hrest; simp at hrest
              · simp only [hinitJ] at hrest
                refine ⟨data, branches, rfl, joinCur, rfl, hbrs, hrest, ?_⟩
                intro joinRem hbrsLow hrest0
                exact .switch kind curBb swBb fbTgt joinBb consumed rem finalPrefix fbDeads joinRem
                  caseDeads steps scrut cases casePairs branchBbs exits ft data branches restStmts
                  (toOracle_switchWithStepsLowersWithLocals.mpr hsw) hp hswBlk (extractSwitchCasesDead?_sound hcs)
                  ⟨fbBb, hfbGet, extractWrapDeadStmts?_sound hfb⟩ hbrsLow hrest0
      | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

private theorem checkSwitchNone_unpack {dec : DecLoweringOracle} {blocks : PolyBlockMap}
    {argCount : Nat} {pfLocals : List (Nat × PolyTyId)} {kind : BbKind} {curBb : Nat}
    {casePairs : List (Int × Nat)} {branchBbs : List Nat}
    {branchCerts : LowerBranchCerts} {restCerts : LowerCert} {splitBbs : List Nat}
    {curTerm : PolyTerminator} {consumed rem : List PolyStatement}
    {exits : PolyStructuredExits} {ft : FallthroughKind}
    {s : LLBCStmt} {restStmts : List LLBCStmt}
    (hinv : BlockCursor.Inv blocks kind curBb exits ft (.block curTerm consumed rem))
    (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb (.block curTerm consumed rem)
      exits ft (s :: restStmts)
      (.cons (.switch casePairs branchBbs none branchCerts splitBbs) restCerts) = true) :
    ∃ data branches,
      s = .Switch data branches ∧
      checkLowersToBranches dec blocks argCount pfLocals kind branchBbs
        (if restStmts.isEmpty then exits else exits.withNormal none)
        (if restStmts.isEmpty then ft.afterStep else .diverge)
        branches branchCerts = true ∧
      (LowersToBranches dec.toOracle blocks argCount pfLocals kind branchBbs
        (if restStmts.isEmpty then exits else exits.withNormal none)
        (if restStmts.isEmpty then ft.afterStep else .diverge)
        branches →
        LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed rem exits ft
          (.Switch data branches :: restStmts)) := by
  unfold checkLowersToStmtList at h; dsimp only at h
  cases s with
  | Switch data branches =>
    dsimp only at h
    rcases hex : extractPrefixSplit blocks kind curBb curTerm rem splitBbs with
      _ | ⟨steps, swBb, swTerm, preStmts⟩
    · rw [hex] at h; simp at h
    · rw [hex] at h; dsimp only at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨_, hpreE, ht⟩
      have hpreNil : preStmts = [] := List.isEmpty_iff.mp hpreE
      subst hpreNil
      obtain ⟨finalPrefix, hp, hswBlk⟩ := extractPrefixSplit_sound hinv hex
      simp only [List.append_nil] at hswBlk
      cases swTerm with
      | Switch scrut cases fbTgt =>
        dsimp only at ht
        simp only [Bool.and_eq_true] at ht
        rcases ht with ⟨hsw, hbrs⟩
        rcases hcs : extractSwitchCasesDead? blocks kind branchBbs casePairs cases with _ | caseDeads
        · rw [hcs] at hsw; simp at hsw
        · rcases hfbGet : branchBbs[data.fallback]? with _ | fbBb
          · simp only [hcs, hfbGet] at hsw; simp at hsw
          · simp only [hcs, hfbGet, Option.bind_some] at hsw
            rcases hfb : extractWrapDeadStmts? blocks kind fbTgt fbBb with _ | fbDeads
            · rw [hfb] at hsw; simp at hsw
            · rw [hfb] at hsw
              refine ⟨data, branches, rfl, hbrs, ?_⟩
              intro hbrsLow
              exact .switchDiverge kind curBb swBb fbTgt consumed rem finalPrefix fbDeads
                caseDeads steps scrut cases casePairs branchBbs exits ft data branches restStmts
                (toOracle_switchWithStepsLowersWithLocals.mpr hsw) hp hswBlk (extractSwitchCasesDead?_sound hcs)
                ⟨fbBb, hfbGet, extractWrapDeadStmts?_sound hfb⟩ hbrsLow
      | _ => simp at ht
  | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)

mutual
  theorem checkLowersToStmtList_sound (dec : DecLoweringOracle) (blocks : PolyBlockMap)
      (argCount : Nat) (pfLocals : List (Nat × PolyTyId))
      (kind : BbKind) (curBb : Nat) (cur : BlockCursor)
      (exits : PolyStructuredExits) (ft : FallthroughKind)
      (stmts : List LLBCStmt) (certs : LowerCert)
      (hinv : cur.Inv blocks kind curBb exits ft)
      (h : checkLowersToStmtList dec blocks argCount pfLocals kind curBb cur exits ft stmts certs = true) :
      ∃ consumed rem,
        (match cur with | .emptyNormal => consumed = [] ∧ rem = [] | .block _ c r => consumed = c ∧ rem = r) ∧
        LowersToStmtList dec.toOracle blocks argCount pfLocals kind curBb consumed rem exits ft stmts := by
    cases certs with
    | nil =>
      cases stmts with
      | cons => simp [checkLowersToStmtList] at h
      | nil =>
        cases cur with
        | emptyNormal =>
          rcases hinv with ⟨rfl, n, hn, rfl⟩
          exact ⟨[], [], ⟨rfl, rfl⟩,
            .fallthroughNormal kind curBb curBb [] exits hn (Or.inl ⟨rfl, rfl⟩)⟩
        | block curTerm consumed rem =>
          simp only [checkLowersToStmtList, Bool.and_eq_true, List.isEmpty_iff] at h
          rcases h with ⟨rfl, hft⟩
          exact ⟨consumed, [], ⟨rfl, rfl⟩, checkFallthroughTerm_sound hinv hft⟩
    | cons cert restCerts =>
      cases stmts with
      | nil => simp [checkLowersToStmtList] at h
      | cons s restStmts =>
        cases cur with
        | emptyNormal => simp [checkLowersToStmtList] at h
        | block curTerm consumed rem =>
          cases cert with
          | basic nStmts =>
            unfold checkLowersToStmtList at h; dsimp only at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨hstmt, hrest⟩
            have hinv' : BlockCursor.Inv blocks kind curBb exits ft
                (.block curTerm (consumed ++ rem.take nStmts) (rem.drop nStmts)) := by
              simpa [BlockCursor.Inv, List.append_assoc, List.take_append_drop] using hinv
            obtain ⟨_, _, hbc, hlow⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind curBb
                (.block curTerm (consumed ++ rem.take nStmts) (rem.drop nStmts))
                exits ft restStmts restCerts hinv' hrest
            rcases hbc with ⟨rfl, rfl⟩
            exact ⟨consumed, rem, ⟨rfl, rfl⟩,
              .basic kind curBb consumed rem (rem.take nStmts) (rem.drop nStmts)
                exits ft s restStmts (List.take_append_drop nStmts rem).symm
                (toOracle_stmtLowersWithLocals.mpr hstmt) hlow⟩
          | basicSplit nextBbs nPost =>
            obtain ⟨steps, finalBb, fblk, s0, ss, rfl, rfl, hsplit, hchain, hinv', hrest⟩ :=
              checkBasicSplit_unpack hinv h
            obtain ⟨_, _, hbc, hlow⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind finalBb
                (.block fblk.terminator (fblk.statements.take nPost) (fblk.statements.drop nPost))
                exits ft.afterStep restStmts restCerts hinv' hrest
            rcases hbc with ⟨rfl, rfl⟩
            exact ⟨consumed, rem, ⟨rfl, rfl⟩,
              .basicSplit kind curBb finalBb consumed rem (fblk.statements.take nPost)
                (fblk.statements.drop nPost) (rem, curTerm) ss exits ft s restStmts
                rfl (toOracle_stmtSplitLowersWithLocals.mpr hsplit) hchain hlow⟩
          | ret =>
            unfold checkLowersToStmtList at h; dsimp only at h
            cases s with
            | Return => dsimp only at h; exact checkRetStep_sound hinv h
            | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)
          | ub =>
            unfold checkLowersToStmtList at h; dsimp only at h
            cases s with
            | UndefinedBehavior => dsimp only at h; exact checkUbStep_sound h hinv
            | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)
          | uwResume =>
            unfold checkLowersToStmtList at h; dsimp only at h
            cases s with
            | UnwindResume => dsimp only at h; exact checkUwResumeStep_sound hinv h
            | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)
          | uwTerm =>
            unfold checkLowersToStmtList at h; dsimp only at h
            cases s with
            | UnwindTerminate _ => dsimp only at h; exact checkUwTermStep_sound hinv h
            | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)
          | brk target =>
            unfold checkLowersToStmtList at h; dsimp only at h
            cases s with
            | Break _ => dsimp only at h; exact checkBrkStep_sound h hinv
            | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)
          | cont target =>
            unfold checkLowersToStmtList at h; dsimp only at h
            cases s with
            | Continue _ => dsimp only at h; exact checkContStep_sound h hinv
            | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)
          | panic =>
            unfold checkLowersToStmtList at h; dsimp only at h
            cases s with
            | Panic _ _ => dsimp only at h; exact checkPanicStep_sound hinv h
            | _ => dsimp only at h; exact False.elim (Bool.false_ne_true h)
          | call nextBb uwBb? uwBody splitBbs =>
            obtain ⟨c, dest, onUnwind, rfl, nextCur, uwOpt, uwDeads, hinit, hnext, huw, hbuild⟩ :=
              checkCallCert_unpack hinv h
            obtain ⟨_, nextRem, hnc, hrest⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind nextBb nextCur
                exits ft.afterStep restStmts restCerts (initBlockCursor_inv hinit) hnext
            have huwLow : LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads := by
              by_cases huwE : uwBody.isEmpty = true
              · simp only [huwE, ↓reduceIte] at huw
                rcases huw with ⟨hst, rfl, rfl⟩
                exact .empty kind exits onUnwind hst
              · simp only [huwE] at huw
                rcases huw with ⟨uwBb, uwCur, hcur, hbody⟩
                obtain ⟨hinitUw, hmkUw⟩ := checkUnwindCursor?_sound hcur
                obtain ⟨_, uwRem, huc, hbodyLow⟩ :=
                  checkLowersToStmtList_sound dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
                    (exits.withNormal none) .resume onUnwind.statements uwBody
                    (initBlockCursor_inv hinitUw) hbody
                exact hmkUw uwRem (cursorConsumedNil huc hinitUw hbodyLow)
            exact ⟨consumed, rem, ⟨rfl, rfl⟩,
              hbuild huwLow nextRem (cursorConsumedNil hnc hinit hrest)⟩
          | dropCond nextBb =>
            obtain ⟨rfl, place, fnPtr, onUnwind, rfl, nextCur, hinit, hnext, hbuild⟩ :=
              checkDropCond_unpack hinv h
            obtain ⟨_, nextRem, hnc, hrest⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind nextBb nextCur
                exits ft.afterStep restStmts restCerts (initBlockCursor_inv hinit) hnext
            exact ⟨consumed, [], ⟨rfl, rfl⟩,
              hbuild nextRem (cursorConsumedNil hnc hinit hrest)⟩
          | dropPrecise afterBb nextBb retLoc uwBb? uwBody splitBbs =>
            obtain ⟨place, fnPtr, onUnwind, rfl, nextCur, uwOpt, uwDeads, hinit, hnext, huw, hbuild⟩ :=
              checkDropPrecise_unpack hinv h
            obtain ⟨_, nextRem, hnc, hrest⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind nextBb nextCur
                exits ft.afterStep restStmts restCerts (initBlockCursor_inv hinit) hnext
            have huwLow : LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwOpt uwDeads := by
              by_cases huwE : uwBody.isEmpty = true
              · simp only [huwE, ↓reduceIte] at huw
                rcases huw with ⟨hst, rfl, rfl⟩
                exact .empty kind exits onUnwind hst
              · simp only [huwE] at huw
                rcases huw with ⟨uwBb, uwCur, hcur, hbody⟩
                obtain ⟨hinitUw, hmkUw⟩ := checkUnwindCursor?_sound hcur
                obtain ⟨_, uwRem, huc, hbodyLow⟩ :=
                  checkLowersToStmtList_sound dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
                    (exits.withNormal none) .resume onUnwind.statements uwBody
                    (initBlockCursor_inv hinitUw) hbody
                exact hmkUw uwRem (cursorConsumedNil huc hinitUw hbodyLow)
            exact ⟨consumed, rem, ⟨rfl, rfl⟩,
              hbuild huwLow nextRem (cursorConsumedNil hnc hinit hrest)⟩
          | dropPrecisePacked directBb afterDirectBb stagedBb afterStagedBb nextBb
              retLoc tmpLoc uwDirectBb? uwStagedBb? uwBody splitBbs =>
            obtain ⟨place, fnPtr, onUnwind, rfl, nextCur, uwDirectOpt, uwStagedOpt,
                uwDirectDeads, uwStagedDeads, hinit, hnext, huwD, huwS, hbuild⟩ :=
              checkDropPrecisePacked_unpack hinv h
            obtain ⟨_, nextRem, hnc, hrest⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind nextBb nextCur
                exits ft.afterStep restStmts restCerts (initBlockCursor_inv hinit) hnext
            have huwDLow : LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwDirectOpt uwDirectDeads := by
              by_cases huwE : uwBody.isEmpty = true
              · simp only [huwE, ↓reduceIte] at huwD
                rcases huwD with ⟨hst, rfl, rfl⟩
                exact .empty kind exits onUnwind hst
              · simp only [huwE] at huwD
                rcases huwD with ⟨uwBb, uwCur, hcur, hbody⟩
                obtain ⟨hinitUw, hmkUw⟩ := checkUnwindCursor?_sound hcur
                obtain ⟨_, uwRem, huc, hbodyLow⟩ :=
                  checkLowersToStmtList_sound dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
                    (exits.withNormal none) .resume onUnwind.statements uwBody
                    (initBlockCursor_inv hinitUw) hbody
                exact hmkUw uwRem (cursorConsumedNil huc hinitUw hbodyLow)
            have huwSLow : LowersToUnwind dec.toOracle blocks argCount pfLocals kind exits onUnwind uwStagedOpt uwStagedDeads := by
              by_cases huwE : uwBody.isEmpty = true
              · simp only [huwE, ↓reduceIte] at huwS
                rcases huwS with ⟨hst, rfl, rfl⟩
                exact .empty kind exits onUnwind hst
              · simp only [huwE] at huwS
                rcases huwS with ⟨uwBb, uwCur, hcur, hbody⟩
                obtain ⟨hinitUw, hmkUw⟩ := checkUnwindCursor?_sound hcur
                obtain ⟨_, uwRem, huc, hbodyLow⟩ :=
                  checkLowersToStmtList_sound dec blocks argCount pfLocals (uwKind kind) uwBb uwCur
                    (exits.withNormal none) .resume onUnwind.statements uwBody
                    (initBlockCursor_inv hinitUw) hbody
                exact hmkUw uwRem (cursorConsumedNil huc hinitUw hbodyLow)
            exact ⟨consumed, rem, ⟨rfl, rfl⟩,
              hbuild huwDLow huwSLow nextRem (cursorConsumedNil hnc hinit hrest)⟩
          | assert nextBb failBb splitBbs =>
            obtain ⟨data, onUnwind, rfl, nextCur, hinit, hnext, hbuild⟩ :=
              checkAssertCert_unpack hinv h
            obtain ⟨_, nextRem, hnc, hrest⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind nextBb nextCur
                exits ft.afterStep restStmts restCerts (initBlockCursor_inv hinit) hnext
            exact ⟨consumed, rem, ⟨rfl, rfl⟩,
              hbuild nextRem (cursorConsumedNil hnc hinit hrest)⟩
          | loop headBb afterBb? bodyCerts =>
            cases afterBb? with
            | none =>
              unfold checkLowersToStmtList at h; dsimp only at h
              exact False.elim (Bool.false_ne_true h)
            | some afterBb =>
              obtain ⟨rfl, body, rfl, headCur, afterCur, hinitB, hinitR, hbody, hrest, hbuild⟩ :=
                checkLoopSome_unpack hinv h
              obtain ⟨_, headRem, hhc, hbodyLow⟩ :=
                checkLowersToStmtList_sound dec blocks argCount pfLocals kind headBb headCur
                  (exits.enterLoop afterBb headBb) .loopEntry body.statements bodyCerts
                  (initBlockCursor_inv hinitB) hbody
              obtain ⟨_, afterRem, hac, hrestLow⟩ :=
                checkLowersToStmtList_sound dec blocks argCount pfLocals kind afterBb afterCur
                  exits ft.afterStep restStmts restCerts (initBlockCursor_inv hinitR) hrest
              exact ⟨consumed, [], ⟨rfl, rfl⟩,
                hbuild headRem afterRem
                  (cursorConsumedNil hhc hinitB hbodyLow)
                  (cursorConsumedNil hac hinitR hrestLow)⟩
          | loopDiverge headBb brkBb bodyCerts =>
            obtain ⟨rfl, body, rfl, headCur, hinitB, hbody, hbuild⟩ :=
              checkLoopDiv_unpack hinv h
            obtain ⟨_, headRem, hhc, hbodyLow⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind headBb headCur
                (exits.enterLoop brkBb headBb) .loopEntry body.statements bodyCerts
                (initBlockCursor_inv hinitB) hbody
            exact ⟨consumed, [], ⟨rfl, rfl⟩,
              hbuild headRem (cursorConsumedNil hhc hinitB hbodyLow)⟩
          | switch casePairs branchBbs joinBb? branchCerts splitBbs =>
            cases joinBb? with
            | some joinBb =>
              obtain ⟨data, branches, rfl, joinCur, hinitJ, hbrs, hrest, hbuild⟩ :=
                checkSwitchSome_unpack hinv h
              have hbrsLow := checkLowersToBranches_sound dec blocks argCount pfLocals kind branchBbs
                (exits.withNormal (some joinBb)) .normal branches branchCerts hbrs
              obtain ⟨_, joinRem, hjc, hrestLow⟩ :=
                checkLowersToStmtList_sound dec blocks argCount pfLocals kind joinBb joinCur
                  exits ft.afterStep restStmts restCerts (initBlockCursor_inv hinitJ) hrest
              exact ⟨consumed, rem, ⟨rfl, rfl⟩,
                hbuild joinRem hbrsLow (cursorConsumedNil hjc hinitJ hrestLow)⟩
            | none =>
              obtain ⟨data, branches, rfl, hbrs, hbuild⟩ :=
                checkSwitchNone_unpack hinv h
              have hbrsLow := checkLowersToBranches_sound dec blocks argCount pfLocals kind branchBbs
                (if restStmts.isEmpty then exits else exits.withNormal none)
                (if restStmts.isEmpty then ft.afterStep else .diverge)
                branches branchCerts hbrs
              exact ⟨consumed, rem, ⟨rfl, rfl⟩, hbuild hbrsLow⟩

  theorem checkLowersToBranches_sound (dec : DecLoweringOracle) (blocks : PolyBlockMap)
      (argCount : Nat) (pfLocals : List (Nat × PolyTyId))
      (kind : BbKind) (branchBbs : List Nat)
      (exits : PolyStructuredExits) (ft : FallthroughKind)
      (branches : List LLBCBlock) (branchCerts : LowerBranchCerts)
      (h : checkLowersToBranches dec blocks argCount pfLocals kind branchBbs exits ft
        branches branchCerts = true) :
      LowersToBranches dec.toOracle blocks argCount pfLocals kind branchBbs exits ft branches := by
    cases branchCerts with
    | nil =>
      cases branchBbs with
      | nil =>
        cases branches with
        | nil => exact .nil kind exits ft
        | cons => simp [checkLowersToBranches] at h
      | cons => simp [checkLowersToBranches] at h
    | cons bCert restCerts =>
      cases branchBbs with
      | nil => simp [checkLowersToBranches] at h
      | cons brBb restBbs =>
        cases branches with
        | nil => simp [checkLowersToBranches] at h
        | cons br restBrs =>
          simp only [checkLowersToBranches, Bool.and_eq_true] at h
          rcases h with ⟨hhead, htail⟩
          rcases hinit : initBlockCursor blocks kind brBb exits ft with _ | brCur
          · rw [hinit] at hhead; simp at hhead
          · rw [hinit] at hhead
            obtain ⟨_, brRem, hbc, hheadLow⟩ :=
              checkLowersToStmtList_sound dec blocks argCount pfLocals kind brBb brCur
                exits ft br.statements bCert (initBlockCursor_inv hinit) hhead
            have hcon := initBlockCursor_consumed hinit
            have hhead0 : LowersToStmtList dec.toOracle blocks argCount pfLocals kind brBb [] brRem
                exits ft br.statements := by
              cases brCur with
              | emptyNormal => rcases hbc with ⟨rfl, rfl⟩; exact hheadLow
              | block _ _ _ =>
                simp only at hcon; subst hcon
                rcases hbc with ⟨rfl, rfl⟩; exact hheadLow
            exact .cons kind brBb restBbs brRem exits ft br restBrs hhead0
              (checkLowersToBranches_sound dec blocks argCount pfLocals kind restBbs exits ft
                restBrs restCerts htail)
end

/-- Decidable validator for `LowersToBlock`. -/
def checkLowersToBlock (dec : DecLoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
    (kind : BbKind) (entryBb : Nat) (exits : PolyStructuredExits) (ft : FallthroughKind)
    (blk : LLBCBlock) (cert : LowerCert)
    (pfLocals : List (Nat × PolyTyId) := []) : Bool :=
  match initBlockCursor blocks kind entryBb exits ft with
  | some cur => checkLowersToStmtList dec blocks argCount pfLocals kind entryBb cur exits ft blk.statements cert
  | none => false

theorem checkLowersToBlock_sound (dec : DecLoweringOracle) (blocks : PolyBlockMap) (argCount : Nat)
    (kind : BbKind) (entryBb : Nat) (exits : PolyStructuredExits) (ft : FallthroughKind)
    (blk : LLBCBlock) (cert : LowerCert) {pfLocals : List (Nat × PolyTyId)}
    (h : checkLowersToBlock dec blocks argCount kind entryBb exits ft blk cert pfLocals = true) :
    LowersToBlock dec.toOracle blocks argCount kind entryBb exits ft blk pfLocals := by
  simp only [checkLowersToBlock] at h
  rcases hinit : initBlockCursor blocks kind entryBb exits ft with _ | cur
  · rw [hinit] at h; simp at h
  · rw [hinit] at h
    obtain ⟨_, rem, hc, hlow⟩ :=
      checkLowersToStmtList_sound dec blocks argCount pfLocals kind entryBb cur exits ft blk.statements cert
        (initBlockCursor_inv hinit) h
    have hcon := initBlockCursor_consumed hinit
    cases cur with
    | emptyNormal => rcases hc with ⟨rfl, rfl⟩; exact ⟨[], hlow⟩
    | block _ _ _ =>
      simp only at hcon; subst hcon
      rcases hc with ⟨rfl, rfl⟩; exact ⟨rem, hlow⟩

/-- Decidable validator for `LowersToFun`. -/
def checkLowersToFun (dec : DecLoweringOracle) (fd : LLBCFunDecl) (pf : PolyFunction)
    (cert : LowerCert) : Bool :=
  match fd.body with
  | none => false
  | some sb =>
    (pf.id == fd.id) &&
    (pf.name == fd.itemMeta.name) &&
    (pf.safety == (if fd.signature.isUnsafe then .Unsafe else .Safe)) &&
    (pf.numTypeVars == fd.generics.numTypes) &&
    (pf.numConstVars == fd.generics.numConsts) &&
    (pf.numTraitClauses == fd.generics.numTraitClauses) &&
    (pf.args == (List.range sb.argCount).map (· + 1)) &&
    (pf.ret == 0) &&
    (pf.start == 0) &&
    abiMatchesCc fd.signature.abi pf.callingConvention &&
    pf.specialOp?.isNone &&
    (pf.implicitWrites == !fd.itemMeta.noWritable) &&
    dec.localsLowers sb.locals pf.locals &&
    (pf.constInitKind == .None) &&
    pf.promotedLocals.isEmpty &&
    blockIdsValid pf.blocks &&
    localIdsValid pf.locals pf.blocks &&
    Nat.ble (sb.argCount + 1) UInt32.size &&
    dec.blocksHygiene sb.argCount sb.locals pf.locals pf.blocks &&
    match enterBlockOpt pf.blocks .Regular pf.start with
    | none => false
    | some (term0, stmts0) =>
      match stripEntryValidates ((List.range sb.argCount).map (· + 1)) stmts0 with
      | none => false
      | some rem0 =>
        checkLowersToStmtList dec pf.blocks sb.argCount pf.locals .Regular pf.start
          (.block term0 (entryValidateStmts sb.argCount) rem0)
          PolyStructuredExits.empty .ret sb.body.statements cert

private theorem safetyKind_beq_eq {a b : SafetyKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem constInitKind_beq_eq {a b : ConstInitKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem checkLowersToFun_sound (dec : DecLoweringOracle) (fd : LLBCFunDecl) (pf : PolyFunction)
    (cert : LowerCert)
    (h : checkLowersToFun dec fd pf cert = true) :
    LowersToFun dec.toOracle fd pf := by
  simp only [checkLowersToFun] at h
  rcases hbody : fd.body with _ | sb
  · rw [hbody] at h; simp at h
  · rw [hbody] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hid, hname⟩, hsaf⟩, htv⟩, hcv⟩, htc⟩, hargs⟩, hret⟩, hstart⟩, habi⟩, hsop⟩, hiw⟩, hloc⟩, hcik⟩, hprom⟩, hbids⟩, hlids⟩, hargb⟩, hhyg⟩, hrest⟩
    rcases hen : enterBlockOpt pf.blocks .Regular pf.start with _ | ⟨term0, stmts0⟩
    · rw [hen] at hrest; simp at hrest
    · simp only [hen] at hrest
      cases hstrip : stripEntryValidates ((List.range sb.argCount).map (· + 1)) stmts0 with
      | none => simp only [hstrip] at hrest; simp at hrest
      | some rem0 =>
        simp only [hstrip] at hrest
        have hblk0 := enterBlockOpt_sound hen
        have hstmts0 := stripEntryValidates_argCount sb.argCount stmts0 rem0 hstrip
        rw [hstmts0] at hblk0
        have hinv0 : BlockCursor.Inv pf.blocks .Regular pf.start PolyStructuredExits.empty .ret
            (.block term0 (entryValidateStmts sb.argCount) rem0) := by
          simpa [BlockCursor.Inv] using hblk0
        obtain ⟨c0, r0, h0, hlow⟩ :=
          checkLowersToStmtList_sound dec pf.blocks sb.argCount pf.locals .Regular pf.start
            (.block term0 (entryValidateStmts sb.argCount) rem0)
            PolyStructuredExits.empty .ret sb.body.statements cert hinv0 hrest
        rcases h0 with ⟨rfl, rfl⟩
        have hbids' := blockIdsValid_sound hbids
        obtain ⟨hlids', hblids'⟩ := localIdsValid_sound hlids
        have hargb' := Nat.le_of_ble_eq_true hargb
        exact ⟨sb, r0, hbody, hid, hname, safetyKind_beq_eq hsaf,
          htv, hcv, htc, hargs, hret, hstart, habi, hlow, hsop, hiw, hloc,
          constInitKind_beq_eq hcik, hprom, hbids', hlids', hblids', hargb', hhyg⟩

/-! ## Section 5: Unit Tests (Kernel-Verified via `decide`) -/

section UnitTests

private def testStraightBlocks : PolyBlockMap :=
  [ (0, { statements := [.Assign (.Local 0) (.Constant (.Bool true) 0)]
          terminator := .Return
          kind := .Regular }) ]

example : PolyStructured testStraightBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testStraightBlocks 0 PolyStructuredExits.empty .ret (by decide)

private def testSwitchBlocks : PolyBlockMap :=
  [ (0, { statements := [.StorageLive 2]
          terminator := .Switch (.Load (.Local 1)) [(1, 1), (0, 2)] 2
          kind := .Regular })
  , (1, { statements := [.Assign (.Local 2) (.Constant (.Bool true) 0)]
          terminator := .Goto 3
          kind := .Regular })
  , (2, { statements := [.Assign (.Local 2) (.Constant (.Bool false) 0)]
          terminator := .Goto 3
          kind := .Regular })
  , (3, { statements := [.Assign (.Local 0) (.Load (.Local 2)), .StorageDead 2]
          terminator := .Return
          kind := .Regular }) ]

example : PolyStructured testSwitchBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testSwitchBlocks 0 PolyStructuredExits.empty
    (.seq 3 (.switch [.stmts 3, .stmts 3] (.stmts 3)) .ret)
    (by decide)

private def testLoopBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Goto 1
          kind := .Regular })
  , (1, { statements := []
          terminator := .Switch (.Load (.Local 1)) [(1, 2)] 3
          kind := .Regular })
  , (2, { statements := []
          terminator := .Goto 1
          kind := .Regular })
  , (3, { statements := []
          terminator := .Goto 4
          kind := .Regular })
  , (4, { statements := [.Assign (.Local 0) (.Load (.Local 1))]
          terminator := .Return
          kind := .Regular }) ]

example : PolyStructured testLoopBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testLoopBlocks 0 PolyStructuredExits.empty
    (.seq 4
      (.seq 1 (.stmts 1)
        (.loop 1 4 (.switch [.cont 0 1] (.brk 0 4))))
      .ret)
    (by decide)

private def testDecOracle : DecLoweringOracle where
  stmtLowers := fun _ s ss =>
    match s, ss with
    | .Nop, [] => true
    | _, _ => false
  stmtSplitLowers := fun _ _ _ _ => false
  callLowers := fun _ _ _ _ _ _ => false
  callIndLowers := fun _ _ _ _ _ _ => false
  assertLowers := fun _ _ => false
  switchLowers := fun _ _ _ => false
  dropLowers := fun _ _ _ _ => false

private def testLlbcFun : LLBCFunDecl :=
  { id := 0
    itemMeta := { name := "test_id", shortName := "test_id" }
    generics := {}
    signature := { inputs := [.Scalar .Bool], output := .Scalar .Bool }
    body := some { argCount := 1, locals := [], body := { statements := [.Nop, .Return] } } }

private def testPolyFun : PolyFunction :=
  { id := 0
    name := "test_id"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := []
    args := [1]
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    blocks := [(0, { statements := [.Validate (.Local 1) true], terminator := .Return, kind := .Regular })]
    start := 0 }

example : LowersToFun testDecOracle.toOracle testLlbcFun testPolyFun :=
  checkLowersToFun_sound testDecOracle testLlbcFun testPolyFun
    (LowerCert.ofList [.basic 0, .ret]) (by decide)

/-! #### Pass 3 Adversarial Regression Tests (`P1-2` & `P1-3`) -/

private def testSwitchDecOracle : DecLoweringOracle where
  stmtLowers := fun _ s ss =>
    match s, ss with
    | .Nop, [] => true
    | _, _ => false
  stmtSplitLowers := fun _ _ _ _ => false
  callLowers := fun _ _ _ _ _ _ => false
  callIndLowers := fun _ _ _ _ _ _ => false
  assertLowers := fun _ _ => false
  switchLowers := fun _ scrut casePairs =>
    match scrut, casePairs with
    | .Load (.Local 1), [(0, 1)] => true
    | _, _ => false
  dropLowers := fun _ _ _ _ => false

private def testSwitchData : LLBCSwitchData :=
  { scrutinee := .Copy { kind := .Local 1, ty := .Scalar .Bool }
    branches := [({ kind := .Bool false, ty := .Scalar .Bool }, 1)]
    fallback := 0 }

/-- `P1-2` negative: `loopDiverge` jumping to unchecked block `99` via `.Break 0` (`id_loop`)
    is rejected (`= false`). -/
private def p12IdLoopLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some { argCount := 1, locals := [], body := { statements := [.Loop { statements := [.Break 0] }] } } }

private def p12IdLoopPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 99, kind := .Regular }) ] }

example :
    checkLowersToFun testSwitchDecOracle p12IdLoopLlbc p12IdLoopPoly
      (LowerCert.ofList [.loopDiverge 1 99 (LowerCert.ofList [.brk 99])]) = false := by
  decide

/-- `P1-2` negative: `loopDiverge` inside an `if` branch with `.Break 0` skipping trailing `.UndefinedBehavior`
    is rejected (`= false`). -/
private def p12LoopInIfLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some
      { argCount := 1, locals := []
        body :=
          { statements :=
              [ .Switch testSwitchData
                  [ { statements := [.Loop { statements := [.Break 0] }, .UndefinedBehavior] }
                  , { statements := [.Return] } ] ] } } }

private def p12LoopInIfPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Switch (.Load (.Local 1)) [(0, 2)] 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 3, kind := .Regular })
      , (2, { statements := [], terminator := .Return, kind := .Regular })
      , (3, { statements := [], terminator := .Goto 4, kind := .Regular })
      , (4, { statements := [], terminator := .Return, kind := .Regular }) ] }

example :
    checkLowersToFun testSwitchDecOracle p12LoopInIfLlbc p12LoopInIfPoly
      (LowerCert.ofList
        [ .switch [(0, 1)] [1, 2] none
            (LowerBranchCerts.ofList
              [ [ .loopDiverge 3 4 (LowerCert.ofList [.brk 4]) ]
              , [ .ret ] ]) ]) = false := by
  decide

/-- `P1-2` positive controls: genuine infinite loop (`noBreakAtDepth 0 body = true`) succeeds with
    `loopDiverge`, and breaking loop succeeds with `.loop 1 (some 2)`. -/
private def p12InfLoopLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some { argCount := 1, locals := [], body := { statements := [.Loop { statements := [.Nop] }] } } }

private def p12InfLoopPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 1, kind := .Regular }) ] }

example :
    LowersToFun testSwitchDecOracle.toOracle p12InfLoopLlbc p12InfLoopPoly :=
  checkLowersToFun_sound testSwitchDecOracle p12InfLoopLlbc p12InfLoopPoly
    (LowerCert.ofList [.loopDiverge 1 1 (LowerCert.ofList [.basic 0])]) (by decide)

private def p12BreakLoopPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 2, kind := .Regular })
      , (2, { statements := [], terminator := .Return, kind := .Regular }) ] }

example :
    LowersToFun testSwitchDecOracle.toOracle p12IdLoopLlbc p12BreakLoopPoly :=
  checkLowersToFun_sound testSwitchDecOracle p12IdLoopLlbc p12BreakLoopPoly
    (LowerCert.ofList [.loop 1 (some 2) (LowerCert.ofList [.brk 2])]) (by decide)

/-- `P1-3` negative (`always_42`): `switchDiverge` with non-empty `rest` (`[.Nop, .Return]`) and a
    falling-through branch (`[]`) is rejected (`= false`). -/
private def p13Always42Llbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some
      { argCount := 1, locals := []
        body :=
          { statements :=
              [ .Switch testSwitchData [ { statements := [] }, { statements := [.Return] } ]
              , .Nop
              , .Return ] } } }

private def p13SwitchPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Switch (.Load (.Local 1)) [(0, 2)] 1, kind := .Regular })
      , (1, { statements := [], terminator := .Return, kind := .Regular })
      , (2, { statements := [], terminator := .Return, kind := .Regular }) ] }

example :
    checkLowersToFun testSwitchDecOracle p13Always42Llbc p13SwitchPoly
      (LowerCert.ofList
        [ .switch [(0, 1)] [1, 2] none
            (LowerBranchCerts.ofList [[], [.ret]]) ]) = false := by
  decide

/-- `P1-3` positive control 1: tail-merged `switchDiverge` with `rest = []` succeeds. -/
private def p13TailMergedLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some
      { argCount := 1, locals := []
        body :=
          { statements :=
              [ .Switch testSwitchData [ { statements := [.Nop] }, { statements := [.Return] } ] ] } } }

example :
    LowersToFun testSwitchDecOracle.toOracle p13TailMergedLlbc p13SwitchPoly :=
  checkLowersToFun_sound testSwitchDecOracle p13TailMergedLlbc p13SwitchPoly
    (LowerCert.ofList
      [ .switch [(0, 1)] [1, 2] none
          (LowerBranchCerts.ofList [[.basic 0], [.ret]]) ])
    (by decide)

/-- `P1-3` positive control 2: `switchDiverge` with non-empty `rest` where ALL branches genuinely
    diverge (`.Return` / `.UndefinedBehavior`) succeeds. -/
private def p13GenuineDivergeLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some
      { argCount := 1, locals := []
        body :=
          { statements :=
              [ .Switch testSwitchData
                  [ { statements := [.Return] }, { statements := [.UndefinedBehavior] } ]
              , .Nop
              , .Return ] } } }

private def p13GenuineDivergePoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Switch (.Load (.Local 1)) [(0, 2)] 1, kind := .Regular })
      , (1, { statements := [], terminator := .Return, kind := .Regular })
      , (2, { statements := [], terminator := .Unreachable, kind := .Regular }) ] }

example :
    LowersToFun testSwitchDecOracle.toOracle p13GenuineDivergeLlbc p13GenuineDivergePoly :=
  checkLowersToFun_sound testSwitchDecOracle p13GenuineDivergeLlbc p13GenuineDivergePoly
    (LowerCert.ofList
      [ .switch [(0, 1)] [1, 2] none
          (LowerBranchCerts.ofList [[.ret], [.ub]]) ])
    (by decide)

/-! #### Pass 4 Adversarial Regression Tests (`P1-1`, `P1-2`, & `P2-1`) -/

private def evilPolyBlocks : PolyBlockMap :=
  [(0, { statements := [], terminator := .Goto 99, kind := .Regular })]

/-- `P1-1` negative 1: `PolyStructured.loop` cannot discharge via `.empty` (`allowEmpty = false`). -/
example :
    checkPolyStructured evilPolyBlocks 0 PolyStructuredExits.empty (.loop 0 0 .empty) = false := by
  decide

/-- `P1-1` negative 2: `PolyStructured.loop` with `exits.normal = none` cannot use `.brk 0 99`. -/
example :
    checkPolyStructured evilPolyBlocks 0 PolyStructuredExits.empty (.loop 0 99 (.brk 0 99)) = false := by
  decide

private def goodInfLoopPolyBlocks : PolyBlockMap :=
  [(0, { statements := [], terminator := .Goto 0, kind := .Regular })]

/-- `P1-1` positive control: genuine `loop { goto 0 }` via `.cont 0 0` is accepted. -/
example : PolyStructured goodInfLoopPolyBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound goodInfLoopPolyBlocks 0 PolyStructuredExits.empty
    (.loop 0 0 (.cont 0 0)) (by decide)

private def p12EmptyLoopLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some { argCount := 1, locals := [], body := { statements := [.Loop { statements := [] }] } } }

private def p12EmptyLoopSeqRetLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some
      { argCount := 1, locals := []
        body := { statements := [.Loop { statements := [] }, .Return] } } }

private def p12WrongKindLoopPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 2, kind := .Cleanup })
      , (2, { statements := [.Assign (.Local 0) (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return, kind := .Regular }) ] }

private def p12MissingHeadLoopPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 99, kind := .Regular }) ] }

private def p12WrongKindSeqLoopPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 3, kind := .Cleanup })
      , (2, { statements := [], terminator := .Return, kind := .Regular })
      , (3, { statements := [.Assign (.Local 0) (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return, kind := .Regular }) ] }

private def p12GoodEmptyLoopPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 1, kind := .Regular }) ] }

/-- `P1-2` negative 1: `loop {}` with wrong-`BbKind` header block `1` is rejected (`= false`). -/
example :
    checkLowersToFun testSwitchDecOracle p12EmptyLoopLlbc p12WrongKindLoopPoly
      (LowerCert.ofList [.loopDiverge 1 1 .nil]) = false := by
  decide

/-- `P1-2` negative 2: `loop {}` with missing header block `99` is rejected (`= false`). -/
example :
    checkLowersToFun testSwitchDecOracle p12EmptyLoopLlbc p12MissingHeadLoopPoly
      (LowerCert.ofList [.loopDiverge 99 99 .nil]) = false := by
  decide

/-- `P1-2` negative 3: `loop {}; return;` with wrong-`BbKind` header block `1` is rejected (`= false`). -/
example :
    checkLowersToFun testSwitchDecOracle p12EmptyLoopSeqRetLlbc p12WrongKindSeqLoopPoly
      (LowerCert.ofList [.loop 1 (some 2) .nil, .ret]) = false := by
  decide

/-- `P1-2` negative 4: `loop { Nop }` with missing header block `99` is rejected (`= false`). -/
example :
    checkLowersToFun testSwitchDecOracle p12InfLoopLlbc p12MissingHeadLoopPoly
      (LowerCert.ofList [.loopDiverge 99 99 (LowerCert.ofList [.basic 0])]) = false := by
  decide

/-- `P1-2` positive control: genuine `loop {}` with `[(0, Goto 1 Regular), (1, Goto 1 Regular)]`
    is accepted (`LowersToFun`). -/
example :
    LowersToFun testSwitchDecOracle.toOracle p12EmptyLoopLlbc p12GoodEmptyLoopPoly :=
  checkLowersToFun_sound testSwitchDecOracle p12EmptyLoopLlbc p12GoodEmptyLoopPoly
    (LowerCert.ofList [.loopDiverge 1 1 .nil]) (by decide)

private def p21AssignStmt : LLBCStmt :=
  .Assign
    { kind := .Local 0, ty := .Scalar (.Integer (.Unsigned .U64)) }
    (.Use (.Const { kind := .Integer { value := 1, ty := .Unsigned .U64 }
                    ty := .Scalar (.Integer (.Unsigned .U64)) }) false)

private def p21PolyAssignStmt : PolyStatement :=
  .Assign (.Local 0) (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 1)

private def p21SwitchOracle : DecLoweringOracle :=
  { testSwitchDecOracle with
    stmtLowers := fun _ s ss =>
      match s, ss with
      | .Nop, [] => true
      | .Assign { kind := .Local 0, .. } (.Use (.Const { kind := .Integer _, .. }) false),
        [.Assign (.Local 0) (.Constant (.Int 1 _) 1)] => true
      | _, _ => false }

private def p21DirectJoinLlbc : LLBCFunDecl :=
  { testLlbcFun with
    body := some
      { argCount := 1, locals := []
        body :=
          { statements :=
              [ .Switch testSwitchData
                  [ { statements := [] }
                  , { statements := [p21AssignStmt] } ]
              , .Return ] } } }

private def p21DirectJoinPoly : PolyFunction :=
  { testPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true]
              terminator := .Switch (.Load (.Local 1)) [(0, 1)] 2, kind := .Regular })
      , (1, { statements := [p21PolyAssignStmt], terminator := .Goto 2, kind := .Regular })
      , (2, { statements := [], terminator := .Return, kind := .Regular }) ] }

/-- `P2-1` positive test: empty `then` branch jumping directly to `joinBb = 2`
    (which has `terminator = .Return`, no dummy `Goto 2` block) succeeds (`LowersToFun`). -/
example :
    LowersToFun p21SwitchOracle.toOracle p21DirectJoinLlbc p21DirectJoinPoly :=
  checkLowersToFun_sound p21SwitchOracle p21DirectJoinLlbc p21DirectJoinPoly
    (LowerCert.ofList
      [ .switch [(0, 1)] [2, 1] (some 2)
          (LowerBranchCerts.ofList [[], [.basic 1]])
      , .ret ])
    (by decide)

/-! #### Pass 5 Adversarial Regression Tests (`P1-1`) -/

private def p5GoodBlk0 : PolyBasicBlock :=
  { statements := [.Validate (.Local 1) true], terminator := .Return, kind := .Regular }

private def p5EvilBlk : PolyBasicBlock :=
  { statements := [], terminator := .Unreachable, kind := .Regular }

/-- `P1-1` Variant 1a negative: duplicate block ID `0` (`[(0, good_blk), (0, evil_blk)]`)
    is rejected (`= false`), while `[(0, good_blk)]` succeeds (`LowersToFun`). -/
example :
    checkLowersToFun testDecOracle testLlbcFun
      { testPolyFun with blocks := [(0, p5GoodBlk0), (0, p5EvilBlk)] }
      (LowerCert.ofList [.basic 0, .ret]) = false := by
  decide

example :
    LowersToFun testDecOracle.toOracle testLlbcFun
      { testPolyFun with blocks := [(0, p5GoodBlk0)] } :=
  checkLowersToFun_sound testDecOracle testLlbcFun
    { testPolyFun with blocks := [(0, p5GoodBlk0)] }
    (LowerCert.ofList [.basic 0, .ret]) (by decide)

/-- `P1-1` Variant 1b negative: out-of-`UInt32` block ID `4294967296` (`2^32`)
    is rejected (`= false`). -/
example :
    checkLowersToFun testDecOracle testLlbcFun
      { testPolyFun with blocks := [(0, p5GoodBlk0), (4294967296, p5EvilBlk)] }
      (LowerCert.ofList [.basic 0, .ret]) = false := by
  decide

end UnitTests

end LLBC

