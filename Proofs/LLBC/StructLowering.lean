import PolyMiniRust.Syntax

/-!
# Structured Poly CFG Decomposition & Translation Validator

Pure (Iris-free) Layer-2 structured CFG decomposition and decidable translation-validation
checker over lowered `MiniRust.Poly.PolyFunction` basic-block CFGs.

## Architecture

1. **Section 1 (`PolyStructuredExits` & CFG Lookup)**: Exit targets in `PolyFunction`'s
   `Nat` block-ID space, mirroring `MiniRust.Iris.StructuredExits`, together with `List`-based
   `PolyBlockMap` lookup and ID-validity helpers and lemmas.
2. **Section 2 (`PolyStructured`)**: Inductive structured CFG region decomposition directly over
   `PolyBlockMap`.
3. **Section 3 (`PolyStructCert`, `checkPolyStructured`, `buildPolyStructCert?`)**:
   Total, kernel-reducible structural CFG validator, fuel-bounded certificate builder, and
   kernel-checked soundness theorem (`checkPolyStructured_sound`).
4. **Section 4**: Unit tests verified by `decide`.
-/

namespace LLBC

open MiniRust.Poly
open MiniRust (CallingConvention BbKind BbName)

/-! ## Section 1: `PolyStructuredExits` & CFG Block Lookup Helpers -/

/-- Convert a `Nat` block ID from `PolyFunction` into a `MiniRust.BbName`,
    matching `MiniRust.Poly.mkName`. -/
@[reducible] def bbNameOfNat (n : Nat) : BbName :=
  ⟨⟨UInt32.ofNat n⟩⟩

/-- Exit block IDs (in `PolyFunction`'s `Nat` block-ID space) for a structured LLBC region,
    mirroring `MiniRust.Iris.StructuredExits` (no separate `unwind` exit slot: unwind branches
    reuse `exits.withNormal none` and do not restrict `BbKind`, matching `LangStep` /
    `StructBridge.LStructWP_withNormal_none`). -/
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

/-- Look up a basic block by its `Nat` block ID in a `PolyBlockMap` (first-match-wins on raw
    `Nat` keys; agrees with `instantiatePolyFunction?`'s last-write-wins `UInt32` map under
    `blockIdsValid blocks`, enforced by `checkPolyStructured` and by `StandardFunInst.blocks_ok`). -/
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
  | .Drop place _ _ _ _ _ packedSub? placeDeads =>
    polyPlaceLocalIds place ++
      (match packedSub? with
       | some (base, _, _) => polyPlaceLocalIds base
       | none => []) ++
      placeDeads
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
    was unconstrained because the enclosing loop had `exits.normal = none`).
    Unwind branches reuse `exits.withNormal none` (no separate `unwind` exit slot) and do not
    restrict `BbKind`, matching `LangStep` / `StructBridge.LStructWP_withNormal_none`;
    `.StartUnwind` and `.StopUnwind` are intentionally outside this structured fragment
    (conservatively rejected). -/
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
  | drop (allowEmpty : Bool) (disabledBrks : List Nat)
      (entry : Nat) (ss : List PolyStatement) (kind : BbKind)
      (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBb : Nat) (unwindOpt : Option Nat)
      (packAlign? : Option Nat) (packedSub? : Option (PolyPlaceExpr × Nat × Nat))
      (placeDeads : List Nat) (exits : PolyStructuredExits) :
      lookupBlock? blocks entry =
        some { statements := ss
               terminator := .Drop place ty callee nextBb unwindOpt packAlign? packedSub? placeDeads
               kind } →
      PolyStructuredAux blocks true disabledBrks nextBb exits →
      (∀ uwBb, unwindOpt = some uwBb → PolyStructuredAux blocks true disabledBrks uwBb (exits.withNormal none)) →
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
    with exit targets `exits`. `lookupBlock?` is first-match-wins on raw `Nat` keys and agrees
    with `instantiatePolyFunction?`'s last-write-wins `UInt32` map under `blockIdsValid blocks`
    (enforced by `checkPolyStructured` and by `StandardFunInst.blocks_ok`). -/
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
  | drop _ db e ss k pl ty cal nb uo pa ps pds ex hblk hn hu _ _ =>
    exact .drop true db e ss k pl ty cal nb uo pa ps pds ex hblk hn hu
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
  | drop a _ e ss k pl ty cal nb uo pa ps pds ex hblk _ _ ihn ihu =>
    exact .drop a d2 e ss k pl ty cal nb uo pa ps pds ex hblk
      (ihn hsub) (fun b hb => ihu b hb hsub)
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
  | drop _ _ _ _ _ _ _ _ _ _ _ _ _ _ hblk => simp [lookupBlock?] at hblk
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
      (if exits.normal.isNone then [0] else [])
      header (exits.enterLoop brkBb header)) :
    PolyStructured blocks entry exits :=
  .seq true [] entry header exits
    (.stmts true [] entry header ss kind (exits.withNormal (some header)) hblk rfl)
    (.loop true [] header brkBb exits hbrk (by simpa only [List.map_nil, List.append_nil] using hbody))

/-- Next normal continuation block for single-successor non-unwinding terminators
    (`Call`, `CallIndirect`, `Intrinsic`, `Drop`). -/
def termNextCont? : PolyTerminator → Option Nat
  | .Call _ _ _ _ (some nextBb) none => some nextBb
  | .CallIndirect _ _ _ _ (some nextBb) none => some nextBb
  | .Intrinsic _ _ _ (some nextBb) => some nextBb
  | .Drop _ _ _ nextBb none _ _ _ => some nextBb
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
  | Drop place ty callee nextBb uwOpt packAlign? packedSub? placeDeads =>
    cases uwOpt with
    | some _ => simp [termNextCont?] at hcont
    | none =>
      simp [termNextCont?] at hcont
      subst hcont
      refine .drop allowEmpty disabledBrks entry ss kind place ty callee nextBb none
        packAlign? packedSub? placeDeads exits hblk hnext ?_
      intro b hb; cases hb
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

/-! ## Section 3: `PolyStructCert`, `checkPolyStructured`, and `buildPolyStructCert?` -/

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
  | drop (next : PolyStructCert) (unwind? : Option PolyStructCert)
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
    | .drop nextCert uw? =>
      match lookupBlock? blocks entry with
      | some blk =>
        match blk.terminator with
        | .Drop _ _ _ nextBb uwOpt _ _ _ =>
          checkPolyStructuredAux blocks true disabledBrks nextBb exits nextCert &&
          checkOptCertAux blocks disabledBrks (exits.withNormal none) uwOpt uw?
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

/-- Kernel-reducible validator checking that `blocks` has valid distinct `UInt32` block IDs
    (`blockIdsValid`) and starting at `entry` with `exits` satisfies the structured
    decomposition `cert`. -/
def checkPolyStructured (blocks : PolyBlockMap) (entry : Nat) (exits : PolyStructuredExits)
    (cert : PolyStructCert) : Bool :=
  blockIdsValid blocks && checkPolyStructuredAux blocks true [] entry exits cert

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
    | drop nextCert uw? =>
      simp only [checkPolyStructuredAux] at h
      rcases hblk : lookupBlock? blocks entry with _ | ⟨ss, term, kind⟩
      · rw [hblk] at h; simp at h
      · rw [hblk] at h
        cases term <;> simp at h
        rcases h with ⟨hn, hu⟩
        exact .drop allowEmpty disabledBrks entry ss kind _ _ _ _ _ _ _ _ exits hblk
          (checkPolyStructuredAux_sound blocks true disabledBrks _ exits nextCert hn)
          (checkOptCertAux_sound blocks disabledBrks (exits.withNormal none) _ uw? hu)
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
    PolyStructured blocks entry exits := by
  simp only [checkPolyStructured, Bool.and_eq_true] at h
  exact checkPolyStructuredAux_sound blocks true [] entry exits cert h.2

theorem checkPolyStructured_blockIdsValid (blocks : List (Nat × PolyBasicBlock)) (entry : Nat)
    (exits : PolyStructuredExits) (cert : PolyStructCert)
    (h : checkPolyStructured blocks entry exits cert = true) :
    (∀ p ∈ blocks, p.1 < UInt32.size) ∧ (blocks.map Prod.fst).Nodup := by
  simp only [checkPolyStructured, Bool.and_eq_true] at h
  exact blockIdsValid_sound h.1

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
            -- `disabledBrks` is empty since `buildPolyStructCert?` emits acyclic certs without `.loop`.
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
        | .Switch _ cases fb => do
          let brs ← cases.mapM (fun (_, tgt) => buildPolyStructCert? blocks tgt exits fuel')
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
        | .Drop _ _ _ nextBb uwOpt _ _ _ => do
          let nextCert ← buildPolyStructCert? blocks nextBb exits fuel'
          let uw? ← match uwOpt with
            | none => some none
            | some bb => (buildPolyStructCert? blocks bb (exits.withNormal none) fuel').map some
          return .drop nextCert uw?
        | .StartUnwind _ _ => none
        | .StopUnwind _ => none

/-! ## Section 4: Unit Tests (Kernel-Verified via `decide`) -/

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

/-! #### Adversarial & Positive Regression Tests (`PolyStructured.loop` / `checkPolyStructured`) -/

private def evilPolyBlocks : PolyBlockMap :=
  [(0, { statements := [], terminator := .Goto 99, kind := .Regular })]

/-- `PolyStructured.loop` cannot discharge via `.empty` (`allowEmpty = false`). -/
example :
    checkPolyStructured evilPolyBlocks 0 PolyStructuredExits.empty (.loop 0 0 .empty) = false := by
  decide

/-- `PolyStructured.loop` with `exits.normal = none` cannot use `.brk 0 99`. -/
example :
    checkPolyStructured evilPolyBlocks 0 PolyStructuredExits.empty (.loop 0 99 (.brk 0 99)) = false := by
  decide

private def goodInfLoopPolyBlocks : PolyBlockMap :=
  [(0, { statements := [], terminator := .Goto 0, kind := .Regular })]

/-- Positive control: genuine `loop { goto 0 }` via `.cont 0 0` is accepted. -/
example : PolyStructured goodInfLoopPolyBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound goodInfLoopPolyBlocks 0 PolyStructuredExits.empty
    (.loop 0 0 (.cont 0 0)) (by decide)

/-! #### `P2-1` ID Validity, `buildPolyStructCert?`, Nesting & Constructor Regression Tests -/

private def dupBlockIdPolyBlocks : PolyBlockMap :=
  [ (0, { statements := [], terminator := .Return, kind := .Regular })
  , (0, { statements := [], terminator := .Goto 999, kind := .Regular }) ]

private def wrapBlockIdPolyBlocks : PolyBlockMap :=
  [ (0, { statements := [], terminator := .Return, kind := .Regular })
  , (4294967296, { statements := [], terminator := .Goto 999, kind := .Regular }) ]

/-- `P2-1` negative control: duplicate block IDs are rejected. -/
example : blockIdsValid dupBlockIdPolyBlocks = false := by decide
example : checkPolyStructured dupBlockIdPolyBlocks 0 PolyStructuredExits.empty .ret = false := by
  decide

/-- `P2-1` negative control: `UInt32` wrap-around block IDs (`≥ UInt32.size`) are rejected. -/
example : blockIdsValid wrapBlockIdPolyBlocks = false := by decide
example : checkPolyStructured wrapBlockIdPolyBlocks 0 PolyStructuredExits.empty .ret = false := by
  decide

/-- `localIdsValid` positive and negative controls (duplicates and `≥ UInt32.size`). -/
example : localIdsValid [(0, 0)] testStraightBlocks = true := by decide
example : localIdsValid [(0, 0), (0, 1)] testStraightBlocks = false := by decide
example : localIdsValid [(4294967296, 0)] testStraightBlocks = false := by decide
example :
    localIdsValid [(0, 0)]
      [(0, { statements := [.StorageLive 4294967296], terminator := .Return, kind := .Regular })] =
    false := by
  decide

/-- `buildPolyStructCert?` positive controls: straight-line return and switch CFGs validate. -/
example :
    (match buildPolyStructCert? testStraightBlocks 0 PolyStructuredExits.empty 4 with
     | some c => checkPolyStructured testStraightBlocks 0 PolyStructuredExits.empty c
     | none => false) = true := by
  decide

example :
    (match buildPolyStructCert? testSwitchBlocks 0 PolyStructuredExits.empty 8 with
     | some c => checkPolyStructured testSwitchBlocks 0 PolyStructuredExits.empty c
     | none => false) = true := by
  decide

private def nestedLoopOkPolyBlocks : PolyBlockMap :=
  [ (0, { statements := [], terminator := .Goto 1, kind := .Regular })
  , (1, { statements := [], terminator := .Goto 2, kind := .Regular })
  , (2, { statements := [], terminator := .Goto 0, kind := .Regular }) ]

private def nestedLoopBadBrkPolyBlocks : PolyBlockMap :=
  [ (0, { statements := [], terminator := .Goto 1, kind := .Regular })
  , (1, { statements := [], terminator := .Goto 99, kind := .Regular })
  , (2, { statements := [], terminator := .Goto 0, kind := .Regular }) ]

/-- Nested loop with outer `exits.normal = none` (dummy `brkBb = 99`) and inner `exits.normal = some 2`:
    accepts `.brk 0 2` and rejects `.brk 1 99` via `disabledBrks.map (· + 1)` shifting. -/
example :
    checkPolyStructured nestedLoopOkPolyBlocks 0 PolyStructuredExits.empty
      (.loop 0 99 (.seq 1 (.stmts 1) (.seq 2 (.loop 1 2 (.brk 0 2)) (.cont 0 0)))) = true := by
  decide

example :
    checkPolyStructured nestedLoopBadBrkPolyBlocks 0 PolyStructuredExits.empty
      (.loop 0 99 (.seq 1 (.stmts 1) (.seq 2 (.loop 1 2 (.brk 1 99)) (.cont 0 0)))) = false := by
  decide

/-- `allowEmpty = false` propagates into the left branch of `.seq` inside `.loop`. -/
example :
    checkPolyStructured goodInfLoopPolyBlocks 0 PolyStructuredExits.empty
      (.loop 0 0 (.seq 0 .empty (.cont 0 0))) = false := by
  decide

private def testCallPolyBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
            .Rust [] (.Local 0) (some 1) (some 2)
          kind := .Regular })
  , (1, { statements := [], terminator := .Return, kind := .Regular })
  , (2, { statements := [], terminator := .ResumeUnwind, kind := .Cleanup }) ]

private def testCallIndirectPolyBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .CallIndirect (.Load (.Local 1)) .Rust [] (.Local 0) (some 1) (some 2)
          kind := .Regular })
  , (1, { statements := [], terminator := .Return, kind := .Regular })
  , (2, { statements := [], terminator := .ResumeUnwind, kind := .Cleanup }) ]

private def testCallUwOnlyPolyBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
            .Rust [] (.Local 0) none (some 2)
          kind := .Regular }) ]

private def testCallIndirectUwOnlyPolyBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .CallIndirect (.Load (.Local 1)) .Rust [] (.Local 0) none (some 2)
          kind := .Regular }) ]

/-- `.call` and `.callIndirect` positive controls and unwind `exits.withNormal none` negative controls. -/
example : PolyStructured testCallPolyBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testCallPolyBlocks 0 PolyStructuredExits.empty
    (.call (some .ret) (some .resumeUnwind)) (by decide)

example : PolyStructured testCallIndirectPolyBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testCallIndirectPolyBlocks 0 PolyStructuredExits.empty
    (.callIndirect (some .ret) (some .resumeUnwind)) (by decide)

example :
    checkPolyStructured testCallUwOnlyPolyBlocks 0
      { PolyStructuredExits.empty with normal := some 2 }
      (.call none (some .empty)) = false := by
  decide

example :
    checkPolyStructured testCallIndirectUwOnlyPolyBlocks 0
      { PolyStructuredExits.empty with normal := some 2 }
      (.callIndirect none (some .empty)) = false := by
  decide

private def testIntrinsicSomeBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Intrinsic .Assume [] (.Local 0) (some 1)
          kind := .Regular })
  , (1, { statements := [], terminator := .Return, kind := .Regular }) ]

private def testIntrinsicNoneBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Intrinsic .Exit [] (.Local 0) none
          kind := .Regular }) ]

/-- `.intrinsic` (`some` and `none`) positive controls. -/
example : PolyStructured testIntrinsicSomeBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testIntrinsicSomeBlocks 0 PolyStructuredExits.empty
    (.intrinsic (some .ret)) (by decide)

example : PolyStructured testIntrinsicNoneBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testIntrinsicNoneBlocks 0 PolyStructuredExits.empty
    (.intrinsic none) (by decide)

/-- `.abort`, `.abortGoto`, `.retGoto`, `.unreachable`, and `.resumeUnwind` positive controls. -/
example :
    PolyStructured
      [(0, { statements := [], terminator := .Intrinsic .Abort [] (.Local 0) none, kind := .Regular })]
      0 PolyStructuredExits.empty :=
  checkPolyStructured_sound _ 0 PolyStructuredExits.empty .abort (by decide)

example :
    PolyStructured
      [(0, { statements := [], terminator := .Goto 5, kind := .Regular })]
      0 { PolyStructuredExits.empty with abort := some 5 } :=
  checkPolyStructured_sound _ 0 { PolyStructuredExits.empty with abort := some 5 }
    (.abortGoto 5) (by decide)

example :
    PolyStructured
      [(0, { statements := [], terminator := .Goto 6, kind := .Regular })]
      0 { PolyStructuredExits.empty with ret := some 6 } :=
  checkPolyStructured_sound _ 0 { PolyStructuredExits.empty with ret := some 6 }
    (.retGoto 6) (by decide)

example :
    PolyStructured
      [(0, { statements := [], terminator := .Unreachable, kind := .Regular })]
      0 PolyStructuredExits.empty :=
  checkPolyStructured_sound _ 0 PolyStructuredExits.empty .unreachable (by decide)

example :
    PolyStructured
      [(0, { statements := [], terminator := .ResumeUnwind, kind := .Cleanup })]
      0 PolyStructuredExits.empty :=
  checkPolyStructured_sound _ 0 PolyStructuredExits.empty .resumeUnwind (by decide)

private def testAssertOkBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Switch (.Load (.Local 1)) [(1, 1)] 2
          kind := .Regular })
  , (1, { statements := [], terminator := .Return, kind := .Regular })
  , (2, { statements := [], terminator := .Intrinsic .Abort [] (.Local 0) none, kind := .Regular }) ]

private def testAssertBadTagBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Switch (.Load (.Local 1)) [(2, 1)] 2
          kind := .Regular })
  , (1, { statements := [], terminator := .Return, kind := .Regular })
  , (2, { statements := [], terminator := .Intrinsic .Abort [] (.Local 0) none, kind := .Regular }) ]

private def testAssertBadFailBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Switch (.Load (.Local 1)) [(1, 1)] 2
          kind := .Regular })
  , (1, { statements := [], terminator := .Return, kind := .Regular })
  , (2, { statements := [], terminator := .Return, kind := .Regular }) ]

/-- `.assert` positive and negative controls (`okTag ∉ {0, 1}` and non-`Abort` `failBb`). -/
example : PolyStructured testAssertOkBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testAssertOkBlocks 0 PolyStructuredExits.empty
    (.assert 1 2 .ret) (by decide)

example :
    checkPolyStructured testAssertBadTagBlocks 0 PolyStructuredExits.empty
      (.assert 1 2 .ret) = false := by
  decide

example :
    checkPolyStructured testAssertBadFailBlocks 0 PolyStructuredExits.empty
      (.assert 1 2 .ret) = false := by
  decide

private def testDropPolyBlocks : PolyBlockMap :=
  [ (0, { statements := []
          terminator := .Drop (.Local 1) 0
            (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
            1 (some 2) none (some (.Local 3, 0, 1)) [1]
          kind := .Regular })
  , (1, { statements := [], terminator := .Return, kind := .Regular })
  , (2, { statements := [], terminator := .ResumeUnwind, kind := .Cleanup }) ]

/-- `.drop` positive control, `buildPolyStructCert?` positive control, unwind `withNormal none`
    negative control, and `localIdsValid` controls on `Drop` (`place`, `packedSub?`, `placeDeads`). -/
example : PolyStructured testDropPolyBlocks 0 PolyStructuredExits.empty :=
  checkPolyStructured_sound testDropPolyBlocks 0 PolyStructuredExits.empty
    (.drop .ret (some .resumeUnwind)) (by decide)

example :
    (match buildPolyStructCert? testDropPolyBlocks 0 PolyStructuredExits.empty 4 with
     | some c => checkPolyStructured testDropPolyBlocks 0 PolyStructuredExits.empty c
     | none => false) = true := by
  decide

example :
    checkPolyStructured testDropPolyBlocks 0
      { PolyStructuredExits.empty with normal := some 2 }
      (.drop .ret (some .empty)) = false := by
  decide

example :
    localIdsValid [(1, 0), (3, 0)] testDropPolyBlocks = true := by
  decide

example :
    localIdsValid [(1, 0)]
      [(0, { statements := []
             terminator := .Drop (.Local 1) 0
               (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
               1 none none none [4294967296]
             kind := .Regular })] = false := by
  decide

example :
    localIdsValid [(1, 0)]
      [(0, { statements := []
             terminator := .Drop (.Local 1) 0
               (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
               1 none none (some (.Local 4294967296, 0, 1)) []
             kind := .Regular })] = false := by
  decide

end UnitTests

end LLBC
