import LLBC.Syntax

/-!
# Structured LLBC → Basic-Block CFG Destructuring

Pure pass translating Charon's structured LLBC (`Block` with `Loop`, `Switch`, `Break(depth)`,
`Continue(depth)`, `Call`, `Drop`, `Assert`, `Return`, `UndefinedBehavior`) into a flat
polymorphic CFG (`CfgBody`).

Semantics follow `charon/src/ast/bodies/structured.rs`:
- `Break 0` jumps to the exit of the innermost enclosing `Loop`; `Break k` jumps out of `k + 1` loops.
- `Continue 0` jumps to the header of the innermost enclosing `Loop`.
- Falling off the end of a `Loop` body implicitly jumps back to that loop's header.
- Falling off the end of a `Switch` branch jumps to the join block after the `Switch`.
-/

namespace MiniRust.LLBC

/-! ## Destructured Polymorphic LLBC CFG -/

inductive CfgStmt where
  | Assign (dest : Place) (rval : Rvalue)
  | SetDiscriminant (dest : Place) (variant : VariantId)
  | StorageLive (loc : LocalId)
  | StorageDead (loc : LocalId)
  | PlaceMention (place : Place)
  | Unsupported (tag : String)
  deriving Repr

inductive CfgTerminator where
  | Goto (target : BbId)
  | Switch (scrutinee : Operand) (cases : List (ConstExpr × BbId)) (fallback : BbId)
  | Call (call : Call) (dest : Place) (next : BbId) (onUnwind : Option BbId)
  | Panic (call : Call) (onUnwind : Option BbId)
  | Drop (place : Place) (fnPtr : FnPtr) (kind : DropKind) (next : BbId) (onUnwind : Option BbId)
  | Assert (data : AssertData) (next : BbId) (onUnwind : Option BbId)
  | UnwindTerminate (funId : FunDeclId)
  | UnwindResume
  | Return
  | UndefinedBehavior
  deriving Repr

structure CfgBlock where
  stmts : List CfgStmt
  term : CfgTerminator
  isCleanup : Bool := false
  deriving Repr

structure CfgBody where
  argCount : Nat
  locals : List LocalDecl
  blocks : Array CfgBlock
  start : BbId := 0
  deriving Repr

private structure DestrState where
  blocks : Array CfgBlock := #[]
  curId : BbId := 0
  curStmtsRev : List CfgStmt := []
  terminated : Bool := false
  isCleanup : Bool := false

private abbrev DestrM := StateT DestrState (Except String)

private def dummyBlock : CfgBlock :=
  { stmts := [], term := .UndefinedBehavior, isCleanup := false }

private def allocBlock : DestrM BbId := do
  let st ← get
  let id := st.blocks.size
  set { st with blocks := st.blocks.push dummyBlock }
  return id

private def startAt (bb : BbId) (cleanup : Bool) : DestrM Unit := do
  modify fun st =>
    { st with curId := bb, curStmtsRev := [], terminated := false, isCleanup := cleanup }

private def pushStmt (stmt : CfgStmt) : DestrM Unit := do
  modify fun st =>
    if st.terminated then st
    else { st with curStmtsRev := stmt :: st.curStmtsRev }

private def emitTerm (term : CfgTerminator) : DestrM Unit := do
  modify fun st =>
    if st.terminated then st
    else
      let blk : CfgBlock := {
        stmts := st.curStmtsRev.reverse
        term
        isCleanup := st.isCleanup
      }
      { st with
        blocks := st.blocks.set! st.curId blk
        curStmtsRev := []
        terminated := true }

mutual
  private partial def compileUnwind (loops : List (BbId × BbId)) (onUnwind : Block) :
      DestrM (Option BbId) := do
    if onUnwind.statements.isEmpty then
      return none
    let saved ← get
    let uwId ← allocBlock
    startAt uwId true
    compileBlock loops onUnwind .UnwindResume
    let after ← get
    set { after with
      curId := saved.curId
      curStmtsRev := saved.curStmtsRev
      terminated := saved.terminated
      isCleanup := saved.isCleanup }
    return some uwId

  private partial def compileStmt (loops : List (BbId × BbId)) (stmt : Statement) : DestrM Unit := do
    if (← get).terminated then
      return ()
    let cleanup := (← get).isCleanup
    match stmt with
    | .Assign dest rval => pushStmt (.Assign dest rval)
    | .SetDiscriminant dest variant => pushStmt (.SetDiscriminant dest variant)
    | .StorageLive loc => pushStmt (.StorageLive loc)
    | .StorageDead loc => pushStmt (.StorageDead loc)
    | .PlaceMention place => pushStmt (.PlaceMention place)
    | .Nop => pure ()
    | .Unsupported tag => pushStmt (.Unsupported tag)
    | .Return => emitTerm .Return
    | .UndefinedBehavior => emitTerm .UndefinedBehavior
    | .UnwindResume => emitTerm .UnwindResume
    | .UnwindTerminate funId => emitTerm (.UnwindTerminate funId)
    | .Break depth =>
      match loops[depth]? with
      | some (breakBB, _) => emitTerm (.Goto breakBB)
      | none => throw s!"LLBC Break({depth}) outside enclosing loop (stack depth {loops.length})"
    | .Continue depth =>
      match loops[depth]? with
      | some (_, contBB) => emitTerm (.Goto contBB)
      | none => throw s!"LLBC Continue({depth}) outside enclosing loop (stack depth {loops.length})"
    | .Call call dest onUnwind =>
      let uw ← compileUnwind loops onUnwind
      let nextBB ← allocBlock
      emitTerm (.Call call dest nextBB uw)
      startAt nextBB cleanup
    | .Panic call onUnwind =>
      let uw ← compileUnwind loops onUnwind
      emitTerm (.Panic call uw)
    | .Drop place fnPtr kind onUnwind =>
      let uw ← compileUnwind loops onUnwind
      let nextBB ← allocBlock
      emitTerm (.Drop place fnPtr kind nextBB uw)
      startAt nextBB cleanup
    | .Assert data onUnwind =>
      let uw ← compileUnwind loops onUnwind
      let nextBB ← allocBlock
      emitTerm (.Assert data nextBB uw)
      startAt nextBB cleanup
    | .Loop body =>
      let headBB ← allocBlock
      let afterBB ← allocBlock
      emitTerm (.Goto headBB)
      startAt headBB cleanup
      compileBlock ((afterBB, headBB) :: loops) body (.Goto headBB)
      startAt afterBB cleanup
    | .Switch data branches =>
      let mut branchBBs : Array BbId := Array.mkEmpty branches.length
      for _ in branches do
        branchBBs := branchBBs.push (← allocBlock)
      let joinBB ← allocBlock
      let cases ← data.branches.mapM fun (c, idx) => do
        let some bb := branchBBs[idx]?
          | throw s!"LLBC Switch branch index {idx} out of bounds ({branchBBs.size} branches)"
        return (c, bb)
      let some fallbackBB := branchBBs[data.fallback]?
        | throw s!"LLBC Switch fallback index {data.fallback} out of bounds ({branchBBs.size} branches)"
      emitTerm (.Switch data.scrutinee cases fallbackBB)
      for (bb, br) in branchBBs.toList.zip branches do
        startAt bb cleanup
        compileBlock loops br (.Goto joinBB)
      startAt joinBB cleanup

  private partial def compileBlock (loops : List (BbId × BbId)) (blk : Block)
      (fallthrough : CfgTerminator) : DestrM Unit := do
    for stmt in blk.statements do
      if (← get).terminated then
        break
      compileStmt loops stmt
    if !(← get).terminated then
      emitTerm fallthrough
end

/-- Destructure a single Charon structured LLBC function body into a flat polymorphic CFG. -/
def destructureBody (sb : StructuredBody) : Except String CfgBody := do
  let action : DestrM BbId := do
    let entryBB ← allocBlock
    startAt entryBB false
    compileBlock [] sb.body .Return
    return entryBB
  let (entryBB, st) ← action.run {}
  return {
    argCount := sb.argCount
    locals := sb.locals
    blocks := st.blocks
    start := entryBB
  }

end MiniRust.LLBC
