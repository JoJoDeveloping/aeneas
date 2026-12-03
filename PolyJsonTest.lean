import MiniRust.Poly.Syntax
import MiniRust.Poly.Json
import MiniRust.Poly.Monomorphize
import MiniRust.Poly.HasRepr
import MiniRust.Run

open Specr MiniRust MiniRust.Poly
open Lean (Json fromJson?)

def main (args : List String) : IO UInt32 := do
  let mut runExec := false
  let mut treeBorrows := false
  let mut pathOpt : Option String := none
  for arg in args do
    if arg == "--run" then
      runExec := true
    else if arg == "--tree-borrows" then
      treeBorrows := true
    else if pathOpt.isNone then
      pathOpt := some arg
    else
      IO.eprintln s!"unexpected argument: {arg}"
      return 1
  let some path := pathOpt
    | do
      IO.eprintln "usage: poly-json-test [--run] [--tree-borrows] <bundle.poly.json>"
      return 1
  let text ← IO.FS.readFile path
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error err =>
      IO.eprintln s!"Json.parse error: {err}"
      return 1
  let bundle ← match fromJson? (α := PolyBundle) j with
    | .ok b => pure b
    | .error err =>
      IO.eprintln s!"PolyBundle fromJson? error: {err}"
      return 1
  let monoProg ← match monomorphize? X86_64 bundle with
    | .ok p => pure p
    | .error err =>
      IO.eprintln s!"monomorphize? error: {err}"
      return 1
  match monoProg.checkWf X86_64 with
  | .error msg =>
    IO.eprintln s!"checkWf ill-formed: {msg}"
    return 1
  | .ok () =>
    match checkBundleOracle X86_64 monoProg bundle with
    | .error msg =>
      IO.eprintln s!"oracle HasRepr error: {msg}"
      return 1
    | .ok () => pure ()
    let safeCount := bundle.functions.foldl (fun acc f => if f.safety == .Safe then acc + 1 else acc) 0
    let unsafeCount := bundle.functions.foldl (fun acc f => if f.safety == .Unsafe then acc + 1 else acc) 0
    IO.println s!"OK {path}: poly_fns={bundle.functions.size} (safe={safeCount}, unsafe={unsafeCount}) oracle={bundle.oracle.entries.length} mono_fns={monoProg.functions.len} wf=ok oracle_wf=ok"
    if !runExec then
      return 0
    let res ← if treeBorrows then
        runTreeBorrowsProgramIO X86_64 monoProg
      else
        runBasicProgramIO X86_64 monoProg
    match res.outcome with
    | .Terminated .MachineStop => return 0
    | .Terminated info =>
      if let some msg := info.formatFatalError then
        IO.eprintln msg
      return 101
    | .SpecPanic msg =>
      IO.eprintln s!"internal spec panic: {msg}"
      return 102
    | .StuckPick msg =>
      IO.eprintln s!"stuck pick: {msg}"
      return 102
    | .FuelExhausted =>
      IO.eprintln "fuel exhausted"
      return 102
