import Proofs.MiniRust.Run
import Tools.MiniRustJson

open Specr MiniRust
open Lean (Json fromJson?)

private structure CliConfig where
  seed : Nat := 0
  runs : Nat := 1
  maxSteps : Nat := 5000000
  treeBorrows : Option TreeBorrowsParams := none
  filePath : Option String := none

private inductive CliError where
  | arg : String → CliError
  | fatal : String → CliError

private def parseArgs : List String → CliConfig → Except CliError CliConfig
  | [], cfg => .ok cfg
  | arg :: rest, cfg =>
    if (arg == "--minirust-tree-borrows") || (arg == "--tree-borrows") then
      parseArgs rest { cfg with treeBorrows := some {} }
    else if arg == "--minirust-tree-borrows-implicit-writes" then
      match cfg.treeBorrows with
      | some params =>
        parseArgs rest { cfg with treeBorrows := some { params with implicit_writes := true } }
      | none =>
        .error (.fatal "--minirust-tree-borrows must be set before --minirust-tree-borrows-implicit-writes")
    else if arg == "--tree-borrows-implicit-writes" then
      match cfg.treeBorrows with
      | some params =>
        parseArgs rest { cfg with treeBorrows := some { params with implicit_writes := true } }
      | none =>
        .error (.fatal "--tree-borrows must be set before --tree-borrows-implicit-writes")
    else if arg.startsWith "--minirust-" then
      .error (.fatal s!"Unknown argument {arg}!")
    else if let some s := arg.dropPrefix? "--seed=" then
      match s.toString.toNat? with
      | some n => parseArgs rest { cfg with seed := n }
      | none => .error (.arg s!"invalid --seed value: {s.toString}")
    else if let some r := arg.dropPrefix? "--runs=" then
      match r.toString.toNat? with
      | some n =>
        if n == 0 then .error (.arg "--runs must be at least 1")
        else parseArgs rest { cfg with runs := n }
      | none => .error (.arg s!"invalid --runs value: {r.toString}")
    else if let some m := arg.dropPrefix? "--max-steps=" then
      match m.toString.toNat? with
      | some n => parseArgs rest { cfg with maxSteps := n }
      | none => .error (.arg s!"invalid --max-steps value: {m.toString}")
    else if arg.startsWith "--" then
      .error (.arg s!"unknown flag: {arg}")
    else
      match cfg.filePath with
      | none => parseArgs rest { cfg with filePath := some arg }
      | some _ => .error (.fatal "Can not load JSON from more than one file!")

private def exitCodeForOutcome (seed : Nat) (outcome : RunOutcome) (showSeed : Bool) : IO UInt32 := do
  match outcome with
  | .Terminated .MachineStop =>
    return 0
  | .Terminated info =>
    if showSeed then
      IO.eprintln s!"(seed {seed})"
    match info.formatFatalError with
    | some msg => IO.eprintln msg
    | none => pure ()
    return 101
  | .SpecPanic msg =>
    IO.eprintln s!"internal spec panic{if showSeed then s!" (seed {seed})" else ""}: {msg}"
    return 102
  | .StuckPick msg =>
    IO.eprintln s!"interpreter pick/predict error{if showSeed then s!" (seed {seed})" else ""}: {msg}"
    return 102
  | .FuelExhausted =>
    IO.eprintln s!"interpreter fuel exhausted{if showSeed then s!" (seed {seed})" else ""}"
    return 102

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args {} with
    | .ok c => pure c
    | .error (.arg err) =>
      IO.eprintln s!"error: {err}"
      return 1
    | .error (.fatal err) =>
      IO.eprintln s!"fatal error: {err}"
      return 101

  let content ← match cfg.filePath with
    | some path => IO.FS.readFile path
    | none => do
      let stdin ← IO.getStdin
      stdin.readToEnd

  let j ← match Json.parse content with
    | .ok j => pure j
    | .error err =>
      IO.eprintln s!"error: failed to parse JSON: {err}"
      return 1

  let prog ← match fromJson? (α := Program) j with
    | .ok p => pure p
    | .error err =>
      IO.eprintln s!"error: failed to decode Program JSON: {err}"
      return 1

  let outStream ← IO.getStdout
  let errStream ← IO.getStderr
  let mut idx : Nat := 0
  while idx < cfg.runs do
    let s := cfg.seed + idx
    let res := match cfg.treeBorrows with
      | some params => runTreeBorrowsProgramPure X86_64 prog params s cfg.maxSteps
      | none => runBasicProgramPure X86_64 prog s cfg.maxSteps
    if idx == 0 then
      if !res.stdout.isEmpty then
        outStream.putStr res.stdout
      if !res.stderr.isEmpty then
        errStream.putStr res.stderr
      if res.outcome != .Terminated .MachineStop then
        return (← exitCodeForOutcome s res.outcome (cfg.runs > 1))
    else
      if res.outcome != .Terminated .MachineStop then
        if !res.stderr.isEmpty then
          errStream.putStr res.stderr
        return (← exitCodeForOutcome s res.outcome true)
    idx := idx + 1

  return 0
