import MiniRustSpec.Lang.Machine
import MiniRustSpec.Mem.Basic
import MiniRustSpec.Mem.TreeBorrows
import MiniRust.FastMem

namespace MiniRust

open Specr

/-- Outcome of executing a MiniRust program via the executable interpreter. -/
inductive RunOutcome where
  | Terminated (info : TerminationInfo)
  | SpecPanic (msg : String)
  | StuckPick (msg : String)
  | FuelExhausted
  deriving Repr, BEq

/-- Full execution result returned by `runProgramPure` / `runBasicProgramIO`. -/
structure RunResult where
  outcome : RunOutcome
  stdout : String
  stderr : String
  steps : Nat
  deriving Repr, BEq

namespace TerminationInfo

/-- Render `TerminationInfo` matching `minirust/tooling/miniutil/src/cli.rs`. -/
def formatFatalError : TerminationInfo → Option String
  | .MachineStop => none
  | .Ub err => some s!"fatal error: UB: {err}"
  | .Abort => some "fatal error: program aborted"
  | .Deadlock => some "fatal error: program dead-locked"
  | .MemoryLeak => some "fatal error: program leaked memory"
  | .IllFormed err =>
    some s!"fatal error: program not well-formed (this is a bug in minimize):\n    {err}"

end TerminationInfo

def checkCandidate {α : Type} (v : α) (pred : α → Bool) :
    Option { x : α // pred x = true } :=
  if h : pred v = true then some ⟨v, h⟩ else none

def divCeilNat (a d : Nat) : Nat :=
  (a + d - 1) / d

def tryRandomSample (attempts : Nat) (g : StdGen)
    (d : IntDistribution) (pred : Int → Bool) :
    Except String (Option { x : Int // pred x = true } × StdGen) := do
  match attempts with
  | 0 => return (none, g)
  | n + 1 =>
    let (v, g') ← d.sample g
    match checkCandidate v pred with
    | some res => return (some res, g')
    | none => tryRandomSample n g' d pred

def scanSmallInts (cur remaining : Nat) (pred : Int → Bool) :
    Option { x : Int // pred x = true } :=
  match remaining with
  | 0 => none
  | n + 1 =>
    match checkCandidate (Int.ofNat cur) pred with
    | some res => some res
    | none => scanSmallInts (cur + 1) n pred

/-- Sample an integer satisfying `pred` from `distrOpt` using Lean's pure `StdGen`. -/
def samplePickInt (g : StdGen) (distrOpt : Option IntDistribution) (pred : Int → Bool) :
    Except String ({ x : Int // pred x = true } × StdGen) := do
  match distrOpt with
  | some d =>
    let (res1, g1) ← tryRandomSample 64 g d pred
    if let some hit := res1 then
      return (hit, g1)
    if d.start ≥ 0 && d.divisor > 0 && d.«end» > d.start then
      let divNat := d.divisor.toNat
      let lo := divCeilNat d.start.toNat divNat
      let hi := divCeilNat d.«end».toNat divNat
      if lo < hi && hi - lo ≤ 1024 then
        let candidates : List { x : Int // pred x = true } :=
          (List.range (hi - lo)).filterMap fun idx =>
            checkCandidate (Int.ofNat ((lo + idx) * divNat)) pred
        match candidates with
        | [] =>
          throw "samplePickInt: no candidate in finite distribution satisfies predicate"
        | c :: cs =>
          let nonEmpty := c :: cs
          let (idx, g2) := randNat g1 0 (nonEmpty.length - 1)
          let picked := nonEmpty[idx % nonEmpty.length]'(Nat.mod_lt idx (Nat.zero_lt_succ _))
          return (picked, g2)
    let (res2, g2) ← tryRandomSample 192 g1 d pred
    match res2 with
    | some hit => return (hit, g2)
    | none => throw "samplePickInt: failed to find value satisfying pick predicate"
  | none =>
    match scanSmallInts 0 256 pred with
    | some hit => return (hit, g)
    | none => throw "samplePickInt: failed to find integer satisfying unguided predicate"

/-- Resolve a provenance choice (`predict` / `pick` over `Option Prov`) against exposed candidates. -/
def choosePredictOptProv {Prov : Type} (exposedCandidates : List Prov)
    (pred : Option Prov → Bool) : Except String { x : Option Prov // pred x = true } :=
  match exposedCandidates with
  | [] =>
    match checkCandidate none pred with
    | some res => .ok res
    | none => .error "choosePredictOptProv: no valid provenance satisfies predict predicate"
  | p :: rest =>
    match checkCandidate (some p) pred with
    | some res => .ok res
    | none => choosePredictOptProv rest pred

def interpSpecTree {Prov α : Type}
    (exposedCandidates : List Prov)
    (g : StdGen) (outAcc errAcc : String) :
    SpecTree Prov (Except TerminationInfo α) →
    Except RunOutcome (Except TerminationInfo α × StdGen × String × String)
  | .ret r => .ok (r, g, outAcc, errAcc)
  | .vis (.panic msg) _ => .error (.SpecPanic msg)
  | .vis (.write stream text) k =>
    let (outAcc', errAcc') := match stream with
      | .Stdout => (outAcc ++ text, errAcc)
      | .Stderr => (outAcc, errAcc ++ text)
    interpSpecTree exposedCandidates g outAcc' errAcc' (k ())
  | .vis (.pick .int distrOpt pred) k =>
    match samplePickInt g distrOpt pred with
    | .ok (choice, g') => interpSpecTree exposedCandidates g' outAcc errAcc (k choice)
    | .error msg => .error (.StuckPick msg)
  | .vis (.pick .optProv _ pred) k =>
    match choosePredictOptProv exposedCandidates pred with
    | .ok choice => interpSpecTree exposedCandidates g outAcc errAcc (k choice)
    | .error msg => .error (.StuckPick msg)
  | .vis (.predict .int pred) k =>
    match samplePickInt g none pred with
    | .ok (choice, g') => interpSpecTree exposedCandidates g' outAcc errAcc (k choice)
    | .error msg => .error (.StuckPick msg)
  | .vis (.predict .optProv pred) k =>
    match choosePredictOptProv exposedCandidates pred with
    | .ok choice => interpSpecTree exposedCandidates g outAcc errAcc (k choice)
    | .error msg => .error (.StuckPick msg)

def runLoop {M : Type} [inst : Memory M]
    (getExposed : Machine M → List inst.Provenance)
    (fuel stepsDone : Nat) (g : StdGen) (outAcc errAcc : String)
    (m : Machine M) : RunResult :=
  match fuel with
  | 0 =>
    { outcome := .FuelExhausted, stdout := outAcc, stderr := errAcc, steps := stepsDone }
  | n + 1 =>
    match interpSpecTree (getExposed m) g outAcc errAcc (m.step).run with
    | .error outcome =>
      { outcome := outcome, stdout := outAcc, stderr := errAcc, steps := stepsDone }
    | .ok (.error info, _, outAcc', errAcc') =>
      { outcome := .Terminated info, stdout := outAcc', stderr := errAcc', steps := stepsDone + 1 }
    | .ok (.ok m', g', outAcc', errAcc') =>
      runLoop getExposed n (stepsDone + 1) g' outAcc' errAcc' m'

/-- Execute a `Program` purely from `Machine.new` up to `maxSteps` steps using PRNG `seed`. -/
def runProgramPure (M : Type) [inst : Memory M] (prog : Program) (params : inst.Params)
    (getExposed : Machine M → List inst.Provenance := fun _ => [])
    (seed : Nat := 0) (maxSteps : Nat := 2000000) : RunResult :=
  let g0 := mkStdGen seed
  match interpSpecTree [] g0 "" "" (Machine.new M prog params .Stdout .Stderr).run with
  | .error outcome =>
    { outcome := outcome, stdout := "", stderr := "", steps := 0 }
  | .ok (.error info, _, outAcc, errAcc) =>
    { outcome := .Terminated info, stdout := outAcc, stderr := errAcc, steps := 0 }
  | .ok (.ok m0, g1, outAcc, errAcc) =>
    runLoop getExposed maxSteps 0 g1 outAcc errAcc m0

/-- Convenience wrapper running `Program` on `BasicMem T` with exposed provenance hints. -/
def runBasicProgramPure (T : Type) [Target T] (prog : Program)
    (seed : Nat := 0) (maxSteps : Nat := 2000000) : RunResult :=
  runProgramPure (BasicMem T) prog () (fun m => m.intptrcast.exposed.elements) seed maxSteps

/-- Convenience wrapper running `Program` on `FastBasicMem T` with exposed provenance hints. -/
def runFastBasicProgramPure (T : Type) [Target T] (prog : Program)
    (seed : Nat := 0) (maxSteps : Nat := 2000000) : RunResult :=
  runProgramPure (FastBasicMem T) prog () (fun m => m.intptrcast.exposed.elements) seed maxSteps

/-- Execute a `Program` on `TreeBorrowsMemory T` purely using PRNG `seed`. -/
def runTreeBorrowsProgramPure (T : Type) [Target T] (prog : Program)
    (params : TreeBorrowsParams := {}) (seed : Nat := 0) (maxSteps : Nat := 2000000) :
    RunResult :=
  runProgramPure (TreeBorrowsMemory T) prog params (fun m => m.intptrcast.exposed.elements) seed maxSteps

private def interpSpecTreeIO {Prov α : Type}
    (exposedCandidates : List Prov) (streamLive : Bool)
    (g : StdGen) (outAcc errAcc : String) :
    SpecTree Prov (Except TerminationInfo α) →
    IO (Except RunOutcome (Except TerminationInfo α × StdGen × String × String))
  | .ret r => return .ok (r, g, outAcc, errAcc)
  | .vis (.panic msg) _ => return .error (.SpecPanic msg)
  | .vis (.write stream text) k => do
    if streamLive then
      match stream with
      | .Stdout => (← IO.getStdout).putStr text
      | .Stderr => (← IO.getStderr).putStr text
    let (outAcc', errAcc') := match stream with
      | .Stdout => (outAcc ++ text, errAcc)
      | .Stderr => (outAcc, errAcc ++ text)
    interpSpecTreeIO exposedCandidates streamLive g outAcc' errAcc' (k ())
  | .vis (.pick .int distrOpt pred) k =>
    match samplePickInt g distrOpt pred with
    | .ok (choice, g') => interpSpecTreeIO exposedCandidates streamLive g' outAcc errAcc (k choice)
    | .error msg => return .error (.StuckPick msg)
  | .vis (.pick .optProv _ pred) k =>
    match choosePredictOptProv exposedCandidates pred with
    | .ok choice => interpSpecTreeIO exposedCandidates streamLive g outAcc errAcc (k choice)
    | .error msg => return .error (.StuckPick msg)
  | .vis (.predict .int pred) k =>
    match samplePickInt g none pred with
    | .ok (choice, g') => interpSpecTreeIO exposedCandidates streamLive g' outAcc errAcc (k choice)
    | .error msg => return .error (.StuckPick msg)
  | .vis (.predict .optProv pred) k =>
    match choosePredictOptProv exposedCandidates pred with
    | .ok choice => interpSpecTreeIO exposedCandidates streamLive g outAcc errAcc (k choice)
    | .error msg => return .error (.StuckPick msg)

private def runLoopIO {M : Type} [inst : Memory M]
    (getExposed : Machine M → List inst.Provenance) (streamLive : Bool)
    (fuel stepsDone : Nat) (g : StdGen) (outAcc errAcc : String)
    (m : Machine M) : IO RunResult := do
  match fuel with
  | 0 =>
    return { outcome := .FuelExhausted, stdout := outAcc, stderr := errAcc, steps := stepsDone }
  | n + 1 =>
    match ← interpSpecTreeIO (getExposed m) streamLive g outAcc errAcc (m.step).run with
    | .error outcome =>
      return { outcome := outcome, stdout := outAcc, stderr := errAcc, steps := stepsDone }
    | .ok (.error info, _, outAcc', errAcc') =>
      return { outcome := .Terminated info, stdout := outAcc', stderr := errAcc', steps := stepsDone + 1 }
    | .ok (.ok m', g', outAcc', errAcc') =>
      runLoopIO getExposed streamLive n (stepsDone + 1) g' outAcc' errAcc' m'

/-- Execute a `Program` on `BasicMem T` in `IO`, optionally streaming stdout/stderr live. -/
def runBasicProgramIO (T : Type) [Target T] (prog : Program)
    (seed : Nat := 0) (streamLive : Bool := true) (maxSteps : Nat := 2000000) : IO RunResult := do
  let g0 := mkStdGen seed
  match ← interpSpecTreeIO [] streamLive g0 "" "" (Machine.new (BasicMem T) prog () .Stdout .Stderr).run with
  | .error outcome =>
    return { outcome := outcome, stdout := "", stderr := "", steps := 0 }
  | .ok (.error info, _, outAcc, errAcc) =>
    return { outcome := .Terminated info, stdout := outAcc, stderr := errAcc, steps := 0 }
  | .ok (.ok m0, g1, outAcc, errAcc) =>
    runLoopIO (fun m => m.intptrcast.exposed.elements) streamLive maxSteps 0 g1 outAcc errAcc m0

/-- Execute a `Program` on `TreeBorrowsMemory T` in `IO`, optionally streaming stdout/stderr live. -/
def runTreeBorrowsProgramIO (T : Type) [Target T] (prog : Program)
    (params : TreeBorrowsParams := {}) (seed : Nat := 0) (streamLive : Bool := true)
    (maxSteps : Nat := 2000000) : IO RunResult := do
  let g0 := mkStdGen seed
  match ← interpSpecTreeIO [] streamLive g0 "" ""
      (Machine.new (TreeBorrowsMemory T) prog params .Stdout .Stderr).run with
  | .error outcome =>
    return { outcome := outcome, stdout := "", stderr := "", steps := 0 }
  | .ok (.error info, _, outAcc, errAcc) =>
    return { outcome := .Terminated info, stdout := outAcc, stderr := errAcc, steps := 0 }
  | .ok (.ok m0, g1, outAcc, errAcc) =>
    runLoopIO (fun m => m.intptrcast.exposed.elements) streamLive maxSteps 0 g1 outAcc errAcc m0

end MiniRust
