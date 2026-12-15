import MiniRustSpec
import Tools.MiniRustJson

open Specr MiniRust
open Lean (Json toJson fromJson?)

def checkLayouts (prog : Program) : Except String Nat := do
  let mut count : Nat := 0
  for (fnName, fn) in prog.functions.entries do
    for (locName, ty) in fn.locals.entries do
      match runPanic (ty.layout X86_64), ty.layout? X86_64 with
      | .error msg, _ =>
        throw s!"fn {fnName.raw.raw} local {locName.raw.raw} layout panic: {msg}"
      | .ok lay, some lay? =>
        if lay != lay? then
          throw s!"fn {fnName.raw.raw} local {locName.raw.raw} layout mismatch between layout and layout?"
        count := count + 1
      | .ok _, none =>
        throw s!"fn {fnName.raw.raw} local {locName.raw.raw} layout? returned none"
  return count

def checkJsonInput (label : String) (text : String) : IO Bool := do
  match Json.parse text with
  | .error err =>
    IO.eprintln s!"FAIL {label}: Json.parse error: {err}"
    return false
  | .ok j =>
    match fromJson? (α := Program) j with
    | .error err =>
      IO.eprintln s!"FAIL {label}: fromJson? error: {err}"
      return false
    | .ok prog =>
      let j2 := toJson prog
      match fromJson? (α := Program) j2 with
      | .error err =>
        IO.eprintln s!"FAIL {label}: round-trip fromJson? error: {err}"
        return false
      | .ok prog2 =>
        if prog != prog2 then
          IO.eprintln s!"FAIL {label}: round-trip mismatch (prog != prog2)"
          return false
        match checkLayouts prog with
        | .error err =>
          IO.eprintln s!"FAIL {label}: {err}"
          return false
        | .ok layoutCount =>
          match prog.checkWf X86_64 with
          | .error msg =>
            IO.eprintln s!"FAIL {label}: checkWf ill-formed: {msg}"
            return false
          | .ok () =>
            IO.println s!"OK {label}: fns={prog.functions.len} globals={prog.globals.len} traits={prog.traits.len} vtables={prog.vtables.len} start={prog.start.raw.raw} layouts={layoutCount} wf=ok"
            return true

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    let stdin ← IO.getStdin
    let content ← stdin.readToEnd
    let ok ← checkJsonInput "<stdin>" content
    return if ok then 0 else 1
  else
    let mut allOk := true
    for path in args do
      let content ← IO.FS.readFile path
      let ok ← checkJsonInput path content
      if !ok then
        allOk := false
    return if allOk then 0 else 1
