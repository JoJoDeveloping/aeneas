import MiniRust.LLBC.Syntax
import MiniRust.LLBC.Json
import MiniRust.LLBC.Destructure
import MiniRust.LLBC.Oracle
import MiniRust.LLBC.Lower
import MiniRust.Poly.HasRepr
import MiniRust.Run

open Specr MiniRust MiniRust.Poly MiniRust.LLBC
open Lean (Json)

private partial def tyMentions (needle : MiniRust.Ty) (needlePi? : Option PointeeInfo)
    (hay : MiniRust.Ty) : Bool :=
  if hay == needle then true
  else match hay with
    | .Ptr (.Ref _ pi) | .Ptr (.Box pi) => needlePi? == some pi
    | .Tuple sf _ uf =>
      sf.any (fun p => tyMentions needle needlePi? p.2) ||
        (uf.map (tyMentions needle needlePi?) |>.getD false)
    | .Array e _ | .Slice e | .PatternedPrim e _ => tyMentions needle needlePi? e
    | .Union fs _ _ _ => fs.any (fun p => tyMentions needle needlePi? p.2)
    | .Enum vmap _ _ _ _ =>
      vmap.entries.any fun (_, v) => tyMentions needle needlePi? v.ty
    | _ => false

/-- Build an alternative `HasRepr`-valid `LayoutOracle` by padding top-level sized unpacked
    `repr(Rust)` structs (not referenced as a field, `&`-pointee, or type arg of another entry)
    with an extra `align` bytes of trailing padding, leaving `repr(C)` and `repr(transparent)`
    untouched. -/
private def padReprRustOracle (bundle : PolyBundle) : LayoutOracle :=
  let all := bundle.oracle.entries
  let entries := all.map fun e =>
    if e.pointeeOnly then e
    else
      let usedByOther := all.any fun other =>
        (other.declId != e.declId || other.typeArgs != e.typeArgs || other.constArgs != e.constArgs) &&
          (other.typeArgs.any (tyMentions e.monoTy e.pointeeInfo) ||
           tyMentions e.monoTy e.pointeeInfo other.monoTy)
      if usedByOther then e
      else match bundle.adts.find? (·.id == e.declId) with
        | some adt =>
          let isPlainRustStruct :=
            match adt.kind with
            | .Struct (_ :: _) =>
              !adt.isUnsafeCell && !adt.isBox && !adt.name.startsWith "Tuple" &&
              adt.repr.reprAlgo == .Rust && !adt.repr.transparent && adt.repr.alignModif.isNone
            | _ => false
          if !isPlainRustStruct then e
          else match e.monoTy, e.pointeeInfo with
            | .Tuple sf head none, some pi =>
              if head.«end».raw == 0 then e
              else
                let newEnd : Size := ⟨head.«end».raw + head.align.bytes.toNat⟩
                let newTy : MiniRust.Ty := .Tuple sf { head with «end» := newEnd } none
                let newPi : PointeeInfo := { pi with layout := .Sized newEnd head.align }
                { e with monoTy := newTy, pointeeInfo := some newPi }
            | _, _ => e
        | none => e
  { entries }

private def normalizeBucket (s : String) : String :=
  Id.run do
    let chars := s.toList
    let mut out : List Char := []
    let mut i : Nat := 0
    let arr := chars.toArray
    while i < arr.size do
      let c := arr[i]!
      if c == '`' then
        out := out ++ ['`', '<', 'i', 'd', '>', '`']
        i := i + 1
        while i < arr.size && arr[i]! != '`' do
          i := i + 1
        if i < arr.size then i := i + 1
      else if c == '#' && i + 1 < arr.size && arr[i + 1]!.isDigit then
        out := out ++ ['#', '<', 'n', '>']
        i := i + 1
        while i < arr.size && arr[i]!.isDigit do
          i := i + 1
      else
        out := out ++ [c]
        i := i + 1
    let res := String.ofList out
    if res.length > 160 then (res.take 160).toString ++ "..." else res

private def groupEventsJson (evs : Array AuditEvent) : Json :=
  Id.run do
    let mut tbl : Std.HashMap String (Nat × Nat × Array AuditEvent) := {}
    for ev in evs do
      let key := normalizeBucket ev.message
      let (cnt, lcnt, samples) := tbl.getD key (0, 0, #[])
      let samples' := if samples.size < 3 then samples.push ev else samples
      tbl := tbl.insert key (cnt + 1, lcnt + (if ev.isLocal then 1 else 0), samples')
    let sorted := tbl.toList.toArray.qsort fun a b => a.2.1 > b.2.1
    return Json.arr <| sorted.map fun (bucket, cnt, lcnt, samples) =>
      Json.mkObj [
        ("bucket", Json.str bucket),
        ("count", Json.num cnt),
        ("local_count", Json.num lcnt),
        ("samples", Json.arr <| samples.map fun s =>
          Json.mkObj [
            ("item", Json.str s.itemName),
            ("is_local", Json.bool s.isLocal),
            ("message", Json.str (if s.message.length > 300 then (s.message.take 300).toString ++ "..." else s.message))
          ])
      ]

private def groupMonoEventsJson (evs : Array MonoAuditEvent) : Json :=
  Id.run do
    let mut tbl : Std.HashMap String (Nat × Array MonoAuditEvent) := {}
    for ev in evs do
      let key := normalizeBucket ev.message
      let (cnt, samples) := tbl.getD key (0, #[])
      let samples' := if samples.size < 3 then samples.push ev else samples
      tbl := tbl.insert key (cnt + 1, samples')
    let sorted := tbl.toList.toArray.qsort fun a b => a.2.1 > b.2.1
    return Json.arr <| sorted.map fun (bucket, cnt, samples) =>
      Json.mkObj [
        ("bucket", Json.str bucket),
        ("count", Json.num cnt),
        ("samples", Json.arr <| samples.map fun s =>
          Json.mkObj [
            ("item", Json.str s.itemName),
            ("message", Json.str (if s.message.length > 300 then (s.message.take 300).toString ++ "..." else s.message))
          ])
      ]

private def groupStringsJson (xs : Array String) : Json :=
  Id.run do
    let mut tbl : Std.HashMap String Nat := {}
    for x in xs do
      let key := normalizeBucket x
      tbl := tbl.insert key (tbl.getD key 0 + 1)
    let sorted := tbl.toList.toArray.qsort fun a b => a.2 > b.2
    return Json.arr <| sorted.map fun (bucket, cnt) =>
      Json.mkObj [("bucket", Json.str bucket), ("count", Json.num cnt)]

private def countLocal (evs : Array AuditEvent) : Nat :=
  evs.foldl (fun acc e => if e.isLocal then acc + 1 else acc) 0

private def auditReportToJson (r : CrateAuditReport) : Json :=
  Json.mkObj [
    ("crate_name", Json.str r.crateName),
    ("target_triple", Json.str r.targetTriple),
    ("has_start_fn", Json.bool r.hasStartFn),
    ("layouts_only_ok", Json.bool r.layoutsOnlyOk),
    ("full_import_ok", Json.bool r.fullImportOk),
    ("type_decls", Json.mkObj [
      ("total", Json.num r.totalTypeDecls),
      ("local", Json.num r.localTypeDecls),
      ("adt_ok", Json.num r.adtOk),
      ("local_adt_ok", Json.num r.localAdtOk),
      ("adt_errors", Json.num r.adtErrors.size),
      ("adt_error_buckets", groupEventsJson r.adtErrors)
    ]),
    ("trait_decls", Json.num r.totalTraitDecls),
    ("trait_impls", Json.mkObj [
      ("total", Json.num r.totalTraitImpls),
      ("local", Json.num r.localTraitImpls),
      ("ok", Json.num r.traitImplOk),
      ("local_ok", Json.num r.localTraitImplOk),
      ("errors", Json.num r.traitImplErrors.size),
      ("error_buckets", groupEventsJson r.traitImplErrors)
    ]),
    ("globals", Json.mkObj [
      ("total", Json.num r.totalGlobalDecls),
      ("local", Json.num r.localGlobalDecls),
      ("ok", Json.num r.globalOk),
      ("local_ok", Json.num r.localGlobalOk),
      ("errors", Json.num r.globalErrors.size),
      ("error_buckets", groupEventsJson r.globalErrors)
    ]),
    ("functions", Json.mkObj [
      ("total", Json.num r.totalFunDecls),
      ("local", Json.num r.localFunDecls),
      ("bodyless", Json.num r.funBodyless),
      ("local_bodyless", Json.num r.localFunBodyless),
      ("synthesized", Json.num r.funSynthesized),
      ("local_synthesized", Json.num r.localFunSynthesized),
      ("ok", Json.num r.funOk),
      ("local_ok", Json.num r.localFunOk),
      ("ok_safe", Json.num r.funOkSafe),
      ("ok_unsafe", Json.num r.funOkUnsafe),
      ("ok_has_unsupported_local_ty", Json.num r.funOkHasUnsupportedLocalTy),
      ("local_ok_has_unsupported_local_ty", Json.num r.localFunOkHasUnsupportedLocalTy),
      ("errors", Json.num r.funErrors.size),
      ("local_errors", Json.num (countLocal r.funErrors)),
      ("error_buckets", groupEventsJson r.funErrors)
    ]),
    ("poly_tys", Json.mkObj [
      ("total", Json.num r.totalPolyTys),
      ("unsupported", Json.num r.unsupportedPolyTys.size),
      ("unsupported_buckets", groupStringsJson r.unsupportedPolyTys)
    ]),
    ("trait_refs", Json.mkObj [
      ("total", Json.num r.totalTraitRefs),
      ("unsupported", Json.num r.unsupportedTraitRefs.size),
      ("unsupported_buckets", groupStringsJson r.unsupportedTraitRefs)
    ]),
    ("oracle", Json.mkObj [
      ("candidate_instances", Json.num r.oracleStats.candidateInstances),
      ("local_candidate_instances", Json.num r.oracleStats.localCandidateInstances),
      ("entries", Json.num r.oracleEntryCount),
      ("synthesized_entries", Json.num r.synthesizedOracleEntries),
      ("full_entries", Json.num r.oracleStats.fullEntries),
      ("local_full_entries", Json.num r.oracleStats.localFullEntries),
      ("opaque_frontier_entries", Json.num r.oracleStats.opaqueFrontierEntries),
      ("local_opaque_frontier_entries", Json.num r.oracleStats.localOpaqueFrontierEntries),
      ("recursion_frontier_entries", Json.num r.oracleStats.recursionFrontierEntries),
      ("local_recursion_frontier_entries", Json.num r.oracleStats.localRecursionFrontierEntries),
      ("skipped_decls_no_layout", Json.num r.oracleStats.skippedTypeDeclsNoLayout),
      ("local_skipped_decls_no_layout", Json.num r.oracleStats.localSkippedTypeDeclsNoLayout),
      ("skipped_decls_alias_or_err", Json.num r.oracleStats.skippedTypeDeclsAliasOrErr),
      ("skipped_decls_box", Json.num r.oracleStats.skippedTypeDeclsBox),
      ("skipped_instances", Json.num r.oracleStats.skipped.size),
      ("local_skipped_instances", Json.num (countLocal r.oracleStats.skipped)),
      ("skipped_buckets", groupEventsJson r.oracleStats.skipped),
      ("build_errors", Json.num r.oracleStats.errors.size),
      ("local_build_errors", Json.num (countLocal r.oracleStats.errors)),
      ("build_error_buckets", groupEventsJson r.oracleStats.errors),
      ("conflict_error", match r.oracleConflictError with | some s => Json.str s | none => Json.null),
      ("has_repr_ok", Json.num r.hasReprOk),
      ("local_has_repr_ok", Json.num r.localHasReprOk),
      ("has_repr_frontier_ok", Json.num r.hasReprFrontierOk),
      ("local_has_repr_frontier_ok", Json.num r.localHasReprFrontierOk),
      ("has_repr_errors", Json.num r.hasReprErrors.size),
      ("local_has_repr_errors", Json.num (countLocal r.hasReprErrors)),
      ("has_repr_error_buckets", groupEventsJson r.hasReprErrors)
    ]),
    ("mono", Json.mkObj [
      ("roots_total", Json.num r.monoAudit.rootsTotal),
      ("roots_monomorphized", Json.num r.monoAudit.rootsMonomorphized),
      ("roots_wf_ok", Json.num r.monoAudit.rootsWfOk),
      ("roots_bodyless_callee", Json.num r.monoAudit.rootsBodylessCallee),
      ("roots_mono_err", Json.num r.monoAudit.rootsMonoErr),
      ("roots_wf_err", Json.num r.monoAudit.rootsWfErr),
      ("prog_functions", Json.num r.monoAudit.progFunctions),
      ("prog_globals", Json.num r.monoAudit.progGlobals),
      ("prog_vtables", Json.num r.monoAudit.progVtables),
      ("final_program_wf_ok", Json.bool r.monoAudit.finalProgramWfOk),
      ("final_program_wf_error", match r.monoAudit.finalProgramWfError with | some s => Json.str s | none => Json.null),
      ("mono_error_buckets", groupMonoEventsJson r.monoAudit.monoErrors),
      ("wf_error_buckets", groupMonoEventsJson r.monoAudit.wfErrors)
    ])
  ]

private def hasSubstr (hay needle : String) : Bool :=
  needle.isEmpty || (hay.splitOn needle).length > 1

private def selectTestCands (krate : Crate) (preferredTarget? : Option String)
    (rustTestsOnly : Bool) (filterOpt : Option String)
    (onlyNames? : Option (List String)) (maxTests : Nat)
    (shardOpt : Option (Nat × Nat)) : Except String (PolyBundle × Array PolyFunction) := do
  let (_, bundle, localFunIds) ← auditLlbcCrateWithBundle X86_64 krate preferredTarget? (runMonoAudit := false)
  let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let isUnitRet (pf : PolyFunction) : Bool :=
    match pf.locals.find? (fun p => p.1 == pf.ret) with
    | some (_, retPolyId) =>
      match resolvePolyTy? X86_64 bundle emptyEnv retPolyId with
      | .ok rty => rty == MiniRust.Poly.unitTy
      | .error _ => false
    | none => false
  let mut rustTestNames : Std.HashSet String := {}
  if rustTestsOnly then
    for gdOpt in krate.globalDecls do
      let some gd := gdOpt | continue
      if gd.itemMeta.isLocal then
        if let .Adt tref := gd.ty then
          if let some td := (krate.typeDecls[tref.id]?).join then
            if td.itemMeta.name.endsWith "::TestDescAndFn" then
              rustTestNames := rustTestNames.insert gd.itemMeta.name
  let mainName := s!"{krate.crateName}::main"
  let allCands := bundle.functions.filter fun pf =>
    localFunIds.contains pf.id && pf.numTypeVars == 0 && pf.numConstVars == 0 &&
    pf.numTraitClauses == 0 && pf.args.isEmpty && pf.name != mainName &&
    (!rustTestsOnly || rustTestNames.contains pf.name) &&
    (match filterOpt with | some sub => hasSubstr pf.name sub | none => true) &&
    isUnitRet pf
  let orderedCands : Array PolyFunction := match onlyNames? with
    | none => allCands
    | some onlyNames =>
      let byName : Std.HashMap String PolyFunction :=
        allCands.foldl (fun m pf => if m.contains pf.name then m else m.insert pf.name pf) {}
      (onlyNames.filterMap fun nm => byName[nm]?).toArray
  let cappedCands := if orderedCands.size > maxTests then orderedCands.extract 0 maxTests else orderedCands
  let cands := match shardOpt with
    | none => cappedCands
    | some (k, n) =>
      (cappedCands.toList.zipIdx.filterMap fun (p : PolyFunction × Nat) =>
        if p.2 % n == k then some p.1 else none).toArray
  return (bundle, cands)

private def runSingleTest (curBundle : PolyBundle) (treeBorrows fastMem : Bool)
    (maxSteps : Nat) (pf : PolyFunction) :
    PolyBundle × String × Nat × Nat × Option String :=
  let b : PolyBundle := { curBundle with startFn := some pf.id }
  let monoRes : Except String (Option PolyBundle × MiniRust.Program) :=
    match monomorphize? X86_64 b (fuel := 4000) with
    | .ok p => .ok (none, p)
    | .error err =>
      if hasSubstr err "LayoutOracle missing" then
        (monomorphize3Tier? X86_64 b (fuel := 4000)).map fun (b', p) => (some b', p)
      else
        .error err
  match monoRes with
  | .error err => (curBundle, "mono_err", 0, 0, some err)
  | .ok (b'?, prog) =>
    let nextBundle := match b'? with
      | some b' => { b' with startFn := none }
      | none => curBundle
    let monoFns := prog.functions.entries.length
    match prog.checkWf X86_64 with
    | .error msg => (nextBundle, "wf_err", 0, monoFns, some msg)
    | .ok () =>
      let res :=
        if treeBorrows then
          runTreeBorrowsProgramPure X86_64 prog (seed := 0) (maxSteps := maxSteps)
        else if fastMem then
          runFastBasicProgramPure X86_64 prog (seed := 0) (maxSteps := maxSteps)
        else
          runBasicProgramPure X86_64 prog (seed := 0) (maxSteps := maxSteps)
      let (status, detail?) : String × Option String := match res.outcome with
        | .Terminated .MachineStop => ("passed", none)
        | .Terminated .Abort => ("aborted", none)
        | .Terminated (.Ub msg) => ("ub", some msg)
        | .Terminated .MemoryLeak => ("memory_leak", none)
        | .Terminated .Deadlock => ("deadlock", none)
        | .Terminated (.IllFormed msg) => ("ill_formed_exec", some msg)
        | .FuelExhausted => ("fuel_exhausted", none)
        | .SpecPanic msg => ("spec_panic", some msg)
        | .StuckPick msg => ("stuck_pick", some msg)
      (nextBundle, status, res.steps, monoFns, detail?)

private def runTestsIO (krate : Crate) (preferredTarget? : Option String)
    (treeBorrows fastMem rustTestsOnly streamMode : Bool) (filterOpt : Option String)
    (onlyNames? : Option (List String)) (maxTests maxSteps : Nat)
    (shardOpt : Option (Nat × Nat)) : IO (Except String Unit) := do
  let (bundle, cands) ← match selectTestCands krate preferredTarget? rustTestsOnly filterOpt onlyNames? maxTests shardOpt with
    | .ok r => pure r
    | .error err => return .error err
  let mut curBundle := bundle
  let mut passed : Nat := 0
  let mut aborted : Nat := 0
  let mut ub : Nat := 0
  let mut memoryLeak : Nat := 0
  let mut fuelExhausted : Nat := 0
  let mut monoErr : Nat := 0
  let mut wfErr : Nat := 0
  let mut otherErr : Nat := 0
  let mut totalSteps : Nat := 0
  let mut results : Array Json := #[]
  let mkResultFields (name status : String) (steps monoFns : Nat) (detail? : Option String) :
      List (String × Json) :=
    let base : List (String × Json) := [
      ("name", Json.str name),
      ("status", Json.str status),
      ("steps", Json.num steps),
      ("mono_fns", Json.num monoFns)
    ]
    match detail? with
    | some d => base ++ [("detail", Json.str d)]
    | none => base
  let stdout ← IO.getStdout
  for pf in cands do
    let t0 ← if streamMode then IO.monoMsNow else pure 0
    let (nextBundle, status, steps, monoFns, detail?) :=
      runSingleTest curBundle treeBorrows fastMem maxSteps pf
    curBundle := nextBundle
    let fields := mkResultFields pf.name status steps monoFns detail?
    let baseObj := Json.mkObj fields
    if streamMode then
      -- Force evaluation of baseObj before reading end timestamp.
      if baseObj.compress.isEmpty then
        return .error "unexpected empty JSON"
      let t1 ← IO.monoMsNow
      let streamObj := Json.mkObj (fields ++ [("elapsed_ms", Json.num (t1 - t0))])
      stdout.putStrLn streamObj.compress
      stdout.flush
    else
      totalSteps := totalSteps + steps
      match status with
      | "passed" => passed := passed + 1
      | "aborted" => aborted := aborted + 1
      | "ub" => ub := ub + 1
      | "memory_leak" => memoryLeak := memoryLeak + 1
      | "fuel_exhausted" => fuelExhausted := fuelExhausted + 1
      | "mono_err" => monoErr := monoErr + 1
      | "wf_err" => wfErr := wfErr + 1
      | _ => otherErr := otherErr + 1
      results := results.push baseObj
  if !streamMode then
    let outJson := Json.mkObj [
      ("crate_name", Json.str krate.crateName),
      ("candidates", Json.num cands.size),
      ("passed", Json.num passed),
      ("aborted", Json.num aborted),
      ("ub", Json.num ub),
      ("memory_leak", Json.num memoryLeak),
      ("fuel_exhausted", Json.num fuelExhausted),
      ("mono_err", Json.num monoErr),
      ("wf_err", Json.num wfErr),
      ("other_err", Json.num otherErr),
      ("total_steps", Json.num totalSteps),
      ("memory_model", Json.str (if treeBorrows then "tree_borrows" else if fastMem then "fast_basic" else "basic")),
      ("results", Json.arr results)
    ]
    IO.println outJson.compress
  return .ok ()

def main (args : List String) : IO UInt32 := do
  let mut runExec := false
  let mut treeBorrows := false
  let mut fastMem := false
  let mut altLayout := false
  let mut dropRustcLayouts := false
  let mut layoutsOnly := false
  let mut statsMode := false
  let mut runTests := false
  let mut rustTestsOnly := false
  let mut streamMode := false
  let mut filterOpt : Option String := none
  let mut onlyFileOpt : Option String := none
  let mut maxTests : Nat := 500
  let mut maxSteps : Nat := 200000
  let mut shardOpt : Option (Nat × Nat) := none
  let mut pathOpt : Option String := none
  let argArr := args.toArray
  let mut i : Nat := 0
  while i < argArr.size do
    let arg := argArr[i]!
    if arg == "--run" then
      runExec := true
    else if arg == "--tree-borrows" then
      treeBorrows := true
    else if arg == "--fast-mem" then
      fastMem := true
    else if arg == "--alt-repr-rust" then
      altLayout := true
    else if arg == "--drop-rustc-layouts" then
      dropRustcLayouts := true
    else if arg == "--check-layouts-only" then
      layoutsOnly := true
    else if arg == "--stats" then
      statsMode := true
    else if arg == "--run-tests" then
      runTests := true
    else if arg == "--rust-tests" then
      rustTestsOnly := true
    else if arg == "--stream" then
      streamMode := true
    else if arg == "--only-file" then
      if i + 1 < argArr.size then
        i := i + 1
        onlyFileOpt := some argArr[i]!
      else
        IO.eprintln "--only-file requires an argument"
        return 1
    else if arg == "--filter" then
      if i + 1 < argArr.size then
        i := i + 1
        filterOpt := some argArr[i]!
      else
        IO.eprintln "--filter requires an argument"
        return 1
    else if arg == "--max-tests" then
      if i + 1 < argArr.size then
        i := i + 1
        match argArr[i]!.toNat? with
        | some n => maxTests := n
        | none =>
          IO.eprintln s!"--max-tests expects a natural number, got: {argArr[i]!}"
          return 1
      else
        IO.eprintln "--max-tests requires an argument"
        return 1
    else if arg == "--max-steps" then
      if i + 1 < argArr.size then
        i := i + 1
        match argArr[i]!.toNat? with
        | some n => maxSteps := n
        | none =>
          IO.eprintln s!"--max-steps expects a natural number, got: {argArr[i]!}"
          return 1
      else
        IO.eprintln "--max-steps requires an argument"
        return 1
    else if arg == "--shard" then
      if i + 1 < argArr.size then
        i := i + 1
        match argArr[i]!.splitOn "/" with
        | [ks, ns] =>
          match ks.toNat?, ns.toNat? with
          | some k, some n =>
            if n == 0 || k >= n then
              IO.eprintln s!"--shard requires 0 <= k < n, got: {argArr[i]!}"
              return 1
            shardOpt := some (k, n)
          | _, _ =>
            IO.eprintln s!"--shard expects <k>/<n>, got: {argArr[i]!}"
            return 1
        | _ =>
          IO.eprintln s!"--shard expects <k>/<n>, got: {argArr[i]!}"
          return 1
      else
        IO.eprintln "--shard requires an argument"
        return 1
    else if pathOpt.isNone then
      pathOpt := some arg
    else
      IO.eprintln s!"unexpected argument: {arg}"
      return 1
    i := i + 1
  let some path := pathOpt
    | do
      IO.eprintln "usage: llbc-json-test [--run] [--tree-borrows] [--fast-mem] [--alt-repr-rust] [--drop-rustc-layouts] [--check-layouts-only] [--stats] [--run-tests] [--rust-tests] [--stream] [--only-file <path>] [--filter <substr>] [--max-tests <N>] [--max-steps <N>] [--shard <k>/<n>] <crate.llbc>"
      return 1
  let text ← IO.FS.readFile path
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error err =>
      IO.eprintln s!"Json.parse error: {err}"
      return 1
  let krate ← match parseLlbcJson j with
    | .ok k => pure k
    | .error err =>
      IO.eprintln s!"parseLlbcJson error: {err}"
      return 1
  let preferredTarget? : Option String :=
    (krate.targets.find? fun t => t.triple.startsWith "x86_64").map (·.triple)
    <|> (krate.targets.find? fun t => t.ptrSize == 8).map (·.triple)
  if runTests then
    let onlyNames? ← match onlyFileOpt with
      | none => pure none
      | some onlyPath =>
        let onlyText ← IO.FS.readFile onlyPath
        let lines := (onlyText.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != "")
        pure (some lines)
    match ← runTestsIO krate preferredTarget? treeBorrows fastMem rustTestsOnly streamMode filterOpt onlyNames? maxTests maxSteps shardOpt with
    | .ok () => return 0
    | .error err =>
      IO.eprintln s!"runTests error: {err}"
      return 1
  if statsMode then
    match auditLlbcCrate X86_64 krate preferredTarget? with
    | .ok report =>
      IO.println (auditReportToJson report).compress
      return 0
    | .error err =>
      IO.eprintln s!"auditLlbcCrate error: {err}"
      return 1
  -- Import gate: verifies every rustc-fixed layout against ReprOptions / HasRepr during import.
  let importedBundle ← match
      (if layoutsOnly then verifyCrateLayoutsOnly? X86_64 krate preferredTarget?
       else importLlbc? X86_64 krate preferredTarget?) with
    | .ok b => pure b
    | .error err =>
      IO.eprintln s!"importLlbc? error: {err}"
      return 1
  if layoutsOnly || (importedBundle.startFn.isNone && !runExec) then
    let frontierCount := importedBundle.oracle.entries.foldl (fun acc e => if e.pointeeOnly then acc + 1 else acc) 0
    let tag := if layoutsOnly then "layouts-only" else "import-only (no main)"
    IO.println s!"OK {path} [{tag}]: oracle={importedBundle.oracle.entries.length} (rustc={importedBundle.oracle.entries.length}, frontier={frontierCount}) oracle_wf=ok"
    return 0
  let rustcCount := if dropRustcLayouts then 0 else importedBundle.oracle.entries.length
  let (bundle, monoProg) ←
    if dropRustcLayouts then
      let clientOracle := if altLayout then padReprRustOracle importedBundle else { entries := [] }
      match monomorphizeLlbcWithOracle? X86_64 krate { entries := [] } clientOracle preferredTarget? with
      | .ok bp => pure bp
      | .error err =>
        IO.eprintln s!"monomorphizeLlbcWithOracle? error: {err}"
        return 1
    else if altLayout then
      let altOracle := padReprRustOracle importedBundle
      match monomorphize3Tier? X86_64 { importedBundle with oracle := altOracle } with
      | .ok bp => pure bp
      | .error err =>
        IO.eprintln s!"monomorphize3Tier? error: {err}"
        return 1
    else
      match monomorphize3Tier? X86_64 importedBundle with
      | .ok bp => pure bp
      | .error err =>
        IO.eprintln s!"monomorphize3Tier? error: {err}"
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
    let frontierCount := bundle.oracle.entries.foldl (fun acc e => if e.pointeeOnly then acc + 1 else acc) 0
    let synthCount := bundle.oracle.entries.length - rustcCount
    let safeCount := bundle.functions.foldl (fun acc f => if f.safety == .Safe then acc + 1 else acc) 0
    let unsafeCount := bundle.functions.foldl (fun acc f => if f.safety == .Unsafe then acc + 1 else acc) 0
    let mode :=
      if dropRustcLayouts && altLayout then "no-rustc+client-alt"
      else if dropRustcLayouts then "no-rustc (tier2+tier3)"
      else if altLayout then "alt-repr-rust"
      else "rustc-oracle"
    IO.println s!"OK {path} [{mode}]: poly_fns={bundle.functions.size} (safe={safeCount}, unsafe={unsafeCount}) oracle={bundle.oracle.entries.length} (rustc={rustcCount}, computed={synthCount}, frontier={frontierCount}) mono_fns={monoProg.functions.len} wf=ok oracle_wf=ok"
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
