import LLBC.Syntax
import LLBC.Import.Json
import LLBC.Import.Destructure
import LLBC.Import.Oracle
import LLBC.Import.Lower
import PolyMiniRust.HasRepr
import Tools.Monomorphize
import Tools.LayoutCompute
import Tools.CorpusAudit
import Proofs.MiniRust.Run

open Specr MiniRust MiniRust.Poly MiniRust.LLBC
open Lean (Json)

mutual
  private partial def tyStrictlyContains (needle : MiniRust.Ty) (needlePi? : Option PointeeInfo)
      (hay : MiniRust.Ty) : Bool :=
    match hay with
    | .Ptr (.Ref _ pi) | .Ptr (.Box pi) => needlePi? == some pi
    | .Tuple sf _ uf =>
      sf.any (fun p => tyMentions needle needlePi? p.2) ||
        (uf.map (tyMentions needle needlePi?) |>.getD false)
    | .Array e _ | .Slice e | .PatternedPrim e _ => tyMentions needle needlePi? e
    | .Union fs _ _ _ => fs.any (fun p => tyMentions needle needlePi? p.2)
    | .Enum vmap _ _ _ _ =>
      vmap.entries.any fun (_, v) => tyMentions needle needlePi? v.ty
    | _ => false

  private partial def tyMentions (needle : MiniRust.Ty) (needlePi? : Option PointeeInfo)
      (hay : MiniRust.Ty) : Bool :=
    hay == needle || tyStrictlyContains needle needlePi? hay
end

mutual
  private def polyConstRefs : PolyConst → List PolyTyId × List TraitRefId
    | .SizeOf ty | .AlignOf ty | .TypeId ty | .OffsetOf ty _ _ => ([ty], [])
    | .FnPtr _ ts cs trs | .VTablePtr _ _ ts cs trs =>
      let (cts, ctrs) := polyConstListRefs cs
      (ts ++ cts, trs ++ ctrs)
    | .TraitFnPtr tr _ ts cs trs selfTy? =>
      let (cts, ctrs) := polyConstListRefs cs
      let selfs := match selfTy? with | some s => [s] | none => []
      (selfs ++ ts ++ cts, tr :: trs ++ ctrs)
    | .GlobalRef _ ts cs =>
      let (cts, ctrs) := polyConstListRefs cs
      (ts ++ cts, ctrs)
    | .TraitVTablePtr tr _ | .TraitConst tr _ => ([], [tr])
    | _ => ([], [])

  private def polyConstListRefs : List PolyConst → List PolyTyId × List TraitRefId
    | [] => ([], [])
    | c :: rest =>
      let (ts1, trs1) := polyConstRefs c
      let (ts2, trs2) := polyConstListRefs rest
      (ts1 ++ ts2, trs1 ++ trs2)
end

private structure RefWalkState where
  referenced : Std.HashSet Nat := {}
  visitedTy : Std.HashSet PolyTyId := {}
  tyStack : List PolyTyId := []
  visitedTr : Std.HashSet TraitRefId := {}
  trStack : List TraitRefId := []
  visitedImpl : Std.HashSet Nat := {}
  implStack : List Nat := []

/-- Syntactically collect every ADT `declId` referenced inside any ADT declaration's fields/alias
    body, inside any `.Adt`'s generic arguments (`typeArgs`, `constArgs`, `traitRefs`) anywhere
    in `bundle.polyTypes`, or inside any concrete `OracleEntry`'s generic trait/type arguments
    (`traitRefs`, `resolvedTraitArgs`, and nominal/`dyn` type-arg keys). Top-level `.Adt declId`
    occurrences in `bundle.polyTypes` and each `OracleEntry`'s own `declId` are NOT inserted, so
    standalone `#[repr(Rust)]` structs remain eligible for `--alt-repr-rust` padding while compound
    non-ADT pointees (`&[Self]`, `&[Inner; 2]`, `Box<[Inner]>`, `Option<&[Node]>`, mutual reference
    cycles, trait-projected fields including impls supplied only via generic helpers, etc.) are
    always caught (`R28-M1`, `R29-M2`). -/
private def collectReferencedAdts (bundle : PolyBundle) : Std.HashSet Nat :=
  let implMap : Std.HashMap Nat PolyTraitImpl :=
    bundle.traitImpls.foldl (fun m timpl => m.insert timpl.id timpl) {}
  let pushTy (id : PolyTyId) : StateM RefWalkState Unit := do
    if id < bundle.polyTypes.size then
      let st ← get
      if !st.visitedTy.contains id then
        set { st with visitedTy := st.visitedTy.insert id, tyStack := id :: st.tyStack }
  let pushTr (id : TraitRefId) : StateM RefWalkState Unit := do
    if id < bundle.traitRefs.size then
      let st ← get
      if !st.visitedTr.contains id then
        set { st with visitedTr := st.visitedTr.insert id, trStack := id :: st.trStack }
  let pushImpl (implId : Nat) : StateM RefWalkState Unit := do
    if implMap.contains implId then
      let st ← get
      if !st.visitedImpl.contains implId then
        set { st with visitedImpl := st.visitedImpl.insert implId, implStack := implId :: st.implStack }
  let pushConsts (cs : List PolyConst) : StateM RefWalkState Unit := do
    let (cts, ctrs) := polyConstListRefs cs
    for t in cts do pushTy t
    for tr in ctrs do pushTr tr
  let rec walkNominalKey (fuel : Nat) (k : NominalTyKey) : StateM RefWalkState Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      match k with
      | .adt declId tyArgs _ =>
        modify fun s => { s with referenced := s.referenced.insert declId }
        for t in tyArgs do walkNominalKey fuel t
      | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p | .array p _ | .slice p
      | .pattern p _ | .ptrMetadata p =>
        walkNominalKey fuel p
      | .box p a? =>
        walkNominalKey fuel p
        if let some a := a? then walkNominalKey fuel a
      | .fnDef (.fun _ ts _) | .fnDef (.builtin _ ts _) =>
        for t in ts do walkNominalKey fuel t
      | .fnDef (.trait _ _ sk? ts _) =>
        if let some sk := sk? then walkNominalKey fuel sk
        for t in ts do walkNominalKey fuel t
      | .fnPtr _ ins out? _ =>
        for t in ins do walkNominalKey fuel t
        if let some o := out? then walkNominalKey fuel o
      | .dynTrait _ _ _ _ _ _ assocs ata =>
        for (_, _, _, v?) in assocs do
          if let some v := v? then walkNominalKey fuel v
        for ak? in ata do
          if let some (ts, _) := ak? then
            for t in ts do walkNominalKey fuel t
      | _ => pure ()
  let rec walkTraitArgKey (fuel : Nat) (tk : TraitArgKey) : StateM RefWalkState Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      match tk with
      | .impl implId tyArgs _ trs =>
        pushImpl implId
        for t in tyArgs do walkNominalKey fuel t
        for tr? in trs do
          if let some tr := tr? then walkTraitArgKey fuel tr
      | .builtin _ assocs =>
        for (_, t) in assocs do walkNominalKey fuel t
      | .dyn _ _ nsa? =>
        if let some (ts, _) := nsa? then
          for t in ts do walkNominalKey fuel t
  let run : StateM RefWalkState (Std.HashSet Nat) := do
    -- Seed (a): every field of every ADT in `bundle.adts` (including aliases).
    for adt in bundle.adts do
      match adt.kind with
      | .Struct fs | .Union fs =>
        for f in fs do pushTy f
      | .Enum vs =>
        for (_, _, fs) in vs do
          for f in fs do pushTy f
      | .Alias inner => pushTy inner
      | .Opaque => pure ()
    -- Seed (b): every generic argument of every `.Adt` in `bundle.polyTypes`
    -- (without inserting the outer `.Adt`'s own `declId`).
    for pdef in bundle.polyTypes do
      if let .Adt _ tArgs cArgs trArgs := pdef then
        for t in tArgs do pushTy t
        pushConsts cArgs
        for tr in trArgs do pushTr tr
    -- Seed (c): every trait ref and resolved generic argument on each oracle entry
    -- (without inserting `e.declId` itself), catching impls/args supplied only in generic
    -- helpers (`R29-M2`).
    for e in bundle.oracle.entries do
      for tr in e.traitRefs do pushTr tr
      for nk in e.typeArgKeys do walkNominalKey 64 nk
      for tk? in e.traitArgKeys do
        if let some tk := tk? then walkTraitArgKey 64 tk
    -- Bounded DFS over all reachable `PolyTyId`s, `TraitRefId`s, and `PolyTraitImpl` IDs
    -- (each ID is pushed at most once).
    let maxSteps :=
      bundle.polyTypes.size + bundle.traitRefs.size + bundle.traitImpls.size +
        bundle.oracle.entries.length + 16
    for _ in [0:maxSteps] do
      let st ← get
      match st.tyStack with
      | id :: rest =>
        set { st with tyStack := rest }
        if h : id < bundle.polyTypes.size then
          match bundle.polyTypes[id] with
          | .Adt declId tArgs cArgs trArgs =>
            modify fun s => { s with referenced := s.referenced.insert declId }
            for t in tArgs do pushTy t
            pushConsts cArgs
            for tr in trArgs do pushTr tr
          | .Ref _ p | .RawPtr _ p | .Slice p | .PtrMetadata p | .DynMetadata p | .Pattern p _ =>
            pushTy p
          | .Array p count =>
            pushTy p
            pushConsts [count]
          | .Box p alloc? =>
            pushTy p
            if let some a := alloc? then pushTy a
          | .FnDef (some (.Fun fref)) =>
            for t in fref.typeArgs do pushTy t
            pushConsts fref.constArgs
            for tr in fref.traitRefs do pushTr tr
          | .FnDef (some (.Trait tr _ tArgs cArgs trArgs selfTy?)) =>
            pushTr tr
            for t in tArgs do pushTy t
            pushConsts cArgs
            for tr2 in trArgs do pushTr tr2
            if let some st := selfTy? then pushTy st
          | .FnDef (some (.TraitConstInit tr _)) =>
            pushTr tr
          | .FnPtr _ ins out? _ =>
            for t in ins do pushTy t
            if let some o := out? then pushTy o
          | .DynTrait _ assocs _ _ assocTraitArgs _ _ _ =>
            for (_, _, _, pty?) in assocs do
              if let some pty := pty? then pushTy pty
            for entry? in assocTraitArgs do
              if let some (ts, cs) := entry? then
                for t in ts do pushTy t
                pushConsts cs
          | .TraitType trId _ tArgs cArgs trArgs =>
            pushTr trId
            for t in tArgs do pushTy t
            pushConsts cArgs
            for tr in trArgs do pushTr tr
          | _ => pure ()
      | [] =>
        match st.trStack with
        | trId :: rest =>
          set { st with trStack := rest }
          if h : trId < bundle.traitRefs.size then
            match bundle.traitRefs[trId] with
            | .TraitImpl implId _ tArgs cArgs trArgs =>
              for t in tArgs do pushTy t
              pushConsts cArgs
              for tr in trArgs do pushTr tr
              pushImpl implId
            | .ParentClause base _ _ tArgs cArgs =>
              pushTr base
              for t in tArgs do pushTy t
              pushConsts cArgs
            | .BuiltinOrAuto _ _ parents assocs pointeeSelf? _ =>
              for tr in parents do pushTr tr
              for (_, pty) in assocs do pushTy pty
              if let some pty := pointeeSelf? then pushTy pty
            | .ItemClause base _ _ _ tArgs cArgs trArgs traitTys traitCs =>
              pushTr base
              for t in tArgs do pushTy t
              pushConsts cArgs
              for tr in trArgs do pushTr tr
              for t in traitTys do pushTy t
              pushConsts traitCs
            | .Dyn _ tArgs cArgs =>
              for t in tArgs do pushTy t
              pushConsts cArgs
            | _ => pure ()
        | [] =>
          match st.implStack with
          | implId :: rest =>
            set { st with implStack := rest }
            if let some timpl := implMap[implId]? then
              for t in timpl.implTypeArgs do pushTy t
              for (_, assocTy) in timpl.types do pushTy assocTy
              for tr in timpl.impliedTraitRefs do pushTr tr
              for (_, clauses) in timpl.typeClauses do
                for tr in clauses do pushTr tr
              for (_, gref) in timpl.consts do
                for t in gref.typeArgs do pushTy t
                pushConsts gref.constArgs
                for tr in gref.traitRefs do pushTr tr
          | [] => break
    return (← get).referenced
  (run.run {}).1

/-- Build an alternative `HasRepr`-valid `LayoutOracle` by padding top-level always-sized unpacked
    `repr(Rust)` structs (not referenced inside any ADT field, compound pointee, or `.Adt` generic
    arg, and not potentially unsized) with an extra `align` bytes of trailing padding, leaving
    `repr(C)`, `repr(transparent)`, and DST structs untouched (`R28-M1`). -/
private def padReprRustOracle (bundle : PolyBundle) : LayoutOracle :=
  let all := bundle.oracle.entries
  let referencedDecls := collectReferencedAdts bundle
  let unsizedDecls : Std.HashSet Nat :=
    all.foldl (fun acc other =>
      match other.monoTy with
      | .Tuple _ _ (some _) => acc.insert other.declId
      | _ => acc) {}
  let entries := all.map fun e =>
    if e.pointeeOnly || e.isCycleStub || e.isCycleScratch then e
    else if referencedDecls.contains e.declId || unsizedDecls.contains e.declId then e
    else
      let usedByOther := all.any fun other =>
        !other.matchesKey e.declId e.typeArgKeys e.constArgs e.traitArgKeys &&
          tyStrictlyContains e.monoTy e.pointeeInfo other.monoTy
      let selfRef := match e.monoTy with
        | .Tuple sf _ uf =>
          sf.any (fun p => tyMentions e.monoTy e.pointeeInfo p.2) ||
            (uf.map (tyMentions e.monoTy e.pointeeInfo) |>.getD false)
        | _ => false
      if usedByOther || selfRef then e
      else match bundle.adts.find? (·.id == e.declId) with
        | some adt =>
          let isPlainRustStruct :=
            match adt.kind with
            | .Struct (_ :: _) =>
              !adt.isUnsafeCell && !adt.isBox && !adt.isTuple && !adt.name.startsWith "Tuple" &&
              adt.ptrMetadata == some .None &&
              ((adt.repr.reprAlgo == .Rust && adt.repr.alignModif.isNone) || adt.repr.reprAlgo == .Simd) &&
              !adt.repr.transparent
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
    ("charon_version", Json.str r.charonVersion),
    ("has_errors", Json.bool r.hasCharonErrors),
    ("has_default_specialization", Json.bool r.hasDefaultSpecialization),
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
      ("roots_candidates", Json.num r.monoAudit.rootsCandidates),
      ("roots_total", Json.num r.monoAudit.rootsTotal),
      ("roots_truncated", Json.bool r.monoAudit.rootsTruncated),
      ("roots_monomorphized", Json.num r.monoAudit.rootsMonomorphized),
      ("roots_wf_ok", Json.num r.monoAudit.rootsWfOk),
      ("roots_out_of_scope", Json.num r.monoAudit.rootsOutOfScope),
      ("roots_bodyless_callee", Json.num r.monoAudit.rootsBodylessCallee),
      ("roots_mono_err", Json.num r.monoAudit.rootsMonoErr),
      ("roots_wf_err", Json.num r.monoAudit.rootsWfErr),
      ("warnings", Json.num r.monoAudit.warnings.size),
      ("prog_functions", Json.num r.monoAudit.progFunctions),
      ("prog_globals", Json.num r.monoAudit.progGlobals),
      ("prog_vtables", Json.num r.monoAudit.progVtables),
      ("final_program_wf_ok", Json.bool r.monoAudit.finalProgramWfOk),
      ("final_program_wf_error", match r.monoAudit.finalProgramWfError with | some s => Json.str s | none => Json.null),
      ("out_of_scope_buckets", groupMonoEventsJson r.monoAudit.outOfScopeErrors),
      ("mono_error_buckets", groupMonoEventsJson r.monoAudit.monoErrors),
      ("wf_error_buckets", groupMonoEventsJson r.monoAudit.wfErrors),
      ("warning_buckets", groupMonoEventsJson r.monoAudit.warnings)
    ])
  ]

private def hasSubstr (hay needle : String) : Bool :=
  needle.isEmpty || (hay.splitOn needle).length > 1

private inductive TestCandidate where
  | lowered (pf : PolyFunction)
  | lowerFailed (name : String) (err : String)

private def TestCandidate.name : TestCandidate → String
  | .lowered pf => pf.name
  | .lowerFailed nm _ => nm

private def isLlbcUnitTy (krate : Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Adt ref =>
      if ref.builtin == some (.Tuple 0) && ref.generics.types.isEmpty && ref.generics.constGenerics.isEmpty then
        true
      else match (krate.typeDecls[ref.id]?).join with
        | some td =>
          match td.kind with
          | .Alias inner =>
            if td.generics.numTypes == 0 && td.generics.numConsts == 0 && td.generics.numTraitClauses == 0 &&
               ref.generics.types.isEmpty && ref.generics.constGenerics.isEmpty then
              isLlbcUnitTy krate inner fuel'
            else false
          | .Struct [] =>
            td.itemMeta.isBuiltinTuple && ref.generics.types.isEmpty && ref.generics.constGenerics.isEmpty
          | _ => false
        | none => false
    | _ => false

private def selectTestCands (krate : Crate) (preferredTarget? : Option String)
    (rustTestsOnly : Bool) (filterOpt : Option String)
    (onlyNames? : Option (List String)) (maxTests? : Option Nat)
    (shardOpt : Option (Nat × Nat)) : Except String (PolyBundle × Array TestCandidate × Nat × Bool) := do
  let (report, bundle, localFunIds) ← auditLlbcCrateWithBundle X86_64 krate preferredTarget? (runMonoAudit := false)
  let formatSample (evs : Array AuditEvent) : String :=
    let msgs := (evs.toList.take 3).map fun ev => s!"{ev.itemName}: {ev.message}"
    String.intercalate "; " msgs
  if let some conflictErr := report.oracleConflictError then
    throw s!"oracle conflict error: {conflictErr}"
  if !report.hasReprErrors.isEmpty then
    throw s!"oracle HasRepr validation failed ({report.hasReprErrors.size} errors): {formatSample report.hasReprErrors}"
  if !report.oracleStats.errors.isEmpty then
    throw s!"oracle build failed ({report.oracleStats.errors.size} errors): {formatSample report.oracleStats.errors}"
  if !report.adtErrors.isEmpty then
    throw s!"ADT lowering failed ({report.adtErrors.size} errors): {formatSample report.adtErrors}"
  if !report.traitImplErrors.isEmpty then
    throw s!"TraitImpl lowering failed ({report.traitImplErrors.size} errors): {formatSample report.traitImplErrors}"
  if !report.globalErrors.isEmpty then
    throw s!"global lowering failed ({report.globalErrors.size} errors): {formatSample report.globalErrors}"
  if !report.layoutsOnlyOk then
    throw "layout/import validation failed (layoutsOnlyOk = false)"
  let rec isPolyUnitTy (tid : PolyTyId) (fuel : Nat := 16) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match getPolyTy? bundle tid with
      | .ok (.Adt declId [] [] []) =>
        match findAdt? bundle declId with
        | .ok adt =>
          match adt.kind with
          | .Alias inner =>
            if adt.numTypeVars == 0 && adt.numConstVars == 0 && adt.numTraitClauses == 0 then
              isPolyUnitTy inner fuel'
            else
              false
          | .Struct [] => adt.isTuple
          | _ => false
        | .error _ => false
      | _ => false
  let isUnitRet (pf : PolyFunction) : Bool :=
    match pf.locals.find? (fun p => p.1 == pf.ret) with
    | some (_, retPolyId) => isPolyUnitTy retPolyId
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
  let mut loweredById : Std.HashMap Nat PolyFunction := {}
  for pf in bundle.functions do
    if localFunIds.contains pf.id && pf.numTypeVars == 0 && pf.numConstVars == 0 &&
       pf.numTraitClauses == 0 && pf.args.isEmpty && pf.callingConvention == .Rust &&
       some pf.id != bundle.startFn &&
       (!rustTestsOnly || rustTestNames.contains pf.name) &&
       (match filterOpt with | some sub => hasSubstr pf.name sub | none => true) &&
       isUnitRet pf then
      loweredById := loweredById.insert pf.id pf
  let mut skippedById : Std.HashMap Nat String := {}
  for (fid, _, isBodyless, reason) in bundle.skippedFns do
    if !isBodyless || rustTestsOnly then
      skippedById := skippedById.insert fid reason
  let mut allCands : Array TestCandidate := #[]
  for fdOpt in krate.funDecls do
    let some fd := fdOpt | continue
    if let some pf := loweredById[fd.id]? then
      allCands := allCands.push (.lowered pf)
    else if fd.itemMeta.isLocal &&
        fd.generics.numTypes == 0 && fd.generics.numConsts == 0 && fd.generics.numTraitClauses == 0 &&
        fd.signature.inputs.isEmpty && fd.signature.abi == "Rust" &&
        some fd.id != bundle.startFn &&
        (!rustTestsOnly || rustTestNames.contains fd.itemMeta.name) &&
        (match filterOpt with | some sub => hasSubstr fd.itemMeta.name sub | none => true) &&
        isLlbcUnitTy krate fd.signature.output then
      if let some err := skippedById[fd.id]? then
        allCands := allCands.push (.lowerFailed fd.itemMeta.name err)
  let orderedCands : Array TestCandidate ← match onlyNames? with
    | none => pure allCands
    | some onlyNames =>
      let byName : Std.HashMap String TestCandidate :=
        allCands.foldl (fun m c => if m.contains c.name then m else m.insert c.name c) {}
      let mut picked : Array TestCandidate := #[]
      for nm in onlyNames do
        match byName[nm]? with
        | some c => picked := picked.push c
        | none => throw s!"--only-file: unknown or non-candidate test function `{nm}`"
      pure picked
  let totalMatching := orderedCands.size
  let cappedCands := match maxTests? with
    | some maxTests => if orderedCands.size > maxTests then orderedCands.extract 0 maxTests else orderedCands
    | none => orderedCands
  let truncated := cappedCands.size < totalMatching
  let cands := match shardOpt with
    | none => cappedCands
    | some (k, n) =>
      (cappedCands.toList.zipIdx.filterMap fun (p : TestCandidate × Nat) =>
        if p.2 % n == k then some p.1 else none).toArray
  return (bundle, cands, totalMatching, truncated)

private def runSingleTest (baseBundle curBundle : PolyBundle) (treeBorrows fastMem : Bool)
    (maxSteps : Nat) (pf : PolyFunction) :
    PolyBundle × String × Nat × Nat × Option String × List String :=
  let b : PolyBundle := { curBundle with startFn := some pf.id }
  let monoRes : Except String (Option PolyBundle × MiniRust.Program × List String) :=
    match monomorphizeWithWarnings? X86_64 b (fuel := 4000) with
    | .ok (p, ws) => .ok (none, p, ws)
    | .error err =>
      let isRetriablePo := hasSubstr err "pointee-only" && !hasSubstr err "pointee-only rustc layout"
      if hasSubstr err "LayoutOracle missing" || isRetriablePo then
        match (monomorphize3TierWithWarnings? X86_64 b (fuel := 4000)).map (fun (b', p, ws) => (some b', p, ws)) with
        | .ok res => .ok res
        | .error _ =>
          let bBase : PolyBundle := { baseBundle with startFn := some pf.id }
          (monomorphize3TierWithWarnings? X86_64 bBase (fuel := 4000)).map fun (b', p, ws) => (some b', p, ws)
      else if hasSubstr err "without rustc layout" || hasSubstr err "pointee-only rustc layout" || hasSubstr err "incompatible with changed" then
        let bBase : PolyBundle := { baseBundle with startFn := some pf.id }
        (monomorphize3TierWithWarnings? X86_64 bBase (fuel := 4000)).map fun (b', p, ws) => (some b', p, ws)
      else
        .error err
  match monoRes with
  | .error err => (curBundle, "mono_err", 0, 0, some err, [])
  | .ok (b'?, prog, ws) =>
    let nextBundle := match b'? with
      | some b' =>
        let cand := { b' with startFn := none }
        if (verifyFixedOracle X86_64 cand).isOk then cand else curBundle
      | none => curBundle
    let monoFns := prog.functions.entries.length
    match prog.checkWf X86_64 with
    | .error msg => (nextBundle, "wf_err", 0, monoFns, some msg, ws)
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
      (nextBundle, status, res.steps, monoFns, detail?, ws)

private def runTestsIO (krate : Crate) (preferredTarget? : Option String)
    (treeBorrows fastMem rustTestsOnly streamMode : Bool) (filterOpt : Option String)
    (onlyNames? : Option (List String)) (maxTests? : Option Nat) (maxSteps : Nat)
    (shardOpt : Option (Nat × Nat)) : IO (Except String Unit) := do
  let (bundle, cands, totalMatching, truncated) ←
    match selectTestCands krate preferredTarget? rustTestsOnly filterOpt onlyNames? maxTests? shardOpt with
    | .ok r => pure r
    | .error err => return .error err
  if truncated then
    if let some cap := maxTests? then
      IO.eprintln s!"warning: --max-tests {cap} truncated {totalMatching} matching test candidates to {cap}"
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
  let mkResultFields (name status : String) (steps monoFns : Nat) (detail? : Option String)
      (ws : List String) : List (String × Json) :=
    let base : List (String × Json) := [
      ("name", Json.str name),
      ("status", Json.str status),
      ("steps", Json.num steps),
      ("mono_fns", Json.num monoFns)
    ]
    let withDetail := match detail? with
      | some d => base ++ [("detail", Json.str d)]
      | none => base
    if ws.isEmpty then withDetail
    else withDetail ++ [("warnings", Json.arr (ws.map Json.str).toArray)]
  let stdout ← IO.getStdout
  for cand in cands do
    let t0 ← if streamMode then IO.monoMsNow else pure 0
    let (nextBundle, status, steps, monoFns, detail?, ws) := match cand with
      | .lowered pf => runSingleTest bundle curBundle treeBorrows fastMem maxSteps pf
      | .lowerFailed _ err => (curBundle, "mono_err", 0, 0, some err, [])
    curBundle := nextBundle
    let candName := cand.name
    let dedupWs := ws.foldl (fun acc w => if acc.contains w then acc else acc ++ [w]) []
    for w in dedupWs do
      IO.eprintln s!"warning [{candName}]: {w}"
    let fields := mkResultFields candName status steps monoFns detail? dedupWs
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
      ("total_candidates", Json.num totalMatching),
      ("candidates", Json.num cands.size),
      ("truncated", Json.bool truncated),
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
  let mut allowCharonErrors := false
  let mut runTests := false
  let mut rustTestsOnly := false
  let mut streamMode := false
  let mut filterOpt : Option String := none
  let mut onlyFileOpt : Option String := none
  let mut maxTests? : Option Nat := none
  let mut maxSteps? : Option Nat := none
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
    else if arg == "--allow-charon-errors" then
      allowCharonErrors := true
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
        | some n => maxTests? := some n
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
        | some n => maxSteps? := some n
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
      IO.eprintln "usage: llbc-json-test [--run] [--tree-borrows] [--fast-mem] [--alt-repr-rust] [--drop-rustc-layouts] [--check-layouts-only] [--stats] [--allow-charon-errors] [--run-tests] [--rust-tests] [--stream] [--only-file <path>] [--filter <substr>] [--max-tests <N>] [--max-steps <N>] [--shard <k>/<n>] <crate.llbc>"
      return 1
  let primaryModes :=
    (if runExec then 1 else 0) +
    (if runTests then 1 else 0) +
    (if statsMode then 1 else 0) +
    (if layoutsOnly then 1 else 0)
  if primaryModes > 1 then
    IO.eprintln "error: --run, --run-tests, --stats, and --check-layouts-only are mutually exclusive"
    return 1
  if (treeBorrows || fastMem || maxSteps?.isSome) && !runExec && !runTests then
    IO.eprintln "error: --tree-borrows, --fast-mem, and --max-steps require --run or --run-tests"
    return 1
  if (rustTestsOnly || streamMode || onlyFileOpt.isSome || filterOpt.isSome || maxTests?.isSome || shardOpt.isSome) && !runTests then
    IO.eprintln "error: --rust-tests, --stream, --only-file, --filter, --max-tests, and --shard require --run-tests"
    return 1
  if (altLayout || dropRustcLayouts) && (runTests || statsMode || layoutsOnly) then
    IO.eprintln "error: --alt-repr-rust and --drop-rustc-layouts cannot be combined with --run-tests, --stats, or --check-layouts-only"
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
  if let .error err := checkSingleTargetCrate? krate then
    IO.eprintln s!"error: {err}"
    return 1
  for w in krate.importWarnings do
    IO.eprintln s!"warning: {w}"
  if krate.hasErrors && !statsMode && !allowCharonErrors then
    IO.eprintln s!"error: LLBC crate `{krate.crateName}` was extracted with `has_errors = true` (pass `--allow-charon-errors` to override)"
    return 1
  let preferredTarget? : Option String :=
    (krate.targets.find? fun t => t.triple.startsWith "x86_64").map (·.triple)
    <|> (krate.targets.find? fun t => t.ptrSize == 8).map (·.triple)
  if treeBorrows && fastMem then
    IO.eprintln "--fast-mem cannot be combined with --tree-borrows"
    return 1
  if runTests then
    let onlyNames? ← match onlyFileOpt with
      | none => pure none
      | some onlyPath =>
        let onlyText ← IO.FS.readFile onlyPath
        let lines := (onlyText.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != "")
        pure (some lines)
    match ← runTestsIO krate preferredTarget? treeBorrows fastMem rustTestsOnly streamMode filterOpt onlyNames? maxTests? (maxSteps?.getD 200000) shardOpt with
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
      (if layoutsOnly then verifyCrateLayoutsOnly? X86_64 { krate with entryPoint? := none } preferredTarget?
       else importLlbc? X86_64 krate preferredTarget?) with
    | .ok b => pure b
    | .error err =>
      IO.eprintln s!"importLlbc? error: {err}"
      return 1
  if layoutsOnly then
    let frontierCount := importedBundle.oracle.entries.foldl (fun acc e => if e.pointeeOnly then acc + 1 else acc) 0
    IO.println s!"OK {path} [layouts-only]: oracle={importedBundle.oracle.entries.length} (rustc={importedBundle.oracle.entries.length}, frontier={frontierCount}) oracle_wf=ok"
    return 0
  if importedBundle.startFn.isNone && !runExec then
    let rootIds := (importedBundle.functions.filter fun pf =>
      pf.numTypeVars == 0 && pf.numConstVars == 0 && pf.numTraitClauses == 0 &&
      ((krate.funDecls[pf.id]?).join.map (·.itemMeta.isLocal) == some true)).toList.map (·.id)
    if rootIds.isEmpty then
      let frontierCount := importedBundle.oracle.entries.foldl (fun acc e => if e.pointeeOnly then acc + 1 else acc) 0
      IO.println s!"OK {path} [import-only (no main)]: oracle={importedBundle.oracle.entries.length} (rustc={importedBundle.oracle.entries.length}, frontier={frontierCount}) oracle_wf=ok"
      return 0
    let (bundle, monoProg, monoWarnings) ←
      match monomorphizeRootsWithWarnings? X86_64 importedBundle rootIds 8000 with
      | .ok (p, ws) => pure (importedBundle, p, ws)
      | .error err =>
        let completed : Except String PolyBundle := do
          let mut cur := importedBundle
          for fid in rootIds do
            cur ← completeBundleOracle? X86_64 { cur with startFn := some fid }
          return { cur with startFn := none, hasPointeeOnly := cur.oracle.entries.any (·.pointeeOnly) }
        match completed with
        | .ok b' =>
          match monomorphizeRootsWithWarnings? X86_64 b' rootIds 8000 with
          | .ok (p, ws) => pure (b', p, ws)
          | .error err' =>
            IO.eprintln s!"monomorphizeRootsWithWarnings? error: {err'}"
            return 1
        | .error _ =>
          IO.eprintln s!"monomorphizeRootsWithWarnings? error: {err}"
          return 1
    for w in monoWarnings.reverse do
      IO.eprintln s!"warning: {w}"
    match monoProg.checkWf X86_64 with
    | .error msg =>
      IO.eprintln s!"checkWf ill-formed: {msg}"
      return 1
    | .ok () => pure ()
    match checkBundleOracle X86_64 monoProg bundle with
    | .error msg =>
      IO.eprintln s!"oracle HasRepr error: {msg}"
      return 1
    | .ok () => pure ()
    let frontierCount := bundle.oracle.entries.foldl (fun acc e => if e.pointeeOnly then acc + 1 else acc) 0
    IO.println s!"OK {path} [library-roots ({rootIds.length})]: oracle={bundle.oracle.entries.length} (rustc={importedBundle.oracle.entries.length}, frontier={frontierCount}) mono_fns={monoProg.functions.len} wf=ok oracle_wf=ok"
    return 0
  let rustcCount := if dropRustcLayouts then 0 else importedBundle.oracle.entries.length
  let (bundle, monoProg, monoWarnings, effRustcCount) ←
    if dropRustcLayouts then
      let clientOracle := if altLayout then padReprRustOracle importedBundle else { entries := [] }
      match monomorphizeLlbcWithOracleWarnings? X86_64 krate { entries := [] } clientOracle preferredTarget? with
      | .ok (b, p, ws) => pure (b, p, ws, 0)
      | .error err =>
        IO.eprintln s!"monomorphizeLlbcWithOracleWarnings? error: {err}"
        return 1
    else if altLayout then
      let altOracle := padReprRustOracle importedBundle
      match monomorphize3TierWithWarnings? X86_64 { importedBundle with oracle := altOracle, hasPointeeOnly := altOracle.entries.any (·.pointeeOnly) } with
      | .ok (b, p, ws) => pure (b, p, ws, rustcCount)
      | .error err =>
        IO.eprintln s!"monomorphize3TierWithWarnings? error: {err}"
        return 1
    else
      match monomorphize3TierWithWarnings? X86_64 importedBundle with
      | .ok (b, p, ws) => pure (b, p, ws, rustcCount)
      | .error err =>
        let strictFallback : Except String _ :=
          if hasSubstr err "without rustc layout" || hasSubstr err "pointee-only rustc layout" || hasSubstr err "incompatible with changed" then
            match importLlbcStrict? X86_64 krate preferredTarget? with
            | .ok strictB =>
              match monomorphize3TierWithWarnings? X86_64 strictB with
              | .ok (b, p, ws) => .ok (b, p, ws, strictB.oracle.entries.length)
              | .error _ => .error err
            | .error _ => .error err
          else .error err
        match strictFallback with
        | .ok res => pure res
        | .error err' =>
          IO.eprintln s!"monomorphize3TierWithWarnings? error: {err'}"
          return 1
  for w in monoWarnings.reverse do
    IO.eprintln s!"warning: {w}"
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
    let synthCount := bundle.oracle.entries.length - effRustcCount
    let safeCount := bundle.functions.foldl (fun acc f => if f.safety == .Safe then acc + 1 else acc) 0
    let unsafeCount := bundle.functions.foldl (fun acc f => if f.safety == .Unsafe then acc + 1 else acc) 0
    let mode :=
      if dropRustcLayouts && altLayout then "no-rustc+client-alt"
      else if dropRustcLayouts then "no-rustc (tier2+tier3)"
      else if altLayout then "alt-repr-rust"
      else "rustc-oracle"
    IO.println s!"OK {path} [{mode}]: poly_fns={bundle.functions.size} (safe={safeCount}, unsafe={unsafeCount}) oracle={bundle.oracle.entries.length} (rustc={effRustcCount}, computed={synthCount}, frontier={frontierCount}) mono_fns={monoProg.functions.len} wf=ok oracle_wf=ok"
    if !runExec then
      return 0
    let runMaxSteps := maxSteps?.getD 2000000
    let res ← if treeBorrows then
        runTreeBorrowsProgramIO X86_64 monoProg (maxSteps := runMaxSteps)
      else if fastMem then
        runFastBasicProgramIO X86_64 monoProg (maxSteps := runMaxSteps)
      else
        runBasicProgramIO X86_64 monoProg (maxSteps := runMaxSteps)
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
