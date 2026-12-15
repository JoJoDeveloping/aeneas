import LLBC.Import.Oracle
import LLBC.Import.Lower
import PolyMiniRust.Resolve
import Tools.Monomorphize
import Tools.LayoutCompute

/-!
# Corpus-Audit Helpers (`Tools.CorpusAudit`)

Non-TCB `--stats` corpus-auditing infrastructure moved out of `tcb/`:
- `MiniRust.LLBC.buildConcreteOracleAudit` & `OracleAuditStats`
- `MiniRust.Poly.auditMonoRoots` & `MonoRootAuditReport`
- `MiniRust.LLBC.auditLlbcCrateWithBundle`, `auditLlbcCrate` & `CrateAuditReport`
-/

namespace MiniRust.LLBC

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout Offset)
open MiniRust.Poly (OracleEntry LayoutOracle ReprOptions TraitRefId ResolvedTy ResolvedTraitRef
  NominalTyKey TraitArgKey normTraitArgKeys tySizeBytes? tyLayoutInhabited
  cutoffStubPointeeInfo opaqueWitnessTy)

structure AuditEvent where
  isLocal : Bool
  itemName : String
  message : String
  deriving Repr, BEq

structure OracleAuditStats where
  candidateInstances : Nat := 0
  localCandidateInstances : Nat := 0
  fullEntries : Nat := 0
  localFullEntries : Nat := 0
  opaqueFrontierEntries : Nat := 0
  localOpaqueFrontierEntries : Nat := 0
  recursionFrontierEntries : Nat := 0
  localRecursionFrontierEntries : Nat := 0
  skippedTypeDeclsNoLayout : Nat := 0
  localSkippedTypeDeclsNoLayout : Nat := 0
  skippedTypeDeclsAliasOrErr : Nat := 0
  skippedTypeDeclsBox : Nat := 0
  skipped : Array AuditEvent := #[]
  errors : Array AuditEvent := #[]
  deriving Repr

private def staticTailAlignAudit : LayoutStrategy → Nat
  | .Sized _ al => al.bytes.toNat
  | .Slice _ al => al.bytes.toNat
  | .Tuple head tail =>
    let ta := staticTailAlignAudit tail
    let capped := match head.packed_align with
      | some p => min ta p.bytes.toNat
      | none => ta
    max head.align.bytes.toNat capped
  | .TraitObject _ => 1

private def synthTupleRawLayoutAudit? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (g : GenericArgs) (fuel : Nat := 32) (allowFloat : Bool := false) : Option RawLayout :=
  match td.kind with
  | .Struct fs =>
    match (do
      let mut off : Nat := 0
      let mut maxAl : Nat := 1
      let mut fieldOffsets : List (Option Nat) := []
      let mut isUnsized : Bool := false
      for (f, idx) in fs.zipIdx do
        let fty := substTy g f.ty
        match ← monoLayoutStrategy? krate ti fty fuel (allowFloat := allowFloat) with
        | .Sized fsz fal =>
          let al := fal.bytes.toNat
          let fOff := if al == 0 then off else ((off + al - 1) / al) * al
          fieldOffsets := fieldOffsets ++ [some fOff]
          off := fOff + fsz.bytes.toNat
          maxAl := max maxAl al
        | tail =>
          if idx + 1 == fs.length then
            let tal := staticTailAlignAudit tail
            let alignedOff := if tal == 0 then off else ((off + tal - 1) / tal) * tal
            fieldOffsets := fieldOffsets ++ [some alignedOff]
            isUnsized := true
          else
            throw "unsized non-last field"
      let totalSz := if maxAl == 0 then off else ((off + maxAl - 1) / maxAl) * maxAl
      return {
        size := if isUnsized then none else some totalSz
        align := if isUnsized then none else some maxAl
        discriminator := none
        inhabited := .True
        variantLayouts := [some { fieldOffsets, inhabited := .True, tagger := [] }]
        unionChunks := none
        repr := {}
      } : Except String RawLayout) with
    | .ok lay => some lay
    | .error _ => none
  | _ => none

private partial def hasCustomBoxAllocInKeyAudit? (nk : NominalTyKey) (fuel : Nat := 32) : Option String :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match nk with
    | .box _ (some ak) =>
      some s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got {repr ak})"
    | .box p none => hasCustomBoxAllocInKeyAudit? p fuel'
    | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p
    | .array p _ | .slice p | .pattern p _ | .ptrMetadata p => hasCustomBoxAllocInKeyAudit? p fuel'
    | .fnDef (.fun _ ts _) | .fnDef (.builtin _ ts _) =>
      ts.findSome? (hasCustomBoxAllocInKeyAudit? · fuel')
    | .fnDef (.trait _ _ sk ts _) =>
      (sk.bind (hasCustomBoxAllocInKeyAudit? · fuel')) <|> ts.findSome? (hasCustomBoxAllocInKeyAudit? · fuel')
    | .fnPtr _ ins out? _ =>
      ins.findSome? (hasCustomBoxAllocInKeyAudit? · fuel') <|> (out?.bind (hasCustomBoxAllocInKeyAudit? · fuel'))
    | .dynTrait _ _ _ _ _ _ assocs ata =>
      assocs.findSome? (fun (_, _, _, nk?) => nk?.bind (hasCustomBoxAllocInKeyAudit? · fuel')) <|>
      ata.findSome? (fun a? => a?.bind fun (ts, _) => ts.findSome? (hasCustomBoxAllocInKeyAudit? · fuel'))
    | .adt _ ts _ => ts.findSome? (hasCustomBoxAllocInKeyAudit? · fuel')
    | _ => none

private partial def hasCustomBoxAllocInTraitKeyAudit? (tk : TraitArgKey) (fuel : Nat := 32) : Option String :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match tk with
    | .impl _ ts _ trs =>
      ts.findSome? (hasCustomBoxAllocInKeyAudit? ·) <|>
      trs.findSome? (fun t? => t?.bind (hasCustomBoxAllocInTraitKeyAudit? · fuel'))
    | .builtin _ assocs =>
      assocs.findSome? (fun (_, nk) => hasCustomBoxAllocInKeyAudit? nk)
    | .dyn _ _ nsa? =>
      nsa?.bind fun (ts, _) => ts.findSome? (hasCustomBoxAllocInKeyAudit? ·)

private partial def keyHasUnsupportedOrUnknownAudit (nk : NominalTyKey) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match nk with
    | .unsupported _ | .unknown => true
    | .int _ _ | .bool | .char | .rawByte | .never | .str | .vtablePtr _ | .float _ => false
    | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p
    | .array p _ | .slice p | .pattern p _ | .ptrMetadata p => keyHasUnsupportedOrUnknownAudit p fuel'
    | .box p a? =>
      keyHasUnsupportedOrUnknownAudit p fuel' || (a?.map (keyHasUnsupportedOrUnknownAudit · fuel') |>.getD false)
    | .fnDef .generic => false
    | .fnDef (.fun _ ts _) | .fnDef (.builtin _ ts _) =>
      ts.any (keyHasUnsupportedOrUnknownAudit · fuel')
    | .fnDef (.trait _ _ sk ts _) =>
      (sk.map (keyHasUnsupportedOrUnknownAudit · fuel') |>.getD false) ||
      ts.any (keyHasUnsupportedOrUnknownAudit · fuel')
    | .fnPtr _ ins out? _ =>
      ins.any (keyHasUnsupportedOrUnknownAudit · fuel') ||
      (out?.map (keyHasUnsupportedOrUnknownAudit · fuel') |>.getD false)
    | .dynTrait _ _ _ _ _ _ assocs ata =>
      assocs.any (fun (_, _, _, nk?) => nk?.map (keyHasUnsupportedOrUnknownAudit · fuel') |>.getD false) ||
      ata.any (fun a? => match a? with | some (ts, _) => ts.any (keyHasUnsupportedOrUnknownAudit · fuel') | none => false)
    | .adt _ ts _ => ts.any (keyHasUnsupportedOrUnknownAudit · fuel')

private partial def traitKeyHasUnsupportedOrUnknownAudit (tk : TraitArgKey) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match tk with
    | .impl _ ts _ trs =>
      ts.any (keyHasUnsupportedOrUnknownAudit ·) ||
      trs.any (fun t? => match t? with | some t => traitKeyHasUnsupportedOrUnknownAudit t fuel' | none => false)
    | .builtin _ assocs =>
      assocs.any (fun (_, nk) => keyHasUnsupportedOrUnknownAudit nk)
    | .dyn _ _ nsa? =>
      match nsa? with
      | some (ts, _) => ts.any (keyHasUnsupportedOrUnknownAudit ·)
      | none => false

/-- Non-fail-fast variant of `buildConcreteOracle` that records every verified, frontier,
    skipped (`isSkippableMonoErr`), and hard-error instantiation for corpus auditing. -/
def buildConcreteOracleAudit {m : Type → Type} [Monad m]
    (krate : Crate) (ti : TargetInfo)
    (internTraitRef : TraitRef → m (Except String TraitRefId)) :
    m (LayoutOracle × OracleAuditStats) := do
  let hasCtfeOrRawMem := krateHasCtfeOrRawMem krate
  let mut extraTupleMap : Std.HashMap TypeDeclId (List GenericArgs) := {}
  let mut extraPhantomMap : Std.HashMap TypeDeclId (List GenericArgs) := {}
  let mut extraPolyInvMap : Std.HashMap TypeDeclId (List GenericArgs) := {}
  let addFromTy (t : Ty)
      (tm : Std.HashMap TypeDeclId (List GenericArgs))
      (pm : Std.HashMap TypeDeclId (List GenericArgs))
      (im : Std.HashMap TypeDeclId (List GenericArgs)) :
      Std.HashMap TypeDeclId (List GenericArgs) × Std.HashMap TypeDeclId (List GenericArgs) ×
      Std.HashMap TypeDeclId (List GenericArgs) :=
    let (tm1, pm1) := (collectConcretePhantomAndTuplesTy krate t).foldl (fun (accT, accP) (id, g, isPhantom) =>
      if isPhantom then
        let prev := accP.getD id []
        if !prev.any (fun pg => pg.types == g.types) then
          (accT, accP.insert id (prev ++ [g]))
        else (accT, accP)
      else
        let prev := accT.getD id []
        if !prev.any (fun pg => pg.types == g.types) then
          (accT.insert id (prev ++ [g]), accP)
        else (accT, accP)) (tm, pm)
    let im1 := (collectConcretePolyInvariantTy krate ti.triple t).foldl (fun accI (id, g) =>
      let prev := accI.getD id []
      if !prev.any (fun pg => pg.types == g.types && pg.constGenerics == g.constGenerics) then
        accI.insert id (prev ++ [g])
      else accI) im
    (tm1, pm1, im1)
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    for (g, _) in td.monoLayouts do
      for t in g.types do
        let (tm', pm', im') := addFromTy t extraTupleMap extraPhantomMap extraPolyInvMap
        extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      match td.kind with
      | .Struct fs | .Union fs =>
        for f in fs do
          let (tm', pm', im') := addFromTy (substTy g f.ty) extraTupleMap extraPhantomMap extraPolyInvMap
          extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      | .Enum vs =>
        for v in vs do
          for f in v.fields do
            let (tm', pm', im') := addFromTy (substTy g f.ty) extraTupleMap extraPhantomMap extraPolyInvMap
            extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      | _ => pure ()
    if !td.hasNonLtParams then
      match td.kind with
      | .Struct fs | .Union fs =>
        for f in fs do
          let (tm', pm', im') := addFromTy f.ty extraTupleMap extraPhantomMap extraPolyInvMap
          extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      | .Enum vs =>
        for v in vs do
          for f in v.fields do
            let (tm', pm', im') := addFromTy f.ty extraTupleMap extraPhantomMap extraPolyInvMap
            extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      | _ => pure ()
  for fdOpt in krate.funDecls do
    let some fd := fdOpt | continue
    if fd.generics.numTypes == 0 && fd.generics.numConsts == 0 && fd.generics.numTraitClauses == 0 then
      for t in fd.signature.inputs do
        let (tm', pm', im') := addFromTy t extraTupleMap extraPhantomMap extraPolyInvMap
        extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      let (tm', pm', im') := addFromTy fd.signature.output extraTupleMap extraPhantomMap extraPolyInvMap
      extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      if let some b := fd.body then
        for loc in b.locals do
          let (tm', pm', im') := addFromTy loc.ty extraTupleMap extraPhantomMap extraPolyInvMap
          extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
  for gdOpt in krate.globalDecls do
    let some gd := gdOpt | continue
    if gd.generics.numTypes == 0 && gd.generics.numConsts == 0 && gd.generics.numTraitClauses == 0 then
      let (tm', pm', im') := addFromTy gd.ty extraTupleMap extraPhantomMap extraPolyInvMap
      extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
  for tiOpt in krate.traitImpls do
    let some timpl := tiOpt | continue
    if timpl.generics.numTypes == 0 && timpl.generics.numConsts == 0 && timpl.generics.numTraitClauses == 0 then
      for t in timpl.implTypeArgs do
        let (tm', pm', im') := addFromTy t extraTupleMap extraPhantomMap extraPolyInvMap
        extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
      for (_, t) in timpl.types do
        let (tm', pm', im') := addFromTy t extraTupleMap extraPhantomMap extraPolyInvMap
        extraTupleMap := tm'; extraPhantomMap := pm'; extraPolyInvMap := im'
  let unitRawLayout : RawLayout := {
    size := some 0
    align := some 1
    discriminator := none
    inhabited := .True
    variantLayouts := [some { fieldOffsets := [], inhabited := .True, tagger := [] }]
    unionChunks := none
    repr := {}
  }
  let mut entriesRev : List OracleEntry := []
  let mut stats : OracleAuditStats := {}
  let insertEntry (isLoc : Bool) (nm : String) (e : OracleEntry)
      (rev : List OracleEntry) (st : OracleAuditStats) :
      List OracleEntry × OracleAuditStats :=
    let sameKey (cur : OracleEntry) : Bool :=
      cur.matchesKey e.declId e.typeArgKeys e.constArgs e.traitArgKeys
    match rev.find? sameKey with
    | none => (e :: rev, st)
    | some prev =>
      let sameRaw := oracleEntryRawMarkersEq prev e &&
        prev.markerTraitsExact == e.markerTraitsExact &&
        prev.isFreezeExact == e.isFreezeExact &&
        prev.isUnpinExact == e.isUnpinExact &&
        prev.isUnsafeUnpinExact == e.isUnsafeUnpinExact
      if prev.monoTy == e.monoTy && prev.pointeeInfo == e.pointeeInfo && prev.pointeeOnly == e.pointeeOnly &&
          (!prev.pointeeOnly || prev.pointeeFieldOffsets? == e.pointeeFieldOffsets?) && sameRaw then
        (rev, st)
      else if prev.pointeeOnly && !e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
        (rev.map fun cur => if sameKey cur then e else cur, st)
      else if !prev.pointeeOnly && e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
        (rev, st)
      else
        (rev, { st with errors := st.errors.push {
          isLocal := isLoc
          itemName := nm
          message := s!"conflicting duplicate oracle entry for `{e.name}` (#{e.declId})" } })
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    let isLoc := td.itemMeta.isLocal
    let nm := td.itemMeta.name
    let isSkippableKind := match td.kind with
      | .Alias _ | .Error _ => true
      | _ => false
    let isDirectBuiltinPtr :=
      (td.isBox || td.isNonNull || td.isDynMetadata) &&
      (td.generics.numTypes > 0 ||
        (effectiveTypeDeclGenerics td { types := [], constGenerics := [], traitRefs := [] }).types.head?.isSome)
    if isDirectBuiltinPtr then
      stats := { stats with skippedTypeDeclsBox := stats.skippedTypeDeclsBox + 1 }
      continue
    if isSkippableKind then
      stats := { stats with skippedTypeDeclsAliasOrErr := stats.skippedTypeDeclsAliasOrErr + 1 }
      continue
    if typeDeclHasComplexCustomMarkerImpl krate td then
      stats := { stats with skipped := stats.skipped.push {
        isLocal := isLoc
        itemName := nm
        message := s!"out-of-scope: complex-marker-impl: unsupported custom marker trait impl on `{nm}` (#{td.id})"
      } }
      continue
    let isNonCellOpaque := match td.kind with
      | .Opaque => !td.isUnsafeWrapper && !td.isRealStdJoinHandle krate
      | _ => false
    let baseInstances : List (GenericArgs × RawLayout) :=
      if !td.hasNonLtParams then
        match td.layouts.find? (fun p => p.1 == ti.triple) with
        | some (_, lay) => [({ types := [], constGenerics := [], traitRefs := [] }, lay)]
        | none => []
      else
        td.monoLayouts.filterMap fun (g, ls) =>
          (ls.find? (fun p => p.1 == ti.triple)).map fun (_, lay) => (g, lay)
    let instances : List (GenericArgs × RawLayout × Bool) :=
      let baseMarked := baseInstances.map fun (g, lay) => (g, lay, false)
      if td.itemMeta.isBuiltinTuple then
        let extras := (extraTupleMap.getD td.id []).filterMap fun eg =>
          if baseInstances.any (fun (bg, _) => bg.types == eg.types) then none
          else match synthTupleRawLayoutAudit? krate ti td eg with
            | some lay =>
              if !hasCtfeOrRawMem || isDeterministicSynthTuple td lay then some (eg, lay, true)
              else none
            | none => none
        baseMarked ++ extras
      else if td.isPhantomData && td.hasNonLtParams then
        let extras := (extraPhantomMap.getD td.id []).filterMap fun eg =>
          if baseInstances.any (fun (bg, _) => bg.types == eg.types) then none
          else some (eg, unitRawLayout, true)
        baseMarked ++ extras
      else if (td.isPhantomData || td.isPhantomPinned || td.isGlobalAlloc) && !td.hasNonLtParams && baseInstances.isEmpty then
        [({ types := [], constGenerics := [], traitRefs := [] }, unitRawLayout, true)]
      else match td.concretePolyInvariantLayout? krate ti.triple with
        | some polyLay =>
          let directExtras := extraPolyInvMap.getD td.id []
          let projExtras := collectFieldProjectedPolyInvInstances krate td
          let allExtras := (directExtras ++ projExtras).foldl (fun (acc : List GenericArgs) eg =>
            if baseInstances.any (fun (bg, _) => bg.types == eg.types && bg.constGenerics == eg.constGenerics) ||
               acc.any (fun pg => pg.types == eg.types && pg.constGenerics == eg.constGenerics) then acc
            else acc ++ [eg]) []
          baseMarked ++ allExtras.map fun eg => (eg, polyLay, false)
        | none => baseMarked
    if instances.isEmpty then
      stats := { stats with
        skippedTypeDeclsNoLayout := stats.skippedTypeDeclsNoLayout + 1
        localSkippedTypeDeclsNoLayout := stats.localSkippedTypeDeclsNoLayout + (if isLoc then 1 else 0) }
      continue
    for (g, rawLay, _) in instances do
      stats := { stats with
        candidateInstances := stats.candidateInstances + 1
        localCandidateInstances := stats.localCandidateInstances + (if isLoc then 1 else 0) }
      let isSimdNonStruct : Bool := match td.kind with
        | .Union _ | .Enum _ => rawLay.repr.reprAlgo == .Simd || (td.rawReprOptions ti.triple).reprAlgo == .Simd
        | _ => false
      if isSimdNonStruct then
        stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := "out-of-scope: simd: repr(simd) is not supported on enums/unions" } }
        continue
      let selfTy : Ty := .Adt { id := td.id, generics := g }
      if g.types.any (hasFloatInTy krate) || g.traitRefs.any (hasFloatInTraitRef krate) then
        stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := "unsupported float in generic args" } }
        continue
      let typeArgKeys := g.types.map (llbcNominalTyKey krate ti.ptrSize)
      if let some boxErr := typeArgKeys.findSome? (hasCustomBoxAllocInKeyAudit? ·) then
        stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := boxErr } }
        continue
      if typeArgKeys.any (keyHasUnsupportedOrUnknownAudit ·) then
        stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := "type arg: unsupported/unknown nominal key" } }
        continue
      let constArgs? : Except String (List Int) := g.constGenerics.mapM fun c =>
        match constIntVal? c with
        | some v => Except.ok v
        | none => Except.error "non-integer const arg"
      let constArgs ← match constArgs? with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"const arg: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to lower const args for `{nm}` (#{td.id}): {err}" } }
          continue
      let traitArgKeys ←
        match g.traitRefs.mapM (llbcTraitArgKey? krate ti.ptrSize) with
        | .ok keys => pure (normTraitArgKeys keys)
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " ||
             err.startsWith "unsupported ItemClause" || err.startsWith "unsupported ParentClause" ||
             err.startsWith "unsupported TraitRef:" || err.startsWith "cannot use negative TraitImpl" then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"trait arg: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to resolve trait args for `{nm}` (#{td.id}): {err}" } }
          continue
      if let some boxErr := traitArgKeys.findSome? (fun k? => k?.bind (hasCustomBoxAllocInTraitKeyAudit? ·)) then
        stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := boxErr } }
        continue
      if traitArgKeys.any (fun k? => match k? with | some k => traitKeyHasUnsupportedOrUnknownAudit k | none => false) then
        stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := "trait arg: unsupported/unknown trait key" } }
        continue
      let mut trIds : List TraitRefId := []
      let mut trErr : Option String := none
      for tr in g.traitRefs do
        match ← internTraitRef tr with
        | .ok id => trIds := trIds ++ [id]
        | .error err =>
          trErr := some err
          break
      if let some err := trErr then
        stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"internTraitRef for `{nm}` (#{td.id}): {err}" } }
        continue
      if isNonCellOpaque then
        match monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok (pi, ms) =>
          let witnessTy := opaqueWitnessTy pi
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            typeArgKeys
            constArgs
            traitArgKeys
            name := nm
            traitRefs := trIds
            monoTy := witnessTy
            pointeeInfo := some pi
            rawUnpin? := some ms.unpin
            rawUnsafeUnpin? := some ms.unsafeUnpin
            markerTraitsExact := ms.pointeeExact
            freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
            unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
            unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
            pointeeOnly := true
            pointeeFieldOffsets? := rawStructFieldOffsets? td rawLay
          } entriesRev stats
          entriesRev := rev'
          stats := { st' with
            opaqueFrontierEntries := st'.opaqueFrontierEntries + 1
            localOpaqueFrontierEntries := st'.localOpaqueFrontierEntries + (if isLoc then 1 else 0) }
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"opaque PointeeInfo: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to compute PointeeInfo for opaque `{nm}` (#{td.id}): {err}" } }
      else
        match monoTy? krate ti selfTy (overrideLay? := some rawLay),
              monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok mty, .ok (pi, ms) =>
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            typeArgKeys
            constArgs
            traitArgKeys
            name := nm
            traitRefs := trIds
            monoTy := mty
            pointeeInfo := some pi
            rawUnpin? := some ms.unpin
            rawUnsafeUnpin? := some ms.unsafeUnpin
            markerTraitsExact := ms.pointeeExact
            freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
            unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
            unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
            pointeeOnly := false
          } entriesRev stats
          entriesRev := rev'
          stats := { st' with
            fullEntries := st'.fullEntries + 1
            localFullEntries := st'.localFullEntries + (if isLoc then 1 else 0) }
        | .error err, .ok (pi, ms) =>
          if err.startsWith "frontier pointee: " || isSkippableMonoErr err then
            match monoWitnessTy? krate ti selfTy (overrideLay? := some rawLay) with
            | .ok witnessTy =>
              let (rev', st') := insertEntry isLoc nm {
                declId := td.id
                typeArgKeys
                constArgs
                traitArgKeys
                name := nm
                traitRefs := trIds
                monoTy := witnessTy
                pointeeInfo := some pi
                rawUnpin? := some ms.unpin
                rawUnsafeUnpin? := some ms.unsafeUnpin
                markerTraitsExact := ms.pointeeExact
                freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
                unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
                unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
                pointeeOnly := true
                pointeeFieldOffsets? := rawStructFieldOffsets? td rawLay
              } entriesRev stats
              entriesRev := rev'
              if err.startsWith "frontier pointee: " then
                stats := { st' with
                  recursionFrontierEntries := st'.recursionFrontierEntries + 1
                  localRecursionFrontierEntries := st'.localRecursionFrontierEntries + (if isLoc then 1 else 0) }
              else
                stats := { st' with
                  opaqueFrontierEntries := st'.opaqueFrontierEntries + 1
                  localOpaqueFrontierEntries := st'.localOpaqueFrontierEntries + (if isLoc then 1 else 0) }
            | .error wErr =>
              if isSkippableMonoErr wErr || wErr.startsWith "frontier pointee: " then
                stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"witness: {wErr}" } }
              else
                stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to lower witness layout for `{nm}` (#{td.id}): {wErr}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to lower layout for `{nm}` (#{td.id}): {err}" } }
        | _, .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
            match monoWitnessTy? krate ti selfTy (overrideLay? := some rawLay),
                  monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) (allowFloat := true) with
            | .ok witnessTy, .ok (pi, ms) =>
              let (rev', st') := insertEntry isLoc nm {
                declId := td.id
                typeArgKeys
                constArgs
                traitArgKeys
                name := nm
                traitRefs := trIds
                monoTy := witnessTy
                pointeeInfo := some pi
                rawUnpin? := some ms.unpin
                rawUnsafeUnpin? := some ms.unsafeUnpin
                markerTraitsExact := ms.pointeeExact
                freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
                unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
                unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
                pointeeOnly := true
                pointeeFieldOffsets? := rawStructFieldOffsets? td rawLay
              } entriesRev stats
              entriesRev := rev'
              if err.startsWith "frontier pointee: " then
                stats := { st' with
                  recursionFrontierEntries := st'.recursionFrontierEntries + 1
                  localRecursionFrontierEntries := st'.localRecursionFrontierEntries + (if isLoc then 1 else 0) }
              else
                stats := { st' with
                  opaqueFrontierEntries := st'.opaqueFrontierEntries + 1
                  localOpaqueFrontierEntries := st'.localOpaqueFrontierEntries + (if isLoc then 1 else 0) }
            | _, _ =>
              stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"PointeeInfo: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to compute PointeeInfo for `{nm}` (#{td.id}): {err}" } }
  return ({ entries := entriesRev.reverse }, stats)


end MiniRust.LLBC

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout Program FnName GlobalName
  VTableName TraitName TraitMethodName LocalName BbName Relocation Constant ValueExpr
  PlaceExpr ArgumentExpr CallingConvention IntrinsicOp Statement Terminator BbKind
  BasicBlock Function Global VTable Target)

structure MonoAuditEvent where
  itemName : String
  message : String
  deriving Repr, BEq

private def containsSubstr (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

private def isOutOfScopeError (err : String) : Bool :=
  containsSubstr err "out-of-scope:" ||
  err.startsWith "unsupported float"

structure MonoRootAuditReport where
  rootsCandidates : Nat := 0
  rootsTotal : Nat := 0
  rootsTruncated : Bool := false
  rootsMonomorphized : Nat := 0
  rootsWfOk : Nat := 0
  rootsOutOfScope : Nat := 0
  rootsBodylessCallee : Nat := 0
  rootsMonoErr : Nat := 0
  rootsWfErr : Nat := 0
  progFunctions : Nat := 0
  progGlobals : Nat := 0
  progVtables : Nat := 0
  finalProgramWfOk : Bool := true
  finalProgramWfError : Option String := none
  outOfScopeErrors : Array MonoAuditEvent := #[]
  monoErrors : Array MonoAuditEvent := #[]
  wfErrors : Array MonoAuditEvent := #[]
  warnings : Array MonoAuditEvent := #[]
  deriving Repr

private def makeDummyStartFunction : Function :=
  let retLocal : LocalName := ⟨mkName 0⟩
  let locals := (SpecMap.empty.insert retLocal unitTy).2
  let bb0 : BbName := ⟨mkName 0⟩
  let b0 : BasicBlock := {
    statements := []
    terminator := .Return
    kind := .Regular
  }
  let blocks := (SpecMap.empty.insert bb0 b0).2
  {
    locals
    args := []
    ret := retLocal
    calling_convention := .C
    blocks
    start := bb0
    implicit_writes := true
  }

private def checkDeltaWf? (T : Type) [Target T] (candProg : Program)
    (deltaFns : List (FnName × Function))
    (deltaGlobals : List (GlobalName × Global))
    (vtableStartId vtableEndId : Nat) : Except String Unit := do
  for vid in [vtableStartId:vtableEndId] do
    let vtName : VTableName := ⟨mkName vid⟩
    if let some vtable := candProg.vtables.get vtName then
      if vtable.size.bytes % vtable.align.bytes != 0 then
        throw "Program: size stored in vtable not a multiple of alignment"
      UnsafeCellStrategy.checkCells vtable.cells vtable.size
      let some trait_methods := candProg.traits.get vtable.trait_name
        | throw "Program: vtable for unknown trait"
      let methods := SpecSet.ofList vtable.methods.keys
      if !(methods == trait_methods) then
        throw "Program: vtable has not the right set of methods"
  for (_, fn) in deltaFns do
    Function.checkWf T fn candProg
  for (_, global) in deltaGlobals do
    let size : Size := ⟨global.bytes.length⟩
    for (offset, relocation) in global.relocations do
      if !(offset + Target.ptrSize T ≤ size) then
        throw "Program: invalid global pointer value"
      Relocation.checkWf relocation candProg.globals

mutual
  private def collectValFnRefs (vtableMap : VTableName → Option VTable) : ValueExpr → List FnName
    | .Constant (.FnPointer fn) _ => [fn]
    | .Constant (.VTablePointer vtName) _ =>
      match vtableMap vtName with
      | some vt => vt.methods.entries.map Prod.snd
      | none => []
    | .Constant _ _ => []
    | .Tuple es _ => collectValFnRefsList vtableMap es
    | .Union _ e _ | .Variant _ e _ | .UnOp _ e => collectValFnRefs vtableMap e
    | .GetDiscriminant p | .Load p | .AddrOf p _ => collectPlaceFnRefs vtableMap p
    | .BinOp _ l r => collectValFnRefs vtableMap l ++ collectValFnRefs vtableMap r

  private def collectValFnRefsList (vtableMap : VTableName → Option VTable) : List ValueExpr → List FnName
    | [] => []
    | e :: es => collectValFnRefs vtableMap e ++ collectValFnRefsList vtableMap es

  private def collectPlaceFnRefs (vtableMap : VTableName → Option VTable) : PlaceExpr → List FnName
    | .Local _ => []
    | .Deref e _ => collectValFnRefs vtableMap e
    | .Field p _ | .Downcast p _ => collectPlaceFnRefs vtableMap p
    | .Index p i => collectPlaceFnRefs vtableMap p ++ collectValFnRefs vtableMap i
end

private def collectFnDirectCallees (vtableMap : VTableName → Option VTable) (fn : Function) : List FnName := Id.run do
  let mut acc : List FnName := []
  for (_, blk) in fn.blocks.entries do
    for s in blk.statements do
      match s with
      | .Assign d src => acc := collectPlaceFnRefs vtableMap d ++ collectValFnRefs vtableMap src ++ acc
      | .PlaceMention p | .SetDiscriminant p _ | .Validate p _ | .Deinit p =>
        acc := collectPlaceFnRefs vtableMap p ++ acc
      | .StorageLive _ | .StorageDead _ => pure ()
    match blk.terminator with
    | .Switch v _ _ | .StartUnwind v _ => acc := collectValFnRefs vtableMap v ++ acc
    | .Intrinsic _ args ret _ =>
      acc := collectValFnRefsList vtableMap args ++ collectPlaceFnRefs vtableMap ret ++ acc
    | .Call callee _ args ret _ _ =>
      acc := collectValFnRefs vtableMap callee ++ collectPlaceFnRefs vtableMap ret ++ acc
      for a in args do
        match a with
        | .ByValue v => acc := collectValFnRefs vtableMap v ++ acc
        | .InPlace p => acc := collectPlaceFnRefs vtableMap p ++ acc
    | _ => pure ()
  return acc

/-- Exhaustive, incremental, TCB-verified monomorphization audit over all monomorphic local
    functions in `bundle`. Each root is monomorphized transactionally and checked with TCB
    `Function.checkWf` (plus newly materialized globals and vtables) before committing to the
    accumulated `Program`, followed by a final TCB `Program.checkWf` on the full program. -/
def auditMonoRoots (T : Type) [Target T] (bundle : PolyBundle)
    (localFunIds : Std.HashSet Nat)
    (perRootFuel : Nat := 4000) (maxRoots? : Option Nat := none)
    (completeOracle? : PolyBundle → Nat → Option PolyBundle := fun _ _ => none)
    (completeAtKey? : PolyBundle → MonoKey → PolyBundle := fun b _ => b) :
    MonoRootAuditReport :=
  Id.run do
    let mut curBundle := bundle
    let traitsMap := buildTraitsMap bundle
    let mut funMap : Std.HashMap Nat PolyFunction := {}
    for pf in bundle.functions do
      funMap := funMap.insert pf.id pf
    let mut skippedMap : Std.HashMap Nat (String × Bool × String) := {}
    for (fid, name, isBodyless, reason) in bundle.skippedFns do
      skippedMap := skippedMap.insert fid (name, isBodyless, reason)
    let mut globalMap : Std.HashMap Nat PolyGlobalDecl := {}
    for g in bundle.globals do
      globalMap := globalMap.insert g.id g

    let allCandidates := bundle.functions.filter fun pf =>
      localFunIds.contains pf.id && pf.numTypeVars == 0 &&
      pf.numConstVars == 0 && pf.numTraitClauses == 0
    let rootsCandidates := allCandidates.size
    let roots := match maxRoots? with
      | some cap => if allCandidates.size > cap then allCandidates.extract 0 cap else allCandidates
      | none => allCandidates
    let rootsTotal := roots.size
    let rootsTruncated := rootsTotal < rootsCandidates

    let dummyStartName : FnName := ⟨mkName 0⟩
    let dummyStartFn := makeDummyStartFunction

    let mut goodFunctions : SpecMap FnName Function := SpecMap.empty
    let mut goodGlobals : SpecMap GlobalName Global := SpecMap.empty
    let mut goodGlobalIds : Std.HashSet Nat := {}
    let mut goodVtables : SpecMap VTableName VTable := SpecMap.empty
    let mut goodAssigned : List (MonoKey × FnName) := []
    let mut goodAssignedByFun : Std.HashMap Nat (List (MonoKey × FnName)) := {}
    let mut goodVtableAssigned : List (VTableMonoKey × VTableName) := []
    let mut goodSynthVTables : List ((Nat × MonoEnv) × VTableName) := []
    let mut goodBuiltinSizedVTables : List ((Nat × PointeeInfo × Option ResolvedTraitRef) × VTableName) := []
    let mut goodDropShims : List ((Nat × Ty × ResolvedTraitRef) × FnName) := []
    let mut goodVtableMethodShims : List ((Nat × FnName × Ty × CallingConvention × Bool) × FnName) := []
    let mut goodSuperGetters : List ((VTableName × Nat) × FnName) := []
    let mut goodDynTrampolines : List ((Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty) × FnName) := []
    let mut goodBuiltinCopyClones : List ((Bool × ResolvedTy) × FnName) := []
    let mut goodStaticGlobalGetters : List ((Nat × Ty) × FnName) := []
    let mut goodStaticInitLockGlobal? : Option GlobalName := none
    let mut goodStaticInitData : List (Nat × GlobalName × GlobalName) := []
    let mut goodStaticInitAddrs : List ((Nat × Bool) × FnName) := []
    let mut goodConstInitCaches : List ((Nat × MonoEnv) × GlobalName × GlobalName) := []
    let mut goodNextFnId : Nat := 1
    let mut goodNextVTableId : Nat := 0
    let mut goodNextPromotedGlobalId : Nat := 1 + bundle.globals.foldl (fun m g => max m g.id) 0
    let mut failedKeys : Std.HashMap Nat (List (MonoKey × String)) := {}
    let mut goodCheckedRustcCompat : Bool := false
    let mut goodFnCallees : Std.HashMap FnName (List FnName) := {}
    let mut goodCompatTaintedFns : Std.HashSet FnName := {}
    let mut goodNonCompatFns : Std.HashSet FnName := {}
    let mut compatBundle : PolyBundle := bundle
    let mut curOracleVerified : Bool := (verifyFixedOracle T curBundle).isOk
    let mut curCompatClean : Bool := (checkRustcLayoutsCompat? T curBundle "auditMonoRoots").isOk
    let mut compatGlobals : SpecMap GlobalName Global := SpecMap.empty
    let mut compatGlobalIds : Std.HashSet Nat := {}
    let mut compatAssigned : List (MonoKey × FnName) := []
    let mut compatAssignedByFun : Std.HashMap Nat (List (MonoKey × FnName)) := {}
    let mut compatVtableAssigned : List (VTableMonoKey × VTableName) := []
    let mut compatSynthVTables : List ((Nat × MonoEnv) × VTableName) := []
    let mut compatBuiltinSizedVTables : List ((Nat × PointeeInfo × Option ResolvedTraitRef) × VTableName) := []
    let mut compatDropShims : List ((Nat × Ty × ResolvedTraitRef) × FnName) := []
    let mut compatVtableMethodShims : List ((Nat × FnName × Ty × CallingConvention × Bool) × FnName) := []
    let mut compatSuperGetters : List ((VTableName × Nat) × FnName) := []
    let mut compatDynTrampolines : List ((Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty) × FnName) := []
    let mut compatBuiltinCopyClones : List ((Bool × ResolvedTy) × FnName) := []
    let mut compatStaticGlobalGetters : List ((Nat × Ty) × FnName) := []
    let mut compatStaticInitData : List (Nat × GlobalName × GlobalName) := []
    let mut compatStaticInitAddrs : List ((Nat × Bool) × FnName) := []
    let mut compatConstInitCaches : List ((Nat × MonoEnv) × GlobalName × GlobalName) := []
    let emptyGlobalEnvInit : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
    let rawMemGlobalIds : Std.HashSet Nat :=
      bundle.globals.foldl (fun s g =>
        if g.isTypeErasedRawMem ||
            polyTyUsesRawMemTraitConst T bundle emptyGlobalEnvInit g.ty 32 then
          s.insert g.id
        else s) {}
    let compatTaintedGlobalIds : Std.HashSet Nat := Id.run do
      let mut revRelocs : Std.HashMap Nat (List Nat) := {}
      for g in bundle.globals do
        for r in g.relocations do
          revRelocs := revRelocs.insert r.globalId (g.id :: revRelocs.getD r.globalId [])
      let mut tainted : Std.HashSet Nat := rawMemGlobalIds
      let mut q : List Nat := rawMemGlobalIds.toList
      for _ in [0:bundle.globals.size + 1] do
        match q with
        | [] => break
        | gid :: rest =>
          q := rest
          for parent in revRelocs.getD gid [] do
            if !tainted.contains parent then
              tainted := tainted.insert parent
              q := parent :: q
      return tainted

    let mut rootsMonomorphized : Nat := 0
    let mut rootsWfOk : Nat := 0
    let mut rootsOutOfScope : Nat := 0
    let mut rootsBodylessCallee : Nat := 0
    let mut rootsMonoErr : Nat := 0
    let mut rootsWfErr : Nat := 0
    let mut outOfScopeErrors : Array MonoAuditEvent := #[]
    let mut monoErrors : Array MonoAuditEvent := #[]
    let mut wfErrors : Array MonoAuditEvent := #[]
    let mut warnings : Array MonoAuditEvent := #[]

    for pf in roots do
      let rootKey : MonoKey := {
        funId := pf.id
        env := { tyArgs := [], constArgs := [], traitArgs := [] }
        inStaticInit := pf.constInitKind == .StaticInit
      }
      if (goodAssignedByFun.getD pf.id []).any (fun p => p.1 == rootKey) then
        rootsMonomorphized := rootsMonomorphized + 1
        rootsWfOk := rootsWfOk + 1
        continue

      let mut rootBundle := curBundle
      let mut rootOracleChanged := false
      let mut resetToBase := false
      let mut completedThisRoot := false
      let mut triedAtKeys : List MonoKey := []
      let maxOracleRetries : Nat := 64
      for attempt in [0:maxOracleRetries] do
        let rootFnName : FnName := ⟨mkName goodNextFnId⟩
        let baseAssigned := if resetToBase then compatAssigned else goodAssigned
        let baseAssignedByFun := if resetToBase then compatAssignedByFun else goodAssignedByFun
        let baseVtableAssigned := if resetToBase then compatVtableAssigned else goodVtableAssigned
        let baseSynthVTables := if resetToBase then compatSynthVTables else goodSynthVTables
        let baseBuiltinSizedVTables := if resetToBase then compatBuiltinSizedVTables else goodBuiltinSizedVTables
        let baseDropShims := if resetToBase then compatDropShims else goodDropShims
        let baseVtableMethodShims := if resetToBase then compatVtableMethodShims else goodVtableMethodShims
        let baseSuperGetters := if resetToBase then compatSuperGetters else goodSuperGetters
        let baseDynTrampolines := if resetToBase then compatDynTrampolines else goodDynTrampolines
        let baseBuiltinCopyClones := if resetToBase then compatBuiltinCopyClones else goodBuiltinCopyClones
        let baseStaticGlobalGetters := if resetToBase then compatStaticGlobalGetters else goodStaticGlobalGetters
        let baseStaticInitData := if resetToBase then compatStaticInitData else goodStaticInitData
        let baseStaticInitAddrs := if resetToBase then compatStaticInitAddrs else goodStaticInitAddrs
        let baseConstInitCaches := if resetToBase then compatConstInitCaches else goodConstInitCaches
        let mut st : MonoState := {
          worklist := [(rootKey, rootFnName)]
          assigned := (rootKey, rootFnName) :: baseAssigned
          assignedByFun := baseAssignedByFun.insert pf.id ((rootKey, rootFnName) :: baseAssignedByFun.getD pf.id [])
          functions := SpecMap.empty
          nextFnId := goodNextFnId + 1
          usedGlobals := []
          vtableAssigned := baseVtableAssigned
          synthVTables := baseSynthVTables
          builtinSizedVTables := baseBuiltinSizedVTables
          dropShims := baseDropShims
          vtableMethodShims := baseVtableMethodShims
          superGetters := baseSuperGetters
          vtables := goodVtables
          nextVTableId := goodNextVTableId
          dynTrampolines := baseDynTrampolines
          builtinCopyClones := baseBuiltinCopyClones
          staticGlobalGetters := baseStaticGlobalGetters
          staticInitLockGlobal? := goodStaticInitLockGlobal?
          staticInitData := baseStaticInitData
          staticInitAddrs := baseStaticInitAddrs
          constInitCaches := baseConstInitCaches
          nextPromotedGlobalId := goodNextPromotedGlobalId
          warnings := []
        }
        let mut deltaFns : List (FnName × Function) := []
        let mut directCompatFns : List FnName := []
        let mut monoErr? : Option String := none
        let mut lastFailedKey? : Option MonoKey := none

        for _ in [0:perRootFuel] do
          match st.worklist with
          | [] => break
          | (key, fname) :: rest =>
            st := { st with worklist := rest }
            if (baseAssignedByFun.getD key.funId []).any (fun p => p.1 == key) then
              continue
            if let some (_, cachedErr) := (failedKeys.getD key.funId []).find? (fun p => p.1 == key) then
              monoErr? := some cachedErr
              break
            let some pfun := funMap.get? key.funId
              | let err := match skippedMap.get? key.funId with
                  | some (name, isBodyless, reason) => PolyBundle.formatSkippedFun name isBodyless reason
                  | none => s!"missing PolyFunction {key.funId}"
                failedKeys := failedKeys.insert key.funId ((key, err) :: failedKeys.getD key.funId [])
                monoErr? := some err
                break
            let prevUsed := st.usedGlobals
            let prevCompat := st.checkedRustcCompat
            match instantiatePolyFunction? T rootBundle pfun key { st with checkedRustcCompat := false, usedGlobals := [] } with
            | .ok (fn, st') =>
              let fnTouchedCompat := st'.checkedRustcCompat || st'.usedGlobals.any (compatTaintedGlobalIds.contains ·)
              if fnTouchedCompat then
                directCompatFns := fname :: directCompatFns
              st := { st' with
                checkedRustcCompat := prevCompat || st'.checkedRustcCompat
                usedGlobals := st'.usedGlobals.foldl (fun acc g => if acc.contains g then acc else g :: acc) prevUsed }
              deltaFns := (fname, fn) :: deltaFns
            | .error err =>
              let retriable :=
                err.startsWith "LayoutOracle missing" ||
                ((err.splitOn "pointee-only").length > 1 &&
                 (err.splitOn "pointee-only rustc layout").length == 1)
              let isCompatErr :=
                (err.splitOn "without rustc layout").length > 1 ||
                (err.splitOn "pointee-only rustc layout").length > 1 ||
                (err.splitOn "incompatible with changed").length > 1
              if !retriable && !isCompatErr then
                failedKeys := failedKeys.insert key.funId ((key, err) :: failedKeys.getD key.funId [])
              else if retriable then
                lastFailedKey? := some key
              monoErr? := some err
              break

        if monoErr?.isNone && !st.worklist.isEmpty then
          monoErr? := some s!"monomorphize exceeded per-root fuel {perRootFuel}"

        let mut deltaGlobals : List (GlobalName × Global) := []
        let mut deltaGlobalIds : List Nat := []
        let mut rootTouchesCompat : Bool := st.checkedRustcCompat
        let mut deltaFnCallees : List (FnName × List FnName) := []
        if monoErr?.isNone then
          let baseGlobalIds := if resetToBase then compatGlobalIds else goodGlobalIds
          let mut gQueue : List Nat := []
          let mut seenNew : Std.HashSet Nat := {}
          for gid in st.usedGlobals do
            if !baseGlobalIds.contains gid && !seenNew.contains gid then
              seenNew := seenNew.insert gid
              gQueue := gid :: gQueue
          let mut newGlobalsToCheck : List PolyGlobalDecl := []
          for _ in [0:rootBundle.globals.size + 1] do
            match gQueue with
            | [] => break
            | gid :: rest =>
              gQueue := rest
              let some g := globalMap.get? gid
                | monoErr? := some s!"missing global {gid}"
                  break
              newGlobalsToCheck := g :: newGlobalsToCheck
              for r in g.relocations do
                if !baseGlobalIds.contains r.globalId && !seenNew.contains r.globalId then
                  seenNew := seenNew.insert r.globalId
                  gQueue := r.globalId :: gQueue
          if monoErr?.isNone && !gQueue.isEmpty then
            monoErr? := some "auditMonoRoots: global relocation BFS exceeded bound"
          if monoErr?.isNone then
            let emptyGlobalEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
            for g in newGlobalsToCheck do
              if st.staticInitData.any (·.1 == g.id) ||
                  st.promotedGlobals.any (fun p => p.1 == ⟨mkName g.id⟩) then
                deltaGlobalIds := g.id :: deltaGlobalIds
                continue
              if g.isTypeErasedRawMem ||
                  (!st.checkedRustcCompat && polyTyUsesRawMemTraitConst T rootBundle emptyGlobalEnv g.ty 32) then
                st := { st with checkedRustcCompat := true }
              match materializeGlobal? T rootBundle g true st.staticInitData with
              | .ok (some mg) =>
                deltaGlobals := (⟨mkName g.id⟩, mg) :: deltaGlobals
                deltaGlobalIds := g.id :: deltaGlobalIds
              | .ok none =>
                monoErr? := some s!"missing bytes for global `{g.name}` (#{g.id})"
                break
              | .error err =>
                monoErr? := some err
                break
          if monoErr?.isNone then
            deltaGlobals := st.promotedGlobals ++ deltaGlobals
            rootTouchesCompat := st.checkedRustcCompat || st.usedGlobals.any (compatTaintedGlobalIds.contains ·)
            let allDeltaFnsForRefs := st.functions.entries ++ deltaFns
            let vtableMap (vtName : VTableName) : Option VTable :=
              st.vtables.get vtName <|> goodVtables.get vtName
            let mut deltaCalleeMap : Std.HashMap FnName (List FnName) := {}
            for (fnName, fn) in allDeltaFnsForRefs do
              let cs := collectFnDirectCallees vtableMap fn
              deltaFnCallees := (fnName, cs) :: deltaFnCallees
              deltaCalleeMap := deltaCalleeMap.insert fnName cs
            let mut reachesNonCompatCachedFn := false
            if (!rootTouchesCompat && !goodCompatTaintedFns.isEmpty) ||
                (!resetToBase && !goodNonCompatFns.isEmpty) then
              let mut fQueue : List FnName := [rootFnName]
              let mut fSeen : Std.HashSet FnName := ({} : Std.HashSet FnName).insert rootFnName
              let maxBfs := allDeltaFnsForRefs.length + goodFnCallees.size + 1
              for _ in [0:maxBfs] do
                match fQueue with
                | [] => break
                | f :: rest =>
                  fQueue := rest
                  if goodCompatTaintedFns.contains f then
                    rootTouchesCompat := true
                  if !resetToBase && goodNonCompatFns.contains f then
                    reachesNonCompatCachedFn := true
                  let cs := match deltaCalleeMap.get? f with
                    | some l => l
                    | none => goodFnCallees.getD f []
                  for c in cs do
                    if !fSeen.contains c then
                      fSeen := fSeen.insert c
                      fQueue := c :: fQueue
            let mut reachesNonCompatCachedGlobal := false
            if monoErr?.isNone && rootTouchesCompat && !resetToBase then
              let mut gCheckQ : List Nat := []
              let mut gCheckSeen : Std.HashSet Nat := {}
              for gid in st.usedGlobals do
                if !gCheckSeen.contains gid then
                  gCheckSeen := gCheckSeen.insert gid
                  gCheckQ := gid :: gCheckQ
              for _ in [0:rootBundle.globals.size + 1] do
                match gCheckQ with
                | [] => break
                | gid :: rest =>
                  gCheckQ := rest
                  if goodGlobalIds.contains gid && !compatGlobalIds.contains gid then
                    reachesNonCompatCachedGlobal := true
                    break
                  if let some g := globalMap.get? gid then
                    for r in g.relocations do
                      if !gCheckSeen.contains r.globalId then
                        gCheckSeen := gCheckSeen.insert r.globalId
                        gCheckQ := r.globalId :: gCheckQ
            if monoErr?.isNone && rootTouchesCompat && !resetToBase &&
                (reachesNonCompatCachedFn || reachesNonCompatCachedGlobal) then
              monoErr? := some "auditMonoRoots: compat root reaches non-compat cached function without rustc layout"
          if monoErr?.isNone && rootTouchesCompat then
            match checkRustcLayoutsCompat? T rootBundle s!"auditMonoRoots ({pf.name})" with
            | .error err => monoErr? := some err
            | .ok () => pure ()

        if let some err := monoErr? then
          let isCompatErr :=
            (err.splitOn "without rustc layout").length > 1 ||
            (err.splitOn "pointee-only rustc layout").length > 1 ||
            (err.splitOn "incompatible with changed").length > 1
          let reachesNonCompatErr :=
            err == "auditMonoRoots: compat root reaches non-compat cached function without rustc layout"
          if attempt + 1 < maxOracleRetries && isCompatErr && !resetToBase &&
              (reachesNonCompatErr || !oracleEntriesEq rootBundle.oracle.entries compatBundle.oracle.entries) then
            resetToBase := true
            rootBundle := { compatBundle with polyTypes := curBundle.polyTypes, traitRefs := curBundle.traitRefs }
            rootOracleChanged := true
            triedAtKeys := []
            completedThisRoot := false
            continue
          let retriable :=
            err.startsWith "LayoutOracle missing" ||
            ((err.splitOn "pointee-only").length > 1 &&
             (err.splitOn "pointee-only rustc layout").length == 1)
          if attempt + 1 < maxOracleRetries && retriable then
            let mut retried := false
            if let some fk := lastFailedKey? then
              if !triedAtKeys.any (· == fk) then
                triedAtKeys := fk :: triedAtKeys
                let b1 := completeAtKey? rootBundle fk
                if !oracleEntriesEq b1.oracle.entries rootBundle.oracle.entries then
                  rootBundle := { b1 with hasPointeeOnly := b1.oracle.entries.any (·.pointeeOnly) }
                  rootOracleChanged := true
                  retried := true
            if retried then
              continue
            if !completedThisRoot then
              if let some b' := completeOracle? rootBundle pf.id then
                rootBundle := { b' with hasPointeeOnly := b'.oracle.entries.any (·.pointeeOnly) }
                rootOracleChanged := true
                completedThisRoot := true
                continue
          if isOutOfScopeError err then
            rootsOutOfScope := rootsOutOfScope + 1
            outOfScopeErrors := outOfScopeErrors.push { itemName := pf.name, message := err }
          else if err.startsWith "bodyless callee " || err.startsWith "missing PolyFunction " then
            rootsBodylessCallee := rootsBodylessCallee + 1
            monoErrors := monoErrors.push { itemName := pf.name, message := err }
          else
            rootsMonoErr := rootsMonoErr + 1
            monoErrors := monoErrors.push { itemName := pf.name, message := err }
          break
        else
          let nextCandBundle :=
            if rootOracleChanged then
              { rootBundle with hasPointeeOnly := rootBundle.oracle.entries.any (·.pointeeOnly) }
            else rootBundle
          let candVerified :=
            if !rootOracleChanged then curOracleVerified
            else (verifyFixedOracle T nextCandBundle).isOk
          if !candVerified && attempt + 1 < maxOracleRetries && !completedThisRoot then
            if let some b' := completeOracle? (if resetToBase then { compatBundle with polyTypes := curBundle.polyTypes, traitRefs := curBundle.traitRefs } else curBundle) pf.id then
              let bNorm := { b' with hasPointeeOnly := b'.oracle.entries.any (·.pointeeOnly) }
              if (verifyFixedOracle T bNorm).isOk then
                rootBundle := bNorm
                rootOracleChanged := true
                completedThisRoot := true
                continue
          let committedBundle? : Option PolyBundle :=
            if candVerified then some nextCandBundle else none
          let nextCurBundle? : Option PolyBundle :=
            match committedBundle? with
            | none => none
            | some cb =>
              if !resetToBase then some cb
              else if oracleEntriesEq cb.oracle.entries compatBundle.oracle.entries then
                some { curBundle with polyTypes := cb.polyTypes, traitRefs := cb.traitRefs }
              else
                let mergedEntries := cb.oracle.entries.foldl (fun acc e =>
                  if acc.any (fun x => x.matchesKey e.declId e.typeArgKeys e.constArgs e.traitArgKeys &&
                      x.monoTy == e.monoTy && x.pointeeInfo == e.pointeeInfo &&
                      x.pointeeOnly == e.pointeeOnly) then acc
                  else acc ++ [e]) curBundle.oracle.entries
                let mergedCand :=
                  { curBundle with
                    polyTypes := cb.polyTypes
                    traitRefs := cb.traitRefs
                    oracle := { entries := mergedEntries }
                    hasPointeeOnly := mergedEntries.any (·.pointeeOnly) }
                if (verifyFixedOracle T mergedCand).isOk then some mergedCand else none
          match committedBundle?, nextCurBundle? with
          | none, _ | _, none =>
            rootsMonoErr := rootsMonoErr + 1
            monoErrors := monoErrors.push {
              itemName := pf.name
              message := s!"auditMonoRoots: oracle verification failed after completing root `{pf.name}`"
            }
            break
          | some cb, some nextCur =>
          rootsMonomorphized := rootsMonomorphized + 1
          let allDeltaFns := st.functions.entries ++ deltaFns
          let candFunctions := allDeltaFns.foldl (fun m (k, v) => (m.insert k v).2) goodFunctions
          let candGlobals := deltaGlobals.foldl (fun m (k, v) => (m.insert k v).2) goodGlobals
          let candProg : Program := {
            functions := (candFunctions.insert dummyStartName dummyStartFn).2
            start := dummyStartName
            globals := candGlobals
            traits := traitsMap
            vtables := st.vtables
          }
          match checkDeltaWf? T candProg allDeltaFns deltaGlobals goodNextVTableId st.nextVTableId with
          | .ok () =>
            let deltaAssignedFwd := st.assigned.take (st.assigned.length - baseAssigned.length)
            let deltaAssigned := deltaAssignedFwd.reverse
            let deltaVtableAssigned := st.vtableAssigned.take (st.vtableAssigned.length - baseVtableAssigned.length)
            let deltaSynthVTables := st.synthVTables.take (st.synthVTables.length - baseSynthVTables.length)
            let deltaBuiltinSizedVTables := st.builtinSizedVTables.take (st.builtinSizedVTables.length - baseBuiltinSizedVTables.length)
            let deltaDropShims := st.dropShims.take (st.dropShims.length - baseDropShims.length)
            let deltaVtableMethodShims := st.vtableMethodShims.take (st.vtableMethodShims.length - baseVtableMethodShims.length)
            let deltaSuperGetters := st.superGetters.take (st.superGetters.length - baseSuperGetters.length)
            let deltaDynTrampolines := st.dynTrampolines.take (st.dynTrampolines.length - baseDynTrampolines.length)
            let deltaBuiltinCopyClones := st.builtinCopyClones.take (st.builtinCopyClones.length - baseBuiltinCopyClones.length)
            let deltaStaticGlobalGetters := st.staticGlobalGetters.take (st.staticGlobalGetters.length - baseStaticGlobalGetters.length)
            let deltaStaticInitData := st.staticInitData.take (st.staticInitData.length - baseStaticInitData.length)
            let deltaStaticInitAddrs := st.staticInitAddrs.take (st.staticInitAddrs.length - baseStaticInitAddrs.length)
            let deltaConstInitCaches := st.constInitCaches.take (st.constInitCaches.length - baseConstInitCaches.length)
            goodFunctions := candFunctions
            goodGlobals := candGlobals
            for gid in deltaGlobalIds do
              goodGlobalIds := goodGlobalIds.insert gid
            for (fnName, cs) in deltaFnCallees do
              goodFnCallees := goodFnCallees.insert fnName cs
            goodVtables := st.vtables
            if !resetToBase then
              goodAssigned := st.assigned
              goodAssignedByFun := st.assignedByFun
              goodVtableAssigned := st.vtableAssigned
              goodSynthVTables := st.synthVTables
              goodBuiltinSizedVTables := st.builtinSizedVTables
              goodDropShims := st.dropShims
              goodVtableMethodShims := st.vtableMethodShims
              goodSuperGetters := st.superGetters
              goodDynTrampolines := st.dynTrampolines
              goodBuiltinCopyClones := st.builtinCopyClones
              goodStaticGlobalGetters := st.staticGlobalGetters
              goodStaticInitData := st.staticInitData
              goodStaticInitAddrs := st.staticInitAddrs
              goodConstInitCaches := st.constInitCaches
            else
              goodAssigned := deltaAssignedFwd ++ goodAssigned
              for (k, fn) in deltaAssignedFwd do
                goodAssignedByFun := goodAssignedByFun.insert k.funId ((k, fn) :: goodAssignedByFun.getD k.funId [])
              goodVtableAssigned := deltaVtableAssigned ++ goodVtableAssigned
              goodSynthVTables := deltaSynthVTables ++ goodSynthVTables
              goodBuiltinSizedVTables := deltaBuiltinSizedVTables ++ goodBuiltinSizedVTables
              goodDropShims := deltaDropShims ++ goodDropShims
              goodVtableMethodShims := deltaVtableMethodShims ++ goodVtableMethodShims
              goodSuperGetters := deltaSuperGetters ++ goodSuperGetters
              goodDynTrampolines := deltaDynTrampolines ++ goodDynTrampolines
              goodBuiltinCopyClones := deltaBuiltinCopyClones ++ goodBuiltinCopyClones
              goodStaticGlobalGetters := deltaStaticGlobalGetters ++ goodStaticGlobalGetters
              goodStaticInitData := deltaStaticInitData ++ goodStaticInitData
              goodStaticInitAddrs := deltaStaticInitAddrs ++ goodStaticInitAddrs
              goodConstInitCaches := deltaConstInitCaches ++ goodConstInitCaches
            goodStaticInitLockGlobal? := st.staticInitLockGlobal?
            goodNextFnId := st.nextFnId
            goodNextVTableId := st.nextVTableId
            goodNextPromotedGlobalId := st.nextPromotedGlobalId
            if rootTouchesCompat then
              goodCheckedRustcCompat := true
              goodCompatTaintedFns := goodCompatTaintedFns.insert rootFnName
              for df in directCompatFns do
                goodCompatTaintedFns := goodCompatTaintedFns.insert df
            for ((gid, _), getterFn) in st.staticGlobalGetters do
              if compatTaintedGlobalIds.contains gid then
                goodCompatTaintedFns := goodCompatTaintedFns.insert getterFn
            for ((gid, _), addrFn) in st.staticInitAddrs do
              if compatTaintedGlobalIds.contains gid then
                goodCompatTaintedFns := goodCompatTaintedFns.insert addrFn
            curBundle := nextCur
            curOracleVerified := true
            let rootCompatOk : Bool :=
              if !rootOracleChanged then curCompatClean
              else (checkRustcLayoutsCompat? T rootBundle "auditMonoRoots").isOk
            if rootOracleChanged then
              curCompatClean := (checkRustcLayoutsCompat? T nextCur "auditMonoRoots").isOk
            let rootIsCompatClean : Bool :=
              if rootTouchesCompat then true
              else rootCompatOk
            if rootIsCompatClean then
              compatGlobals := deltaGlobals.foldl (fun m (k, v) => (m.insert k v).2) compatGlobals
              for gid in deltaGlobalIds do
                compatGlobalIds := compatGlobalIds.insert gid
              for gid in st.usedGlobals do
                compatGlobalIds := compatGlobalIds.insert gid
              if resetToBase then
                compatAssigned := st.assigned
                compatAssignedByFun := st.assignedByFun
                compatVtableAssigned := st.vtableAssigned
                compatSynthVTables := st.synthVTables
                compatBuiltinSizedVTables := st.builtinSizedVTables
                compatDropShims := st.dropShims
                compatVtableMethodShims := st.vtableMethodShims
                compatSuperGetters := st.superGetters
                compatDynTrampolines := st.dynTrampolines
                compatBuiltinCopyClones := st.builtinCopyClones
                compatStaticGlobalGetters := st.staticGlobalGetters
                compatStaticInitData := st.staticInitData
                compatStaticInitAddrs := st.staticInitAddrs
                compatConstInitCaches := st.constInitCaches
              else
                compatAssigned := deltaAssignedFwd ++ compatAssigned
                for (k, fn) in deltaAssignedFwd do
                  compatAssignedByFun := compatAssignedByFun.insert k.funId ((k, fn) :: compatAssignedByFun.getD k.funId [])
                compatVtableAssigned := deltaVtableAssigned ++ compatVtableAssigned
                compatSynthVTables := deltaSynthVTables ++ compatSynthVTables
                compatBuiltinSizedVTables := deltaBuiltinSizedVTables ++ compatBuiltinSizedVTables
                compatDropShims := deltaDropShims ++ compatDropShims
                compatVtableMethodShims := deltaVtableMethodShims ++ compatVtableMethodShims
                compatSuperGetters := deltaSuperGetters ++ compatSuperGetters
                compatDynTrampolines := deltaDynTrampolines ++ compatDynTrampolines
                compatBuiltinCopyClones := deltaBuiltinCopyClones ++ compatBuiltinCopyClones
                compatStaticGlobalGetters := deltaStaticGlobalGetters ++ compatStaticGlobalGetters
                compatStaticInitData := deltaStaticInitData ++ compatStaticInitData
                compatStaticInitAddrs := deltaStaticInitAddrs ++ compatStaticInitAddrs
                compatConstInitCaches := deltaConstInitCaches ++ compatConstInitCaches
              if rootCompatOk then
                compatBundle := cb
            else
              goodNonCompatFns := goodNonCompatFns.insert rootFnName
              for (fnName, _) in allDeltaFns do
                goodNonCompatFns := goodNonCompatFns.insert fnName
            for w in st.warnings.reverse do
              warnings := warnings.push { itemName := pf.name, message := w }
            let mut rootSynthWarns : List String := st.warnings
            for (k, _) in deltaAssigned do
              if let some pfun := funMap.get? k.funId then
                if let some sw := pfun.synthWarning? then
                  if !rootSynthWarns.contains sw then
                    rootSynthWarns := sw :: rootSynthWarns
                    warnings := warnings.push { itemName := pf.name, message := sw }
            rootsWfOk := rootsWfOk + 1
          | .error wfErr =>
            rootsWfErr := rootsWfErr + 1
            wfErrors := wfErrors.push { itemName := pf.name, message := wfErr }
          break

    let finalProg : Program := {
      functions := (goodFunctions.insert dummyStartName dummyStartFn).2
      start := dummyStartName
      globals := goodGlobals
      traits := traitsMap
      vtables := goodVtables
    }
    let finalBundle := { curBundle with hasPointeeOnly := curBundle.oracle.entries.any (·.pointeeOnly) }
    let finalCompatBundle := { compatBundle with hasPointeeOnly := compatBundle.oracle.entries.any (·.pointeeOnly) }
    let (finalProgramWfOk, finalProgramWfError) :=
      match Program.checkWf T finalProg with
      | .error err => (false, some err)
      | .ok () =>
        match verifyFixedOracle T finalBundle with
        | .error err => (false, some s!"auditMonoRoots oracle verification failed: {err}")
        | .ok () =>
          match checkBundleOracle T finalProg finalBundle with
          | .error err => (false, some s!"auditMonoRoots checkBundleOracle failed: {err}")
          | .ok () =>
            if goodCheckedRustcCompat then
              match checkRustcLayoutsCompat? T finalCompatBundle "auditMonoRoots" with
              | .error err => (false, some s!"auditMonoRoots rustc layout compat check failed: {err}")
              | .ok () => (true, none)
            else
              (true, none)
    return {
      rootsCandidates
      rootsTotal
      rootsTruncated
      rootsMonomorphized
      rootsWfOk
      rootsOutOfScope
      rootsBodylessCallee
      rootsMonoErr
      rootsWfErr
      progFunctions := goodFunctions.entries.length
      progGlobals := goodGlobals.entries.length
      progVtables := goodVtables.entries.length
      finalProgramWfOk
      finalProgramWfError
      outOfScopeErrors
      monoErrors
      wfErrors
      warnings
    }


end MiniRust.Poly

namespace MiniRust.LLBC

open Specr
open MiniRust (IntType Target)
open MiniRust.Poly (PolyTyId TraitRefId PolyTyDef PolyAdtKind PolyAdtDecl PolyTraitDecl
  PolyTraitImpl PolyGlobalDecl PolyVTableDecl PolyFunction PolyBundle PolyPtrMetadata
  PolyConst LayoutOracle)

structure CrateAuditReport where
  crateName : String
  charonVersion : String := ""
  hasCharonErrors : Bool := false
  hasDefaultSpecialization : Bool := false
  targetTriple : String
  hasStartFn : Bool
  totalTypeDecls : Nat
  localTypeDecls : Nat
  adtOk : Nat
  localAdtOk : Nat
  adtErrors : Array AuditEvent
  totalTraitDecls : Nat
  totalTraitImpls : Nat
  localTraitImpls : Nat
  traitImplOk : Nat
  localTraitImplOk : Nat
  traitImplErrors : Array AuditEvent
  totalGlobalDecls : Nat
  localGlobalDecls : Nat
  globalOk : Nat
  localGlobalOk : Nat
  globalErrors : Array AuditEvent
  totalFunDecls : Nat
  localFunDecls : Nat
  funBodyless : Nat
  localFunBodyless : Nat
  funSynthesized : Nat
  localFunSynthesized : Nat
  funOk : Nat
  localFunOk : Nat
  funOkSafe : Nat
  funOkUnsafe : Nat
  funOkHasUnsupportedLocalTy : Nat
  localFunOkHasUnsupportedLocalTy : Nat
  funErrors : Array AuditEvent
  totalPolyTys : Nat
  unsupportedPolyTys : Array String
  totalTraitRefs : Nat
  unsupportedTraitRefs : Array String
  oracleStats : OracleAuditStats
  oracleEntryCount : Nat
  synthesizedOracleEntries : Nat := 0
  oracleConflictError : Option String
  hasReprOk : Nat
  localHasReprOk : Nat
  hasReprFrontierOk : Nat
  localHasReprFrontierOk : Nat
  hasReprErrors : Array AuditEvent
  monoAudit : MiniRust.Poly.MonoRootAuditReport
  layoutsOnlyOk : Bool
  fullImportOk : Bool
  deriving Repr

private def runIsolated {α : Type} (st : LowerState) (act : LowerM α) :
    Except String (α × LowerState) :=
  act.run st

private def computeUnsupportedTyFlags (polyTypes : Array PolyTyDef) : Array Bool :=
  Id.run do
    let mut flags : Array Bool := Array.mkEmpty polyTypes.size
    let getFlag (fl : Array Bool) (id : PolyTyId) : Bool := fl.getD id false
    let constUnsup (fl : Array Bool) : PolyConst → Bool
      | .SizeOf p | .AlignOf p => getFlag fl p
      | .Unsupported _ => true
      | _ => false
    for d in polyTypes do
      let u := match d with
        | .Unsupported _ => true
        | .Array e c => getFlag flags e || constUnsup flags c
        | .Slice e | .Ref _ e | .RawPtr _ e | .PtrMetadata e | .DynMetadata e | .Pattern e _ => getFlag flags e
        | .Box e alloc? => getFlag flags e || (alloc?.map (getFlag flags) |>.getD false)
        | .Adt _ ts cs _ => ts.any (getFlag flags) || cs.any (constUnsup flags)
        | .TraitType _ _ ts cs _ => ts.any (getFlag flags) || cs.any (constUnsup flags)
        | _ => false
      flags := flags.push u
    return flags

@[nospecialize] private def completeAndVerifyAuditOracle (T : Type) [Target T]
    (krate : Crate) (bundle : PolyBundle) :
    PolyBundle × Nat × Nat × Nat × Nat × Nat × Array AuditEvent × Option String := Id.run do
  let sameEntryKey (a b : MiniRust.Poly.OracleEntry) : Bool :=
    a.matchesKey b.declId b.typeArgKeys b.constArgs b.traitArgKeys
  let mut curBundle := { bundle with hasPointeeOnly := bundle.oracle.entries.any (·.pointeeOnly) }
  let stubProg := MiniRust.Poly.traitsStubProgram curBundle
  let initEntries := curBundle.oracle.entries
  let mut synthesizedOracleEntries : Nat := 0
  let mut hasReprOk : Nat := 0
  let mut localHasReprOk : Nat := 0
  let mut hasReprFrontierOk : Nat := 0
  let mut localHasReprFrontierOk : Nat := 0
  let mut hasReprErrors : Array AuditEvent := #[]
  let mut synthFailedEntries : List MiniRust.Poly.OracleEntry := []
  for _pass in [0:2] do
    let mut progressed := false
    let snap := curBundle.oracle.entries
    for e in snap do
      if synthFailedEntries.any (sameEntryKey · e) then continue
      let isLoc := ((getTypeDecl? krate e.declId).map (·.itemMeta.isLocal)).getD false
      match MiniRust.Poly.checkOracleEntryHasRepr T stubProg curBundle e with
      | .ok () => pure ()
      | .error msg =>
        let isMissingDep :=
          msg.startsWith "LayoutOracle missing entry for Adt " ||
          (msg.splitOn "missing expected").length > 1 ||
          (msg.splitOn "missing matching witness").length > 1
        if isMissingDep then
          let prevEntries := curBundle.oracle.entries
          match MiniRust.Poly.completeMissingDepsForEntry? T stubProg curBundle e with
          | .ok (b', _) =>
            curBundle := b'
            if !MiniRust.Poly.oracleEntriesEq curBundle.oracle.entries prevEntries then
              progressed := true
          | .error synthErr =>
            synthFailedEntries := e :: synthFailedEntries
            hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := e.name, message := s!"{msg} (synthesis failed: {synthErr})" }
        else
          pure ()
    if !progressed then break
  curBundle := { curBundle with hasPointeeOnly := curBundle.oracle.entries.any (·.pointeeOnly) }
  for se in curBundle.oracle.entries do
    let isLoc := ((getTypeDecl? krate se.declId).map (·.itemMeta.isLocal)).getD false
    if se.isCycleStub || se.isCycleScratch then
      hasReprErrors := hasReprErrors.push {
        isLocal := isLoc
        itemName := se.name
        message := "completeOracleEntries? internal error: leaked cycle stub/scratch oracle entry"
      }
    else if synthFailedEntries.any (sameEntryKey · se) then
      pure ()
    else
      if !(initEntries.any (sameEntryKey · se)) then
        synthesizedOracleEntries := synthesizedOracleEntries + 1
      match MiniRust.Poly.checkOracleEntryHasRepr T stubProg curBundle se with
      | .ok () =>
        if se.pointeeOnly then
          hasReprFrontierOk := hasReprFrontierOk + 1
          if isLoc then localHasReprFrontierOk := localHasReprFrontierOk + 1
        else
          hasReprOk := hasReprOk + 1
          if isLoc then localHasReprOk := localHasReprOk + 1
      | .error msg =>
        hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := se.name, message := msg }
  let oracleConflictError : Option String :=
    match MiniRust.Poly.checkNoConflictingOracleEntries curBundle.oracle.entries with
    | .ok () =>
      if hasReprErrors.isEmpty then
        match MiniRust.Poly.verifyFixedOracle T curBundle with
        | .ok () => none
        | .error msg => some msg
      else none
    | .error msg => some msg
  return (curBundle, synthesizedOracleEntries, hasReprOk, localHasReprOk,
    hasReprFrontierOk, localHasReprFrontierOk, hasReprErrors, oracleConflictError)

def checkSingleTargetCrate? (krate : Crate) : Except String Unit := do
  if krate.targets.length != 1 then
    throw s!"out-of-scope: multi-target: LLBC crate `{krate.crateName}` has {krate.targets.length} target triples (expected 1; multi-target `--targets` .llbc files are not supported)"
  let checkMeta (im : ItemMeta) : Except String Unit :=
    if im.hasTargetPathElem then
      throw s!"out-of-scope: multi-target: item `{im.name}` carries target-gated `PathElem::Target` segment"
    else pure ()
  for td? in krate.typeDecls do
    if let some td := td? then checkMeta td.itemMeta
  for fd? in krate.funDecls do
    if let some fd := fd? then checkMeta fd.itemMeta
  for gd? in krate.globalDecls do
    if let some gd := gd? then checkMeta gd.itemMeta
  for trd? in krate.traitDecls do
    if let some trd := trd? then checkMeta trd.itemMeta
  for tri? in krate.traitImpls do
    if let some tri := tri? then checkMeta tri.itemMeta

/-- Non-fail-fast corpus audit of a parsed Charon `LLBC.Crate`: lowers every ADT, trait impl,
    global, and function independently, builds the concrete oracle tracking skipped/frontier
    instantiations, and checks `HasRepr` on every emitted oracle entry. -/
@[nospecialize] def auditLlbcCrateWithBundle (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) (runMonoAudit : Bool := true) :
    Except String (CrateAuditReport × PolyBundle × Std.HashSet Nat) := do
  checkSingleTargetCrate? krate
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let mut st : LowerState := { ti }
  let mut adts : Array PolyAdtDecl := #[]
  let mut totalTypeDecls : Nat := 0
  let mut localTypeDecls : Nat := 0
  let mut adtOk : Nat := 0
  let mut localAdtOk : Nat := 0
  let mut adtErrors : Array AuditEvent := #[]
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    let isLoc := td.itemMeta.isLocal
    totalTypeDecls := totalTypeDecls + 1
    if isLoc then localTypeDecls := localTypeDecls + 1
    let act : LowerM PolyAdtDecl := do
      if td.isPhantomData && td.generics.numTypes == 0 && td.generics.numConsts == 0 then
        let stCur ← get
        if !stCur.noopDestructAdtSet.contains td.id then
          set { stCur with
            noopDestructAdtIds := stCur.noopDestructAdtIds.push td.id
            noopDestructAdtSet := stCur.noopDestructAdtSet.insert td.id
          }
      let emptyGen : GenericArgs := { types := [], constGenerics := [], traitRefs := [] }
      let monoWrapperInner? : Option LLBC.Ty :=
        if td.isUnsafeWrapper && td.generics.numTypes == 0 &&
           (match td.kind with | .Opaque => true | _ => false) then
          (effectiveTypeDeclGenerics td emptyGen).types.head?
        else none
      let jhCarrier? : Option (Nat × Nat) := td.joinHandleCarrierLayout? krate ti
      let kind : PolyAdtKind ← match monoWrapperInner?, jhCarrier? with
        | some innerLlbcTy, _ => pure (.Struct [← lowerPolyTy krate ti.ptrSize innerLlbcTy])
        | none, some (jhSz, _) =>
          let usizeTy : Ty := .Scalar (.Integer (.Unsigned .Usize))
          let u8Ty : Ty := .Scalar (.Integer (.Unsigned .U8))
          let nonNullU8Ty : Ty := .Pattern (.RawPtr u8Ty .Mut) .NotNull
          let padArrTy : Ty := .Array u8Ty {
            kind := .Integer { ty := .Unsigned .Usize, value := Int.ofNat (jhSz - 2 * ti.ptrSize) }
            ty := usizeTy
          }
          pure (.Struct [
            ← lowerPolyTy krate ti.ptrSize nonNullU8Ty,
            ← lowerPolyTy krate ti.ptrSize usizeTy,
            ← lowerPolyTy krate ti.ptrSize padArrTy
          ])
        | none, none =>
          match td.kind with
          | .Struct fs => pure (.Struct (← fs.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty))
          | .Union fs => pure (.Union (← fs.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty))
          | .Enum vs =>
            let mvs ← vs.mapM fun v => do
              let mfs ← v.fields.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty
              return (v.name, v.discriminant.value, mfs)
            pure (.Enum mvs)
          | .Alias inner => pure (.Alias (← lowerPolyTy krate ti.ptrSize inner))
          | .Opaque | .Error _ => pure .Opaque
      let enumDiscrTy : Option IntType := match td.kind with
        | .Enum (v :: _) => some (v.discriminant.ty.toMini ti.ptrSize)
        | _ => none
      let enumDiscrIsPtrSized : Bool := match td.kind with
        | .Enum [] =>
          match (td.rawReprOptions ti.triple).explicitDiscrType with
          | some ety => ety == .Signed .Isize || ety == .Unsigned .Usize
          | none => true
        | .Enum (v :: _) => v.discriminant.ty == .Signed .Isize || v.discriminant.ty == .Unsigned .Usize
        | _ => false
      let ptrMetadata : Option PolyPtrMetadata ← match td.ptrMetadata with
        | .None => pure (some .None)
        | .Length => pure (some .Length)
        | .VTable vtId =>
          match (getTypeDecl? krate vtId).bind (·.vtableTraitId) with
          | some tid => pure (some (.VTable tid))
          | none => pure none
        | .InheritFrom inner =>
          pure (some (.InheritFrom (← lowerPolyTy krate ti.ptrSize inner)))
      let repr : MiniRust.Poly.ReprOptions :=
        if monoWrapperInner?.isSome then { transparent := true }
        else match jhCarrier? with
        | some (_, jhAl) => if jhAl > ti.ptrSize then { alignModif := some (.Align jhAl) } else {}
        | none => td.reprOptions ti.triple ti.ptrSize
      let traitClauseSpecs ← td.traitClauses.mapM fun tc => do
        let ts ← tc.generics.types.mapM (lowerPolyTy krate ti.ptrSize)
        let cs ← tc.generics.constGenerics.mapM (lowerPolyConst krate ti.ptrSize)
        return (tc.id, ts, cs)
      return {
        id := td.id
        name := td.itemMeta.name
        numTypeVars := td.generics.numTypes
        numConstVars := td.generics.numConsts
        numTraitClauses := td.generics.numTraitClauses
        isUnsafeCell := td.isUnsafeCell
        isBox := td.isBox && td.generics.numTypes > 0
        isGlobalAlloc := td.isGlobalAlloc
        isTuple := td.itemMeta.isBuiltinTuple
        isPhantomPinned := td.isPhantomPinned
        isUnsafePinned := td.isUnsafePinned
        isPhantomData := td.isPhantomData && td.generics.numTypes > 0
        isCoroutine := td.isCoroutine
        unpinRule := computePolyUnpinRule krate td
        unsafeUnpinRule := computePolyUnsafeUnpinRule krate td
        freezeRule := computePolyFreezeRule krate td
        paramByVal? := some ((List.range td.generics.numTypes).map (llbcAdtUsesTypeVarByValue krate td))
        destructClauseMask := some (td.traitClauseTraitIds.map fun tid => isMarkerTraitId krate tid "Destruct")
        vtableTraitId? := td.vtableTraitId
        ptrMetadata
        repr
        enumDiscrTy
        enumDiscrIsPtrSized
        kind
        traitClauseSpecs
      }
    match runIsolated st act with
    | .ok (decl, st') =>
      st := st'
      adts := adts.push decl
      adtOk := adtOk + 1
      if isLoc then localAdtOk := localAdtOk + 1
    | .error err =>
      adtErrors := adtErrors.push { isLocal := isLoc, itemName := td.itemMeta.name, message := err }

  let mut traits : Array PolyTraitDecl := #[]
  for (trOpt, idx) in krate.traitDecls.toList.zipIdx do
    match trOpt with
    | some tr =>
      let (ptd, st') ← match runIsolated st (lowerTraitDecl krate ti.ptrSize tr) with
        | .ok res => pure res
        | .error err => throw err
      st := st'
      traits := traits.push ptd
    | none => traits := traits.push { id := idx, name := s!"<opaque_trait#{idx}>", methods := [] }

  let mut traitImpls : Array PolyTraitImpl := #[]
  let mut totalTraitImpls : Nat := 0
  let mut localTraitImpls : Nat := 0
  let mut traitImplOk : Nat := 0
  let mut localTraitImplOk : Nat := 0
  let mut traitImplErrors : Array AuditEvent := #[]
  for tiOpt in krate.traitImpls do
    let some impl := tiOpt | continue
    let isLoc := impl.itemMeta.isLocal
    totalTraitImpls := totalTraitImpls + 1
    if isLoc then localTraitImpls := localTraitImpls + 1
    match runIsolated st (lowerTraitImpl krate ti.ptrSize impl) with
    | .ok (decl, st') =>
      st := st'
      traitImpls := traitImpls.push decl
      traitImplOk := traitImplOk + 1
      if isLoc then localTraitImplOk := localTraitImplOk + 1
    | .error err =>
      traitImplErrors := traitImplErrors.push { isLocal := isLoc, itemName := impl.itemMeta.name, message := err }

  let mut globals : Array PolyGlobalDecl := #[]
  let mut vtables : Array PolyVTableDecl := #[]
  let mut totalGlobalDecls : Nat := 0
  let mut localGlobalDecls : Nat := 0
  let mut globalOk : Nat := 0
  let mut localGlobalOk : Nat := 0
  let mut globalErrors : Array AuditEvent := #[]
  let mut krate := krate
  match runIsolated st (synthesizeGlobalValueInits krate ti.ptrSize) with
  | .ok (k', st') =>
    krate := k'
    st := st'
  | .error err =>
    globalErrors := globalErrors.push {
      isLocal := false
      itemName := "<synthesizeGlobalValueInits>"
      message := err
    }
  for gOpt in krate.globalDecls do
    let some g := gOpt | continue
    let isLoc := g.itemMeta.isLocal
    totalGlobalDecls := totalGlobalDecls + 1
    if isLoc then localGlobalDecls := localGlobalDecls + 1
    let act : LowerM PolyGlobalDecl := lowerPolyGlobalDecl krate ti g
    match runIsolated st act with
    | .ok (decl, st') =>
      st := st'
      globals := globals.push decl
      globalOk := globalOk + 1
      if isLoc then localGlobalOk := localGlobalOk + 1
    | .error err =>
      globalErrors := globalErrors.push { isLocal := isLoc, itemName := g.itemMeta.name, message := err }
    if g.isVTable then
      if let some sty := g.vtableSelfTy then
        match runIsolated st (lowerVTableDecl krate ti.ptrSize g sty) with
        | .ok (vt, st') =>
          st := st'
          vtables := vtables.push vt
        | .error err =>
          globalErrors := globalErrors.push { isLocal := isLoc, itemName := g.itemMeta.name, message := err }

  let mut functions : Array (Bool × PolyFunction) := #[]
  let mut skippedFns : Array (Nat × String × Bool × String) := #[]
  let mut startFn : Option Nat := if krate.hasEntryPointField then krate.entryPoint? else none
  let mut totalFunDecls : Nat := 0
  let mut localFunDecls : Nat := 0
  let mut funBodyless : Nat := 0
  let mut localFunBodyless : Nat := 0
  let mut funSynthesized : Nat := 0
  let mut localFunSynthesized : Nat := 0
  let mut funOk : Nat := 0
  let mut localFunOk : Nat := 0
  let mut funOkSafe : Nat := 0
  let mut funOkUnsafe : Nat := 0
  let mut funErrors : Array AuditEvent := #[]
  let mut failedFunIds : Std.HashSet Nat := {}
  let hasCustomGlobalAlloc := crateHasCustomGlobalAllocator krate
  let hasCustomAllocErr := crateHasCustomAllocErrorHandler krate
  for fOpt in krate.funDecls do
    let some fd := fOpt | continue
    let isLoc := fd.itemMeta.isLocal
    totalFunDecls := totalFunDecls + 1
    if isLoc then localFunDecls := localFunDecls + 1
    if !krate.hasEntryPointField && isLoc && fd.itemMeta.name == s!"{krate.crateName}::main" && startFn.isNone then
      startFn := some fd.id
    let isSynth := (recognizeSynth fd hasCustomGlobalAlloc hasCustomAllocErr false (some krate)).isSome
    match runIsolated st (lowerFunction krate ti.ptrSize fd hasCustomGlobalAlloc hasCustomAllocErr) with
    | .ok (some pf, st') =>
      st := st'
      functions := functions.push (isLoc, pf)
      if isSynth then
        funSynthesized := funSynthesized + 1
        if isLoc then localFunSynthesized := localFunSynthesized + 1
      funOk := funOk + 1
      if isLoc then localFunOk := localFunOk + 1
      if pf.safety == .Safe then funOkSafe := funOkSafe + 1
      else funOkUnsafe := funOkUnsafe + 1
    | .ok (none, st') =>
      st := st'
      funBodyless := funBodyless + 1
      if isLoc then localFunBodyless := localFunBodyless + 1
      let reason :=
        if fd.itemMeta.isExtern then
          s!"out-of-scope: ffi-extern: extern `{fd.itemMeta.name}`"
        else if isRealCoreItem krate fd.itemMeta && fd.itemMeta.name.startsWith "core::core_arch::" then
          s!"out-of-scope: core-arch: `{fd.itemMeta.name}`"
        else if let some iname := fd.intrinsicName then
          if iname.startsWith "simd_" then
            s!"out-of-scope: simd: bodyless SIMD intrinsic `{iname}`"
          else if iname.startsWith "atomic_" then
            s!"out-of-scope: atomic-unsupported: bodyless atomic intrinsic `{iname}`"
          else if iname == "type_id" || iname == "type_name" then
            s!"out-of-scope: type-id: bodyless intrinsic `{iname}`"
          else if iname.startsWith "volatile_" then
            s!"out-of-scope: volatile: bodyless volatile intrinsic `{iname}`"
          else
            s!"out-of-scope: unmodelled-intrinsic: bodyless intrinsic `{iname}`"
        else if isRealCoreItem krate fd.itemMeta &&
            (fd.itemMeta.name == "core::any::type_name" ||
             fd.itemMeta.name.startsWith "core::any::TypeId::") then
          s!"out-of-scope: type-id: `{fd.itemMeta.name}`"
        else if (isRealStdItem krate fd.itemMeta && (
            fd.itemMeta.name.startsWith "std::sys::" ||
            fd.itemMeta.name.startsWith "std::os::" ||
            fd.itemMeta.name.startsWith "std::rt::" ||
            fd.itemMeta.name.startsWith "std::thread::" ||
            fd.itemMeta.name.startsWith "std::process::" ||
            fd.itemMeta.name.startsWith "std::net::" ||
            fd.itemMeta.name.startsWith "std::fs::" ||
            fd.itemMeta.name.startsWith "std::io::stdio::" ||
            fd.itemMeta.name.startsWith "std::time::" ||
            fd.itemMeta.name.startsWith "std::panicking::" ||
            fd.itemMeta.name.startsWith "std::panic::" ||
            fd.itemMeta.shortName == "__rust_start_panic" ||
            fd.itemMeta.shortName == "__rust_panic_cleanup" ||
            fd.itemMeta.shortName == "catch_unwind")) ||
            (!fd.itemMeta.isLocal &&
             (fd.itemMeta.crateRoot == "panic_unwind" ||
              fd.itemMeta.crateRoot == "panic_abort") &&
             (fd.itemMeta.shortName == "__rust_start_panic" ||
              fd.itemMeta.shortName == "__rust_panic_cleanup")) then
          s!"out-of-scope: std-runtime: `{fd.itemMeta.name}`"
        else
          "no MIR body (missing Charon extraction)"
      skippedFns := skippedFns.push (fd.id, fd.itemMeta.name, true, reason)
    | .error err =>
      failedFunIds := failedFunIds.insert fd.id
      funErrors := funErrors.push { isLocal := isLoc, itemName := fd.itemMeta.name, message := err }
      skippedFns := skippedFns.push (fd.id, fd.itemMeta.name, false, err)

  if krate.hasEntryPointField then
    if let some epId := krate.entryPoint? then
      if ((krate.funDecls[epId]?).join).isNone then
        startFn := none
      else if !functions.any (fun (_, pf) => pf.id == epId) then
        startFn := none
        if !failedFunIds.contains epId then
          let epFd? := (krate.funDecls[epId]?).join
          let epName := (epFd?.map (·.itemMeta.name)).getD s!"<entry_point#{epId}>"
          let epLoc := (epFd?.map (·.itemMeta.isLocal)).getD true
          funErrors := funErrors.push {
            isLocal := epLoc
            itemName := epName
            message := s!"out-of-scope: non-unit-main: crate entry_point FunDecl #{epId} is missing or bodyless"
          }
  else
    if let some epId := startFn then
      if !functions.any (fun (_, pf) => pf.id == epId) then
        startFn := none

  let maxFid := Nat.max krate.funDecls.size (functions.foldl (fun m (_, pf) => Nat.max m pf.id) 0)
  match runIsolated st (synthesizeDiscriminantIntTraitImpls krate ti.ptrSize traits traitImpls maxFid (functions.map Prod.snd)) with
  | .ok ((traitImpls', extraDiscFns), stSynth) =>
    st := stSynth
    traitImpls := traitImpls'
    functions := functions ++ extraDiscFns.map (false, ·)
  | .error err =>
    traitImplErrors := traitImplErrors.push {
      isLocal := false
      itemName := "<synthesizeDiscriminantIntTraitImpls>"
      message := err
    }

  -- Mirror `lowerCrateToPoly`: collect rustc-certified `NoopDestruct` witnesses from
  -- `TypeDecl.monoLayouts` before oracle filtering (`R18-L1`).
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    for (g, _) in td.monoLayouts do
      for tr in g.traitRefs do
        match (recordNoopDestructTraitRef krate tr).run st with
        | .ok (_, nxt) => st := nxt
        | .error err =>
          adtErrors := adtErrors.push { isLocal := td.itemMeta.isLocal, itemName := td.itemMeta.name, message := err }
  let ((oracle, oracleStats), st') :=
    (buildConcreteOracleAudit (m := StateM LowerState) krate ti fun tr => do
      let cur ← get
      match (lowerTraitRef krate ti.ptrSize tr).run cur with
      | .ok (id, nxt) =>
        set nxt
        return .ok id
      | .error err => return .error err).run st
  st := st'

  let unsupFlags := computeUnsupportedTyFlags st.polyTypes
  let mut funOkHasUnsupportedLocalTy : Nat := 0
  let mut localFunOkHasUnsupportedLocalTy : Nat := 0
  for (isLoc, pf) in functions do
    if pf.locals.any (fun (_, tid) => unsupFlags.getD tid false) then
      funOkHasUnsupportedLocalTy := funOkHasUnsupportedLocalTy + 1
      if isLoc then localFunOkHasUnsupportedLocalTy := localFunOkHasUnsupportedLocalTy + 1

  let mut unsupportedPolyTys : Array String := #[]
  for d in st.polyTypes do
    if let .Unsupported msg := d then
      unsupportedPolyTys := unsupportedPolyTys.push msg
  let mut unsupportedTraitRefs : Array String := #[]
  for d in st.traitRefs do
    if let .Unsupported msg := d then
      unsupportedTraitRefs := unsupportedTraitRefs.push msg

  let hasPointeeOnly := oracle.entries.any (·.pointeeOnly)
  let hasTypeErasedRawMem := (globals ++ st.rawMemGlobals).any (fun g => g.isTypeErasedRawMem)
  let rustcOracleEntries : List MiniRust.Poly.OracleEntry :=
    if hasTypeErasedRawMem then
      oracle.entries.filter fun re => !re.isCycleStub && !re.isCycleScratch
    else []
  let rawBundle : PolyBundle := {
    crateName := krate.crateName
    targetTriple := ti.triple
    targetPtrBytes := ti.ptrSize
    cEnumMinBytes := ti.cEnumSmallestBytes
    polyTypes := st.polyTypes
    monoTypes := #[]
    traitRefs := st.traitRefs
    oracle
    adts
    traits
    traitImpls
    globals := globals ++ st.rawMemGlobals
    vtables
    functions := functions.map Prod.snd ++ st.synthPromotedFns
    skippedFns
    startFn
    hasPointeeOnly
    noopDestructAdtIds := st.noopDestructAdtIds
    rustcOracleEntries
  }
  let (curBundle, synthesizedOracleEntries, hasReprOk, localHasReprOk,
      hasReprFrontierOk, localHasReprFrontierOk, hasReprErrors, oracleConflictError) :=
    completeAndVerifyAuditOracle T krate rawBundle

  let mut localFunIds : Std.HashSet Nat := {}
  for (isLoc, pf) in functions do
    if isLoc then
      localFunIds := localFunIds.insert pf.id
  let monoAudit : MiniRust.Poly.MonoRootAuditReport :=
    if runMonoAudit then
      MiniRust.Poly.auditMonoRoots T curBundle localFunIds
        (completeOracle? := fun b rootId =>
          match MiniRust.Poly.completeBundleOracle? T { b with startFn := some rootId }
              (fuel := 8000) (skipInitialVerify := true) (bestEffort := true) with
          | .ok b' => some { b' with startFn := b.startFn }
          | .error _ => none)
        (completeAtKey? := fun b key => MiniRust.Poly.completeFunKeyOracle? T b key)
    else {}

  let layoutsOnlyOk :=
    adtErrors.isEmpty && traitImplErrors.isEmpty && globalErrors.isEmpty &&
    oracleStats.errors.isEmpty && oracleConflictError.isNone && hasReprErrors.isEmpty
  let fullImportOk := !krate.hasErrors && layoutsOnlyOk && funErrors.isEmpty
  let report : CrateAuditReport := {
    crateName := krate.crateName
    charonVersion := krate.charonVersion
    hasCharonErrors := krate.hasErrors
    hasDefaultSpecialization := krate.hasDefaultSpecialization
    targetTriple := ti.triple
    hasStartFn := startFn.isSome
    totalTypeDecls
    localTypeDecls
    adtOk
    localAdtOk
    adtErrors
    totalTraitDecls := traits.size
    totalTraitImpls
    localTraitImpls
    traitImplOk
    localTraitImplOk
    traitImplErrors
    totalGlobalDecls
    localGlobalDecls
    globalOk
    localGlobalOk
    globalErrors
    totalFunDecls
    localFunDecls
    funBodyless
    localFunBodyless
    funSynthesized
    localFunSynthesized
    funOk
    localFunOk
    funOkSafe
    funOkUnsafe
    funOkHasUnsupportedLocalTy
    localFunOkHasUnsupportedLocalTy
    funErrors
    totalPolyTys := st.polyTypes.size
    unsupportedPolyTys
    totalTraitRefs := st.traitRefs.size
    unsupportedTraitRefs
    oracleStats
    oracleEntryCount := curBundle.oracle.entries.length
    synthesizedOracleEntries
    oracleConflictError
    hasReprOk
    localHasReprOk
    hasReprFrontierOk
    localHasReprFrontierOk
    hasReprErrors
    monoAudit
    layoutsOnlyOk
    fullImportOk
  }
  return (report, curBundle, localFunIds)

/-- Non-fail-fast corpus audit of a parsed Charon `LLBC.Crate`: lowers every ADT, trait impl,
    global, and function independently, builds the concrete oracle tracking skipped/frontier
    instantiations, and checks `HasRepr` on every emitted oracle entry. -/
@[nospecialize] def auditLlbcCrate (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) : Except String CrateAuditReport := do
  let (report, _, _) ← auditLlbcCrateWithBundle T krate targetTriple? true
  return report


end MiniRust.LLBC
