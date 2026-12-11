import LLBC.Import.Oracle
import LLBC.Import.Lower
import PolyMiniRust.Monomorphize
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
  TraitParentWitness DynAssocVal normDynAssocs ReprCNicheTree normNicheTrees tySizeBytes? tyLayoutInhabited tyHasEnum
  computeReprCEnumNicheTree computeMultiNicheEnumTree
  NominalTyKey DynTraitArgKey normDynAssocArgKeys normDynAssocValKeys
  normDynAssocArgKeysList normDynAssocValKeysList lookupDynAssocWithArgs? normRawMarkers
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

private def synthSizedTupleRawLayoutAudit? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (g : GenericArgs) (fuel : Nat := 32) (allowFloat : Bool := false) : Option RawLayout :=
  match td.kind with
  | .Struct fs =>
    match (do
      let mut off : Nat := 0
      let mut maxAl : Nat := 1
      let mut fieldOffsets : List (Option Nat) := []
      for f in fs do
        let fty := substTy g f.ty
        match ← monoLayoutStrategy? krate ti fty fuel (allowFloat := allowFloat) with
        | .Sized fsz fal =>
          let al := fal.bytes.toNat
          let fOff := if al == 0 then off else ((off + al - 1) / al) * al
          fieldOffsets := fieldOffsets ++ [some fOff]
          off := fOff + fsz.bytes.toNat
          maxAl := max maxAl al
        | _ => throw "unsized"
      let totalSz := if maxAl == 0 then off else ((off + maxAl - 1) / maxAl) * maxAl
      return {
        size := some totalSz
        align := some maxAl
        discriminator := none
        inhabited := .True
        variantLayouts := [some { fieldOffsets, inhabited := .True, tagger := [] }]
        unionChunks := none
        repr := {}
      } : Except String RawLayout) with
    | .ok lay => some lay
    | .error _ => none
  | _ => none

private def collectRefTuplesTyAudit (krate : Crate) (ty : Ty) (fuel : Nat := 10) :
    List (TypeDeclId × GenericArgs) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match ty with
    | .Adt ref =>
      let sub := ref.generics.types.flatMap (collectRefTuplesTyAudit krate · fuel')
      if (getTypeDecl? krate ref.id).map (·.itemMeta.isBuiltinTuple) == some true &&
          !ref.generics.types.isEmpty then
        (ref.id, ref.generics) :: sub
      else sub
    | .Ref p _ _ | .RawPtr p _ | .Slice p | .Array p _ | .Pattern p _ | .PtrMetadata p =>
      collectRefTuplesTyAudit krate p fuel'
    | _ => []

/-- Non-fail-fast variant of `buildConcreteOracle` that records every verified, frontier,
    skipped (`isSkippableMonoErr`), and hard-error instantiation for corpus auditing. -/
def buildConcreteOracleAudit {m : Type → Type} [Monad m]
    (krate : Crate) (ti : TargetInfo)
    (internTraitRef : TraitRef → m (Except String TraitRefId)) :
    m (LayoutOracle × OracleAuditStats) := do
  let hasReprC := krateHasReprCEnum krate
  let mut extraTupleMap : Std.HashMap TypeDeclId (List GenericArgs) := {}
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    for (g, _) in td.monoLayouts do
      for t in g.types do
        for (tupId, tupG) in collectRefTuplesTyAudit krate t do
          let prev := extraTupleMap.getD tupId []
          if !prev.any (fun pg => pg.types == tupG.types) then
            extraTupleMap := extraTupleMap.insert tupId (prev ++ [tupG])
  let mut entriesRev : List OracleEntry := []
  let mut stats : OracleAuditStats := {}
  let insertEntry (isLoc : Bool) (nm : String) (e : OracleEntry)
      (rev : List OracleEntry) (st : OracleAuditStats) :
      List OracleEntry × OracleAuditStats :=
    let sameKey (cur : OracleEntry) : Bool :=
      cur.matchesKey e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs
        e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys
        e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers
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
      | .Opaque => !td.isUnsafeWrapper
      | _ => false
    let allowPointeeFrontier := match td.kind with
      | .Struct _ | .Union _ | .Enum _ => true
      | .Opaque => !td.isUnsafeWrapper
      | _ => false
    let baseInstances : List (GenericArgs × RawLayout) :=
      if !td.hasNonLtParams then
        match td.layouts.find? (fun p => p.1 == ti.triple) with
        | some (_, lay) => [({ types := [], constGenerics := [], traitRefs := [] }, lay)]
        | none => []
      else
        td.monoLayouts.filterMap fun (g, ls) =>
          (ls.find? (fun p => p.1 == ti.triple)).map fun (_, lay) => (g, lay)
    let instances : List (GenericArgs × RawLayout) :=
      if td.itemMeta.isBuiltinTuple then
        let extras := (extraTupleMap.getD td.id []).filterMap fun eg =>
          if baseInstances.any (fun (bg, _) => bg.types == eg.types) then none
          else (synthSizedTupleRawLayoutAudit? krate ti td eg).map (eg, ·)
        baseInstances ++ extras
      else baseInstances
    if instances.isEmpty then
      stats := { stats with
        skippedTypeDeclsNoLayout := stats.skippedTypeDeclsNoLayout + 1
        localSkippedTypeDeclsNoLayout := stats.localSkippedTypeDeclsNoLayout + (if isLoc then 1 else 0) }
      continue
    for (g, rawLay) in instances do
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
      match checkBoxAllocsInAdt? krate ti td g with
      | .ok () => pure ()
      | .error err =>
        if isSkippableMonoErr err then
          stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := err } }
          continue
        else pure ()
      let (typeArgs, typeArgPointees, typeArgPo, typeArgNt, typeArgDa, typeArgDaArgKeys, typeArgDaValKeys, typeArgNomKeys, typeArgRawMarkers, forcedErr?) ←
        match lowerInstanceTypeArgsWithRetry? krate ti td hasReprC g.types allowPointeeFrontier with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"type arg: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to lower type args for `{nm}` (#{td.id}): {err}" } }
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
      let (resolvedTraitArgs, resolvedTraitWitnesses) ←
        match g.traitRefs.mapM (monoResolvedTraitRefWithWitness? krate ti) with
        | .ok pairs =>
          pure (pairs.map Prod.fst, TraitParentWitness.normList (pairs.map Prod.snd))
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " ||
             err.startsWith "unsupported ItemClause" || err.startsWith "unsupported TraitRef:" then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"trait arg: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to resolve trait args for `{nm}` (#{td.id}): {err}" } }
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
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            resolvedTraitArgWitnesses := resolvedTraitWitnesses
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
      else if let some err := forcedErr? then
        match monoWitnessTy? krate ti selfTy (overrideLay? := some rawLay),
              monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) (allowFloat := true) with
        | .ok witnessTy, .ok (pi, ms) =>
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            resolvedTraitArgWitnesses := resolvedTraitWitnesses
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
        | .error piErr, _ | _, .error piErr =>
          if isSkippableMonoErr piErr || piErr.startsWith "frontier pointee: " then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"PointeeInfo: {piErr}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to compute witness/PointeeInfo for `{nm}` (#{td.id}): {piErr}" } }
      else
        match monoTy? krate ti selfTy (overrideLay? := some rawLay),
              monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok mty, .ok (pi, ms) =>
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            resolvedTraitArgWitnesses := resolvedTraitWitnesses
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
                name := nm
                typeArgs
                typeArgPointees
                typeArgPointeeOnly := typeArgPo
                typeArgNicheTrees := typeArgNt
                typeArgDynAssocs := typeArgDa
                typeArgDynAssocArgKeys := typeArgDaArgKeys
                typeArgDynAssocValKeys := typeArgDaValKeys
                typeArgNominalKeys := typeArgNomKeys
                typeArgRawMarkers
                constArgs
                traitRefs := trIds
                resolvedTraitArgs
                resolvedTraitArgWitnesses := resolvedTraitWitnesses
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
                name := nm
                typeArgs
                typeArgPointees
                typeArgPointeeOnly := typeArgPo
                typeArgNicheTrees := typeArgNt
                typeArgDynAssocs := typeArgDa
                typeArgDynAssocArgKeys := typeArgDaArgKeys
                typeArgDynAssocValKeys := typeArgDaValKeys
                typeArgNominalKeys := typeArgNomKeys
                typeArgRawMarkers
                constArgs
                traitRefs := trIds
                resolvedTraitArgs
                resolvedTraitArgWitnesses := resolvedTraitWitnesses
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
  return ({ entries := normalizeOmittedPointeeTypeArgs krate entriesRev.reverse }, stats)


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
  containsSubstr err "float F32" ||
  containsSubstr err "float F64" ||
  containsSubstr err "Coroutine" ||
  containsSubstr err "InlineAsm"

structure MonoRootAuditReport where
  rootsTotal : Nat := 0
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

/-- Exhaustive, incremental, TCB-verified monomorphization audit over all monomorphic local
    functions in `bundle`. Each root is monomorphized transactionally and checked with TCB
    `Function.checkWf` (plus newly materialized globals and vtables) before committing to the
    accumulated `Program`, followed by a final TCB `Program.checkWf` on the full program. -/
def auditMonoRoots (T : Type) [Target T] (bundle : PolyBundle)
    (localFunIds : Std.HashSet Nat)
    (perRootFuel : Nat := 4000) (maxRoots : Nat := 5000)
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
    let roots := if allCandidates.size > maxRoots then allCandidates.extract 0 maxRoots else allCandidates
    let rootsTotal := roots.size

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

      let mut completedThisRoot := false
      let mut triedAtKeys : List MonoKey := []
      let maxOracleRetries : Nat := 64
      for attempt in [0:maxOracleRetries] do
        let rootFnName : FnName := ⟨mkName goodNextFnId⟩
        let mut st : MonoState := {
          worklist := [(rootKey, rootFnName)]
          assigned := (rootKey, rootFnName) :: goodAssigned
          assignedByFun := goodAssignedByFun.insert pf.id ((rootKey, rootFnName) :: goodAssignedByFun.getD pf.id [])
          functions := SpecMap.empty
          nextFnId := goodNextFnId + 1
          usedGlobals := []
          vtableAssigned := goodVtableAssigned
          synthVTables := goodSynthVTables
          builtinSizedVTables := goodBuiltinSizedVTables
          dropShims := goodDropShims
          vtableMethodShims := goodVtableMethodShims
          superGetters := goodSuperGetters
          vtables := goodVtables
          nextVTableId := goodNextVTableId
          dynTrampolines := goodDynTrampolines
          builtinCopyClones := goodBuiltinCopyClones
          staticGlobalGetters := goodStaticGlobalGetters
          staticInitLockGlobal? := goodStaticInitLockGlobal?
          staticInitData := goodStaticInitData
          staticInitAddrs := goodStaticInitAddrs
          constInitCaches := goodConstInitCaches
          nextPromotedGlobalId := goodNextPromotedGlobalId
          warnings := []
        }
        let mut deltaFns : List (FnName × Function) := []
        let mut monoErr? : Option String := none
        let mut lastFailedKey? : Option MonoKey := none

        for _ in [0:perRootFuel] do
          match st.worklist with
          | [] => break
          | (key, fname) :: rest =>
            st := { st with worklist := rest }
            if (goodAssignedByFun.getD key.funId []).any (fun p => p.1 == key) then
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
            match instantiatePolyFunction? T curBundle pfun key st with
            | .ok (fn, st') =>
              st := st'
              deltaFns := (fname, fn) :: deltaFns
            | .error err =>
              if !err.startsWith "LayoutOracle missing" then
                failedKeys := failedKeys.insert key.funId ((key, err) :: failedKeys.getD key.funId [])
              else
                lastFailedKey? := some key
              monoErr? := some err
              break

        if monoErr?.isNone && !st.worklist.isEmpty then
          monoErr? := some s!"monomorphize exceeded per-root fuel {perRootFuel}"

        let mut deltaGlobals : List (GlobalName × Global) := []
        let mut deltaGlobalIds : List Nat := []
        if monoErr?.isNone then
          let mut gQueue : List Nat := st.usedGlobals.filter (fun gid => !goodGlobalIds.contains gid)
          let mut seenNew : Std.HashSet Nat := {}
          for gid in gQueue do
            seenNew := seenNew.insert gid
          let mut newGlobalsToCheck : List PolyGlobalDecl := []
          for _ in [0:curBundle.globals.size + 1] do
            match gQueue with
            | [] => break
            | gid :: rest =>
              gQueue := rest
              let some g := globalMap.get? gid
                | monoErr? := some s!"missing global {gid}"
                  break
              newGlobalsToCheck := g :: newGlobalsToCheck
              for r in g.relocations do
                if !goodGlobalIds.contains r.globalId && !seenNew.contains r.globalId then
                  seenNew := seenNew.insert r.globalId
                  gQueue := r.globalId :: gQueue
          if monoErr?.isNone then
            for g in newGlobalsToCheck do
              match materializeGlobal? T curBundle g true with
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

        if let some err := monoErr? then
          if attempt + 1 < maxOracleRetries && err.startsWith "LayoutOracle missing" then
            let mut retried := false
            if let some fk := lastFailedKey? then
              if !triedAtKeys.any (· == fk) then
                triedAtKeys := fk :: triedAtKeys
                let b1 := completeAtKey? curBundle fk
                if b1.oracle.entries.length > curBundle.oracle.entries.length then
                  curBundle := b1
                  retried := true
            if retried then
              continue
            if !completedThisRoot then
              if let some b' := completeOracle? curBundle pf.id then
                curBundle := b'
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
            let deltaAssigned := (st.assigned.take (st.assigned.length - goodAssigned.length)).reverse
            goodFunctions := candFunctions
            goodGlobals := candGlobals
            for gid in deltaGlobalIds do
              goodGlobalIds := goodGlobalIds.insert gid
            goodVtables := st.vtables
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
            goodStaticInitLockGlobal? := st.staticInitLockGlobal?
            goodStaticInitData := st.staticInitData
            goodStaticInitAddrs := st.staticInitAddrs
            goodConstInitCaches := st.constInitCaches
            goodNextFnId := st.nextFnId
            goodNextVTableId := st.nextVTableId
            goodNextPromotedGlobalId := st.nextPromotedGlobalId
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
    let (finalProgramWfOk, finalProgramWfError) :=
      match Program.checkWf T finalProg with
      | .ok () => (true, none)
      | .error err => (false, some err)
    return {
      rootsTotal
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
        | .Slice e | .Ref _ e | .RawPtr e | .PtrMetadata e | .DynMetadata e | .Pattern e _ => getFlag flags e
        | .Box e alloc? => getFlag flags e || (alloc?.map (getFlag flags) |>.getD false)
        | .Adt _ ts cs _ => ts.any (getFlag flags) || cs.any (constUnsup flags)
        | .TraitType _ _ ts cs _ => ts.any (getFlag flags) || cs.any (constUnsup flags)
        | _ => false
      flags := flags.push u
    return flags

private def sameOracleEntry (a b : MiniRust.Poly.OracleEntry) : Bool :=
  a.matchesKey b.declId b.typeArgs b.constArgs b.typeArgPointees b.resolvedTraitArgs
    b.typeArgPointeeOnly b.typeArgNicheTrees b.typeArgDynAssocs b.typeArgDynAssocArgKeys
    b.typeArgDynAssocValKeys b.typeArgNominalKeys b.typeArgRawMarkers &&
  a.monoTy == b.monoTy &&
  a.pointeeInfo == b.pointeeInfo &&
  a.pointeeOnly == b.pointeeOnly &&
  (!a.pointeeOnly || a.pointeeFieldOffsets? == b.pointeeFieldOffsets?) &&
  a.rawUnpin? == b.rawUnpin? &&
  a.rawUnsafeUnpin? == b.rawUnsafeUnpin? &&
  a.freezeExact? == b.freezeExact? &&
  a.unpinExact? == b.unpinExact? &&
  a.unsafeUnpinExact? == b.unsafeUnpinExact? &&
  a.markerTraitsExact == b.markerTraitsExact &&
  a.isCycleStub == b.isCycleStub &&
  a.isCycleScratch == b.isCycleScratch

@[nospecialize] private def completeAndVerifyAuditOracle (T : Type) [Target T]
    (krate : Crate) (bundle : PolyBundle) :
    PolyBundle × Nat × Nat × Nat × Nat × Nat × Array AuditEvent × Option String := Id.run do
  let stubProg := MiniRust.Poly.traitsStubProgram bundle
  let origEntries := bundle.oracle.entries
  let mut curBundle := bundle
  let mut synthesizedOracleEntries : Nat := 0
  let mut hasReprOk : Nat := 0
  let mut localHasReprOk : Nat := 0
  let mut hasReprFrontierOk : Nat := 0
  let mut localHasReprFrontierOk : Nat := 0
  let mut hasReprErrors : Array AuditEvent := #[]
  let mut erroredOrig : List MiniRust.Poly.OracleEntry := []
  for e in origEntries do
    let isLoc := ((getTypeDecl? krate e.declId).map (·.itemMeta.isLocal)).getD false
    match MiniRust.Poly.checkOracleEntryHasRepr T stubProg curBundle e with
    | .ok () => pure ()
    | .error msg =>
      if msg.startsWith "LayoutOracle missing entry for Adt " then
        match MiniRust.Poly.completeMissingDepsForEntry? T stubProg curBundle e with
        | .ok (b', _) =>
          match MiniRust.Poly.checkOracleEntryHasRepr T stubProg b' e with
          | .ok () =>
            curBundle := b'
          | .error msg2 =>
            erroredOrig := e :: erroredOrig
            hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := e.name, message := msg2 }
        | .error synthErr =>
          erroredOrig := e :: erroredOrig
          hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := e.name, message := s!"{msg} (synthesis failed: {synthErr})" }
      else
        erroredOrig := e :: erroredOrig
        hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := e.name, message := msg }
  curBundle := curBundle.withFreshClosures
  for se in curBundle.oracle.entries do
    let isLoc := ((getTypeDecl? krate se.declId).map (·.itemMeta.isLocal)).getD false
    if se.isCycleStub || se.isCycleScratch then
      hasReprErrors := hasReprErrors.push {
        isLocal := isLoc
        itemName := se.name
        message := "completeOracleEntries? internal error: leaked cycle stub/scratch oracle entry"
      }
    else if !origEntries.any (sameOracleEntry · se) then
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
    else if !erroredOrig.any (sameOracleEntry · se) then
      if se.pointeeOnly then
        hasReprFrontierOk := hasReprFrontierOk + 1
        if isLoc then localHasReprFrontierOk := localHasReprFrontierOk + 1
      else
        hasReprOk := hasReprOk + 1
        if isLoc then localHasReprOk := localHasReprOk + 1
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

/-- Non-fail-fast corpus audit of a parsed Charon `LLBC.Crate`: lowers every ADT, trait impl,
    global, and function independently, builds the concrete oracle tracking skipped/frontier
    instantiations, and checks `HasRepr` on every emitted oracle entry. -/
@[nospecialize] def auditLlbcCrateWithBundle (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) (runMonoAudit : Bool := true) :
    Except String (CrateAuditReport × PolyBundle × Std.HashSet Nat) := do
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
      let kind : PolyAdtKind ← match monoWrapperInner? with
        | some innerLlbcTy => pure (.Struct [← lowerPolyTy krate ti.ptrSize innerLlbcTy])
        | none =>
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
        else td.reprOptions ti.triple ti.ptrSize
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
        else if fd.itemMeta.name.startsWith "core::core_arch::" then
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
        else if fd.itemMeta.name == "core::any::type_name" ||
            fd.itemMeta.name.startsWith "core::any::TypeId::" then
          s!"out-of-scope: type-id: `{fd.itemMeta.name}`"
        else if fd.itemMeta.name.startsWith "std::sys::" ||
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
            fd.itemMeta.shortName == "catch_unwind" then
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
      if !functions.any (fun (_, pf) => pf.id == epId) then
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
  | .error _ => pure ()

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

  let reprCEnumClosure := MiniRust.Poly.computeReprCEnumClosure st.polyTypes adts
  let hasReprCEnum := !reprCEnumClosure.isEmpty
  let pointeeOnlyClosure := MiniRust.Poly.computePointeeOnlyClosure st.polyTypes adts oracle
  let hasPointeeOnly := !pointeeOnlyClosure.isEmpty
  let bundle : PolyBundle := {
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
    functions := functions.map Prod.snd
    skippedFns
    startFn
    hasReprCEnum
    reprCEnumClosure
    hasPointeeOnly
    pointeeOnlyClosure
    noopDestructAdtIds := st.noopDestructAdtIds
    dynExtraMarkers := st.dynExtraMarkers.toList
  }
  let (curBundle, synthesizedOracleEntries, hasReprOk, localHasReprOk,
      hasReprFrontierOk, localHasReprFrontierOk, hasReprErrors, oracleConflictError) :=
    completeAndVerifyAuditOracle T krate bundle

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
  let fullImportOk := layoutsOnlyOk && funErrors.isEmpty
  let report : CrateAuditReport := {
    crateName := krate.crateName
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
