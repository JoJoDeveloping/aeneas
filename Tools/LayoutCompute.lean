import PolyMiniRust.HasRepr
import PolyMiniRust.Resolve
import Tools.Monomorphize
import LLBC.Import.Lower

/-!
# Certified 3-Tier ADT Layout Solver (`Tools.LayoutCompute`)

Non-TCB fallback layout solver moved out of `tcb/`: every synthesized `OracleEntry`
is checked by `tcb/PolyMiniRust/HasRepr.lean` (`verifyFixedOracle` / `checkBundleOracle`),
so soundness does not depend on this synthesizer.

Implements the 3-tier layout finding policy:
1. **Fixed by `rustc` (`bundle.oracle`):** keep `rustc`'s recorded layouts.
2. **Deterministic `#[repr(...)]` (`computeDeterministicLayout?`):** compute exact
   Rust Reference layouts for `repr(transparent)`, `repr(C)`, and `repr(prim)` enums.
3. **`repr(Rust)` fallback (`clientOracle` → `synthesizeFallbackLayout?`):** accept
   a `HasRepr`-checked `clientOracle` entry or synthesize a canonical `HasRepr`-valid layout.
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  Discriminator Variant Ty TupleHeadLayout Program TraitName TraitMethodName Offset Target)

private def withOracleEntries (b : PolyBundle) (entries : List OracleEntry) : PolyBundle :=
  { b with oracle := { entries }, hasPointeeOnly := entries.any (·.pointeeOnly) }

mutual
  def fnDefKeyHasUnknown (fk : FnDefKey) (fuel : Nat := 48) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match fk with
      | .generic => false
      | .fun _ ts _ | .builtin _ ts _ => ts.any (nominalKeyHasUnknown · fuel')
      | .trait _ _ sk? ts _ =>
        (sk?.map (nominalKeyHasUnknown · fuel') |>.getD false) ||
        ts.any (nominalKeyHasUnknown · fuel')

  def nominalKeyHasUnknown (nk : NominalTyKey) (fuel : Nat := 48) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match nk with
      | .unknown => true
      | .int _ _ | .bool | .char | .rawByte | .never | .str
      | .vtablePtr _ | .float _ | .unsupported _ => false
      | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p | .array p _ | .slice p
      | .pattern p _ | .ptrMetadata p => nominalKeyHasUnknown p fuel'
      | .box p a? =>
        nominalKeyHasUnknown p fuel' ||
        (match a? with | some a => nominalKeyHasUnknown a fuel' | none => false)
      | .fnDef fk => fnDefKeyHasUnknown fk fuel'
      | .fnPtr _ ins out? _ =>
        ins.any (nominalKeyHasUnknown · fuel') ||
        (match out? with | some o => nominalKeyHasUnknown o fuel' | none => false)
      | .dynTrait _ _ _ _ _ _ assocs ata =>
        assocs.any (fun (_, _, _, v?) => match v? with | some v => nominalKeyHasUnknown v fuel' | none => false) ||
        ata.any (fun a? => match a? with | some (ts, _) => ts.any (nominalKeyHasUnknown · fuel') | none => false)
      | .adt _ subNoms _ => subNoms.any (nominalKeyHasUnknown · fuel')
end

private def evalMarkerRule? (rule : PolyUnpinRule) (rTys : List ResolvedTy)
    (structural : Option Bool) (getVar : ResolvedTy → Bool) : Option Bool :=
  match rule with
  | .Always b => some b
  | .Structural => structural
  | .IfTypeVars unpinVars sizedVars isNeg =>
    if unpinVars.any (fun v => rTys[v]?.isNone) || sizedVars.any (fun v => rTys[v]?.isNone) then
      none
    else
      let cond :=
        unpinVars.all (fun v => (rTys[v]?.map getVar).getD false) &&
        sizedVars.all (fun v => (rTys[v]?.map (·.pointee.layout.metaKind == .None)).getD false)
      some (if isNeg then !cond else cond)
  | .Unknown => none

private def nominalKeyEntryExact (bundle : PolyBundle) (nk : NominalTyKey) (fuel : Nat := 24)
    (visited : List (Nat × List NominalTyKey × List Int) := []) : Bool × Bool × Bool :=
  match fuel with
  | 0 => (false, false, false)
  | fuel' + 1 =>
    let allT := (true, true, true)
    let allF := (false, false, false)
    let conj3 (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
      (a.1 && b.1, a.2.1 && b.2.1, a.2.2 && b.2.2)
    match nk with
    | .int _ _ | .bool | .char | .rawByte | .never | .str
    | .ref _ _ | .rawPtr _ _ | .nonNull _ | .dynMetadata _ | .vtablePtr _
    | .fnDef _ | .fnPtr _ _ _ _ | .ptrMetadata _ | .dynTrait .. => allT
    | .array e len =>
      if len == 0 then nominalKeyEntryExact bundle e fuel' visited
      else nominalKeyEntryExact bundle e fuel' visited
    | .slice e | .pattern e _ => nominalKeyEntryExact bundle e fuel' visited
    | .box _ none => allT
    | .box _ (some a) => nominalKeyEntryExact bundle a fuel' visited
    | .adt dId subNoms subConsts =>
      match bundle.adts.find? (·.id == dId) with
      | none => allF
      | some subAdt =>
        if subAdt.isPhantomPinned || subAdt.isUnsafePinned || subAdt.isGlobalAlloc then allT
        else if subAdt.isPhantomData then
          let (_, u0, _) := match subNoms[0]? with
            | some a0 => nominalKeyEntryExact bundle a0 fuel' visited
            | none => allT
          (true, u0, true)
        else if subAdt.isBox then
          match subNoms[1]? with
          | some a1 => nominalKeyEntryExact bundle a1 fuel' visited
          | none => allT
        else if subAdt.isUnsafeCell && subAdt.kind == .Opaque then
          match subNoms[0]? with
          | some a0 =>
            let (_, u0, uu0) := nominalKeyEntryExact bundle a0 fuel' visited
            (true, u0, uu0)
          | none => allF
        else if subAdt.isTuple then
          subNoms.foldl (fun acc sn => conj3 acc (nominalKeyEntryExact bundle sn fuel' visited)) allT
        else
          let key := (dId, subNoms, subConsts)
          if visited.contains key then allT
          else
            match bundle.oracle.entries.find? (fun e =>
                !e.isCycleStub && !e.isCycleScratch &&
                e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts) with
            | some e => (e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact)
            | none => allF
    | .float _ | .unsupported _ | .unknown => allF

private def polyTyEntryMarkersExact (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (id : PolyTyId) (fuel : Nat := 16)
    (visited : List (Nat × List NominalTyKey × List Int) := []) : Bool × Bool × Bool :=
  match fuel with
  | 0 => (false, false, false)
  | fuel' + 1 =>
    let allT := (true, true, true)
    let allF := (false, false, false)
    let conj3 (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
      (a.1 && b.1, a.2.1 && b.2.1, a.2.2 && b.2.2)
    match getPolyTy? bundle id with
    | .error _ => allF
    | .ok d =>
      match d with
      | .Int _ _ | .Bool | .Char | .RawByte | .Str | .Never
      | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _ _
      | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ | .DynTrait .. | .Box _ none => allT
      | .Box _ (some allocId) => polyTyEntryMarkersExact T bundle env allocId fuel' visited
      | .Array elem _ | .Slice elem | .Pattern elem _ =>
        polyTyEntryMarkersExact T bundle env elem fuel' visited
      | .TypeVar 0 vid =>
        match env.tyArgs[vid]? with
        | some r => nominalKeyEntryExact bundle r.nominalKey fuel' visited
        | none => allF
      | .TypeVar _ _ => allF
      | .TraitType .. =>
        match resolvePoly? T bundle env id true fuel' with
        | .ok r => nominalKeyEntryExact bundle r.nominalKey fuel' visited
        | .error _ => allF
      | .Adt declId tArgs cArgs trArgs =>
        match findAdt? bundle declId with
        | .error _ => allF
        | .ok fAdt =>
          if fAdt.isPhantomPinned || fAdt.isUnsafePinned || fAdt.isGlobalAlloc then allT
          else if fAdt.isPhantomData then
            let (_, u0, _) := match tArgs[0]? with
              | some a0 => polyTyEntryMarkersExact T bundle env a0 fuel' visited
              | none => allT
            (true, u0, true)
          else if fAdt.isBox then
            match tArgs[1]? with
            | some a1 => polyTyEntryMarkersExact T bundle env a1 fuel' visited
            | none => allT
          else if fAdt.isUnsafeCell && fAdt.kind == .Opaque then
            match tArgs[0]? with
            | some a0 =>
              let (_, u0, uu0) := polyTyEntryMarkersExact T bundle env a0 fuel' visited
              (true, u0, uu0)
            | none => allF
          else
            match fAdt.kind with
            | .Alias inner =>
              match tArgs.mapM (resolvePoly? T bundle env · true fuel'),
                    cArgs.mapM (resolveConstInt? T bundle env · fuel'),
                    trArgs.mapM (resolveTraitRef? T bundle env · fuel') with
              | .ok rTys, .ok mCs, .ok rTrs =>
                polyTyEntryMarkersExact T bundle { tyArgs := rTys, constArgs := mCs, traitArgs := rTrs } inner fuel' visited
              | _, _, _ => allF
            | _ =>
              match tArgs.mapM (evalNominalTyKey? T bundle env · fuel'),
                    cArgs.mapM (resolveConstInt? T bundle env · fuel'),
                    trArgs.mapM (evalTraitArgKey? T bundle env · fuel') with
              | .ok nks, .ok mCs, .ok trKs =>
                match bundle.oracle.lookup? declId nks mCs trKs with
                | some e => (e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact)
                | none =>
                  if fAdt.isTuple then
                    tArgs.foldl (fun acc t => conj3 acc (polyTyEntryMarkersExact T bundle env t fuel' visited)) allT
                  else allF
              | _, _, _ => allF
      | .Unsupported msg =>
        if msg.startsWith "out-of-scope: float:" ||
            msg.startsWith "out-of-scope: abi:" ||
            msg.startsWith "out-of-scope: c-variadic:" then allT
        else allF

/-- Compute exact per-trait marker flags `(markerTraitsExact, freezeExact?, unpinExact?, unsafeUnpinExact?)`
    for a synthesized `OracleEntry` whose ADT fields (if any) have all been resolved under `env`. -/
def computeSynthesizedEntryExactness (T : Type) [Target T] (bundle : PolyBundle)
    (adt : PolyAdtDecl) (env : MonoEnv) (rawU rawUU : Bool) :
    Bool × Option Bool × Option Bool × Option Bool :=
  let selfKey := (adt.id, env.tyArgs.map (·.nominalKey), env.constArgs)
  let (fEx, uEx, uuEx) : Bool × Bool × Bool :=
    if adt.isUnsafePinned || (adt.isPhantomPinned && adt.kind == .Opaque) then
      (true, true, true)
    else if adt.isUnsafeCell && adt.kind == .Opaque then
      let (_, u0, uu0) := match env.tyArgs[0]? with
        | some inner => nominalKeyEntryExact bundle inner.nominalKey 16 [selfKey]
        | none => (false, false, false)
      (true, u0, uu0)
    else
      let fieldIdsOpt : Option (List PolyTyId) := match adt.kind with
        | .Struct fs | .Union fs => some fs
        | .Enum vs => some (vs.flatMap fun (_, _, fs) => fs)
        | .Opaque | .Alias _ => none
      let (allF, allU, allUU) : Bool × Bool × Bool := match fieldIdsOpt with
        | none => (false, false, false)
        | some fids =>
          fids.foldl (fun (af, au, auu) fid =>
            let (ff, fu, fuu) := polyTyEntryMarkersExact T bundle env fid 16 [selfKey]
            (af && ff, au && fu, auu && fuu)) (true, true, true)
      let varEx (vid : Nat) := match env.tyArgs[vid]? with
        | some r => nominalKeyEntryExact bundle r.nominalKey 16 [selfKey]
        | none => (false, false, false)
      let evalExact (rule : PolyUnpinRule) (structEx : Bool) (pick : Bool × Bool × Bool → Bool) : Bool :=
        match rule with
        | .Always _ => true
        | .Structural => structEx
        | .IfTypeVars mVars sVars _ =>
          mVars.all (fun v => pick (varEx v)) && sVars.all (fun v => env.tyArgs[v]?.isSome)
        | .Unknown => false
      let effFreeze := if adt.isUnsafeCell then .Always false else if adt.isPhantomPinned || adt.isPhantomData then .Always true else adt.freezeRule
      let effUnpin := if adt.isPhantomPinned then .Always false else if adt.isPhantomData && adt.unpinRule == .Structural then .IfTypeVars [0] [] false else adt.unpinRule
      let effUnsafeUnpin := if adt.isPhantomPinned then .Always false else if adt.isPhantomData then .Always true else adt.unsafeUnpinRule
      (evalExact effFreeze allF (·.1),
       evalExact effUnpin allU (·.2.1),
       evalExact effUnsafeUnpin allUU (·.2.2))
  let ptEx := fEx && ((uEx && uuEx) || (uEx && !rawU) || (uuEx && !rawUU))
  (ptEx,
   if fEx == ptEx then none else some fEx,
   if uEx == ptEx then none else some uEx,
   if uuEx == ptEx then none else some uuEx)

/-! ## Helpers for Computing `PointeeInfo` and `Align` -/

private def mkAlign? (n : Nat) : Except String Align :=
  match Align.fromBytes n with
  | some a => return a
  | none => throw s!"invalid alignment {n}"

private def allCellsForLayout : LayoutStrategy → UnsafeCellStrategy
  | .Sized sz _ => if sz.raw == 0 then .Sized [] else .Sized [(Size.ZERO, sz)]
  | .Slice esz _ => if esz.raw == 0 then .Slice [] else .Slice [(Size.ZERO, esz)]
  | .Tuple head tail =>
    let hc := if head.«end».raw == 0 then [] else [(Size.ZERO, head.«end»)]
    .Tuple hc (allCellsForLayout tail)
  | .TraitObject _ => .TraitObject

private def structPointeeInfo? (T : Type) [Target T] (ty : Ty)
    (specSized : List ResolvedTy) (specUnsized : Option ResolvedTy)
    (sizedFields : List (Offset × Ty))
    (isUnsafeCell isPhantomPinned : Bool) : Except String PointeeInfo := do
  let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
  let allFields := match specUnsized with
    | none => specSized
    | some u => specSized ++ [u]
  let inhabited := allFields.all (·.pointee.inhabited)
  let freeze := if isUnsafeCell then false else allFields.all (·.pointee.freeze)
  let unpin := if isPhantomPinned then false else allFields.all (·.pointee.unpin)
  let unsafe_cells : UnsafeCellStrategy ←
    if isUnsafeCell then
      pure (allCellsForLayout layout)
    else
      let mut headCells : List (Offset × Size) := []
      for ((off, _), sf) in sizedFields.zip specSized do
        if let .Sized fc := sf.pointee.unsafe_cells then
          headCells := headCells ++ shiftCells off fc
      let normHead : List (Offset × Size) := (normalizeCells headCells).map fun (o, s) => (⟨o⟩, ⟨s⟩)
      match specUnsized with
      | none => pure (.Sized normHead)
      | some u => pure (.Tuple normHead u.pointee.unsafe_cells)
  return { layout, inhabited, unsafe_cells, freeze, unpin }

private def buildTransparentTuple? (T : Type) [Target T] (fields : List ResolvedTy)
    (reprOpts : ReprOptions) (isUnsafeCell isPhantomPinned : Bool) :
    Except String ResolvedTy := do
  checkTransparentExclusive reprOpts
  let (specSized, specUnsized) := splitStructFields fields
  let mut sizedFields : List (Offset × Ty) := []
  let mut nonZsts : List (Nat × Nat) := []
  let mut cursor : Nat := 0
  for sf in specSized do
    let some (fsz, fal) := sizedLayoutOf? T sf.ty
      | throw s!"expected sized head field {repr sf.ty}"
    sizedFields := sizedFields ++ [(⟨cursor⟩, sf.ty)]
    cursor := cursor + fsz
    if !(fsz == 0 && fal == 1) then
      nonZsts := nonZsts ++ [(fsz, fal)]
  let (headEnd, headAl, unsizedTy) ← match specUnsized with
    | none =>
      match nonZsts with
      | [] => pure (0, 1, none)
      | [(fsz, fal)] => pure (fsz, fal, none)
      | _ => throw s!"repr(transparent) has {nonZsts.length} non-1-ZST fields"
    | some u =>
      if !nonZsts.isEmpty then
        throw "unsized repr(transparent) has non-1-ZST head field"
      pure (0, 1, some u.ty)
  let head : TupleHeadLayout := {
    «end» := ⟨headEnd⟩
    align := ← mkAlign? headAl
    packed_align := none
  }
  let ty : Ty := .Tuple sizedFields head unsizedTy
  let pi ← structPointeeInfo? T ty specSized specUnsized sizedFields isUnsafeCell isPhantomPinned
  return { ty, pointee := pi }

private def buildSequentialStruct? (T : Type) [Target T] (fields : List ResolvedTy)
    (alignModif : Option AlignmentModifier) (isUnsafeCell isPhantomPinned : Bool)
    (isSimd : Bool := false) :
    Except String ResolvedTy := do
  let (packed, minAlign, packedAlignOpt) ←
    if isSimd then
      -- In `rustc`, `#[repr(simd)]` ignores `#[repr(align(N))]` modifiers and `#[repr(simd, packed)]`
      -- keeps element alignment while omitting power-of-two size padding (`R27-M1`).
      pure (none, 1, none)
    else match alignModif with
      | none => pure (none, 1, none)
      | some (.Pack p) =>
        if !isValidReprAlign p then throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
        pure (some p, 1, some (← mkAlign? p))
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        pure (none, a, none)
  let (specSized, specUnsized) := splitStructFields fields
  if isSimd && specUnsized.isSome then
    throw "repr(simd) struct cannot be unsized"
  let mut fieldSAs : List (Nat × Nat) := []
  for sf in specSized do
    let some sa := sizedLayoutOf? T sf.ty
      | throw s!"expected sized head field {repr sf.ty}"
    fieldSAs := fieldSAs ++ [sa]
  let (offs, cursor, baseAlign) := reprCFields packed 0 minAlign fieldSAs
  let expAlign :=
    if isSimd then
      match alignModif with
      | some (.Pack _) => max baseAlign (maxPow2Dividing cursor)
      | _ => max baseAlign (nextPow2Nat cursor)
    else baseAlign
  let sizedFields : List (Offset × Ty) :=
    (offs.zip specSized).map fun (o, sf) => (⟨o⟩, sf.ty)
  let headEnd := match specUnsized with
    | none => alignUp cursor expAlign
    | some u =>
      match staticTailAlign? u.pointee.layout with
      | some tal => alignUp cursor (effAlign packed tal)
      | none => cursor
  let head : TupleHeadLayout := {
    «end» := ⟨headEnd⟩
    align := ← mkAlign? expAlign
    packed_align := if specUnsized.isSome then packedAlignOpt else none
  }
  let ty : Ty := .Tuple sizedFields head (specUnsized.map (·.ty))
  let pi ← structPointeeInfo? T ty specSized specUnsized sizedFields isUnsafeCell isPhantomPinned
  return { ty, pointee := pi }

private def buildUnion? (T : Type) [Target T] (fields : List ResolvedTy)
    (reprOpts : ReprOptions) (isPhantomPinned : Bool) : Except String ResolvedTy := do
  if reprOpts.explicitDiscrType.isSome then
    throw "primitive representation is only valid on enums"
  let mut uFields : List (Offset × Ty) := []
  let mut maxSize := 0
  let mut maxNatAlign := 1
  let mut nonZsts : List (Nat × Nat) := []
  let mut rawChunks : List (Offset × Size) := []
  for sf in fields do
    let some (fsz, fal) := sizedLayoutOf? T sf.ty
      | throw s!"expected sized union field {repr sf.ty}"
    uFields := uFields ++ [(Size.ZERO, sf.ty)]
    maxSize := max maxSize fsz
    maxNatAlign := max maxNatAlign fal
    if !(fsz == 0 && fal == 1) then
      nonZsts := nonZsts ++ [(fsz, fal)]
    rawChunks := rawChunks ++ tyDataChunks T sf.ty
  let (sz, al) ←
    if reprOpts.transparent then
      checkTransparentExclusive reprOpts
      match nonZsts with
      | [] => pure (0, 1)
      | [(fsz, fal)] => pure (fsz, fal)
      | _ => throw "transparent union has multiple non-1-ZST fields"
    else
      let expAl ← match reprOpts.alignModif with
        | none => pure maxNatAlign
        | some (.Align a) =>
          if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
          pure (max a maxNatAlign)
        | some (.Pack p) =>
          if !isValidReprAlign p then throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
          pure (min p maxNatAlign)
      pure (alignUp maxSize expAl, expAl)
  let chunks : List (Offset × Size) := (normalizeCells rawChunks).map fun (o, s) => (⟨o⟩, ⟨s⟩)
  let align ← mkAlign? al
  let ty : Ty := .Union uFields chunks ⟨sz⟩ align
  let freeze := fields.all (·.pointee.freeze)
  let pi : PointeeInfo := {
    layout := .Sized ⟨sz⟩ align
    inhabited := true
    -- Match Miri & upstream `minimize/src/ty.rs:126-133`: any `!Freeze` union covers `[0..size)` (`R22-H3`).
    unsafe_cells := .Sized (if freeze || sz == 0 then [] else [(Size.ZERO, ⟨sz⟩)])
    freeze
    unpin := if isPhantomPinned then false else fields.all (·.pointee.unpin)
  }
  return { ty, pointee := pi }

/-- Default discriminant integer type for an enum when neither `repr(Int)` nor `enumDiscrTy`
    specifies one: defaults to `isize` (`{ signed := .Signed, size := Target.PTR_SIZE T }`),
    matching `rustc`'s `Ty::discriminant_ty` (including 0-variant enums like `enum Empty {}`,
    `C1-1`, and `LLBC/Import/Oracle.lean`). -/
private def defaultEnumDiscTy (T : Type) [Target T] (reprOpts : ReprOptions)
    (discTyOpt : Option IntType) : IntType :=
  match reprOpts.explicitDiscrType with
  | some dt => dt
  | none =>
    match discTyOpt with
    | some dt => dt
    | none => { signed := .Signed, size := Target.PTR_SIZE T }

private def buildTaggedDiscriminator (tagTy : IntType) (discs : List Int) : Discriminator :=
  let cmap := discs.foldl (fun (m : SpecMap (Int × Int) Discriminator) d =>
    (m.insert (d, d + 1) (.Known d)).2) SpecMap.empty
  .Branch Size.ZERO tagTy .Invalid cmap

private def buildEnumPointee (variants : List (Int × List ResolvedTy))
    (singleLive? : Option (List (Offset × Ty) × List ResolvedTy))
    (sz : Size) (al : Align) (isPhantomPinned : Bool) : PointeeInfo :=
  let inhabited := variants.any fun (_, fs) => fs.all (·.pointee.inhabited)
  let freeze := variants.all fun (_, fs) => fs.all (·.pointee.freeze)
  let unpin := if isPhantomPinned then false else variants.all fun (_, fs) => fs.all (·.pointee.unpin)
  let cells : List (Offset × Size) :=
    match singleLive? with
    | some (sizedFields, specFields) =>
      -- Match rustc `Variants::Single` (tagless single-live-variant enums) per-field (`R26B-H1`).
      let rawCells : List (Offset × Size) := Id.run do
        let mut acc : List (Offset × Size) := []
        for ((off, _), sf) in sizedFields.zip specFields do
          if let .Sized fc := sf.pointee.unsafe_cells then
            acc := acc ++ shiftCells off fc
        return acc
      (normalizeCells rawCells).map fun (o, s) => (⟨o⟩, ⟨s⟩)
    | none =>
      -- Match Miri & upstream `minimize/src/ty.rs:126-133`: any `!Freeze` multi-variant / tagged / uninhabited enum covers `[0..size)` (`R22-H3`).
      if freeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]
  { layout := .Sized sz al, inhabited, unsafe_cells := .Sized cells, freeze, unpin }

private def buildReprPrimEnum? (T : Type) [Target T] (variants : List (Int × List ResolvedTy))
    (minAlign : Nat) (tagTy : IntType) (discTy : IntType) (isPhantomPinned : Bool) :
    Except String ResolvedTy := do
  if variants.isEmpty then
    throw "zero-variant enum cannot have a primitive representation"
  let some tagAl := tagTy.align? T
    | throw s!"invalid tag alignment for {repr tagTy}"
  let tagSz := tagTy.size.bytes.toNat
  let mut accAl := max minAlign tagAl.bytes.toNat
  let mut maxEnd := tagSz
  let mut perVar : List (Int × List ResolvedTy × List (Offset × Ty)) := []
  for (disc, vFields) in variants do
    let mut fsas : List (Nat × Nat) := []
    for sf in vFields do
      let some sa := sizedLayoutOf? T sf.ty
        | throw s!"expected sized enum variant field {repr sf.ty}"
      fsas := fsas ++ [sa]
    let (offs, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
    let vSized := (offs.zip vFields).map fun (o, sf) => (⟨o⟩, sf.ty)
    accAl := max accAl varAl
    maxEnd := max maxEnd cursor
    perVar := perVar ++ [(disc, vFields, vSized)]
  let sz : Size := ⟨alignUp maxEnd accAl⟩
  let al ← mkAlign? accAl
  let mut vmap : SpecMap Int Variant := SpecMap.empty
  let mut inhabDiscs : List Int := []
  for (disc, vFields, vSized) in perVar do
    let vty : Ty := .Tuple vSized { «end» := sz, align := al, packed_align := none } none
    let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
    let tagger := if vLayoutInhab then (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2 else SpecMap.empty
    if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
    vmap := (vmap.insert disc { ty := vty, tagger }).2
  let discriminator := buildTaggedDiscriminator tagTy inhabDiscs
  let ty : Ty := .Enum vmap discTy discriminator sz al
  let pi := buildEnumPointee variants none sz al isPhantomPinned
  return { ty, pointee := pi }

private def buildReprCEnum? (T : Type) [Target T] (variants : List (Int × List ResolvedTy))
    (minAlign : Nat) (tagTy : IntType) (discTy : IntType) (isPhantomPinned : Bool) :
    Except String ResolvedTy := do
  if variants.isEmpty then
    throw "zero-variant enum cannot have repr(C)"
  let some tagAl := tagTy.align? T
    | throw s!"invalid repr(C) tag alignment for {repr tagTy}"
  let tagSz := tagTy.size.bytes.toNat
  let allFieldless := variants.all fun (_, vf) => vf.isEmpty
  if allFieldless then
    let expAl := max minAlign tagAl.bytes.toNat
    let sz : Size := ⟨alignUp tagSz expAl⟩
    let al ← mkAlign? expAl
    let mut vmap : SpecMap Int Variant := SpecMap.empty
    for (disc, _) in variants do
      let vty : Ty := .Tuple [] { «end» := sz, align := al, packed_align := none } none
      let tagger := (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2
      vmap := (vmap.insert disc { ty := vty, tagger }).2
    let discriminator := buildTaggedDiscriminator tagTy (variants.map Prod.fst)
    let ty : Ty := .Enum vmap discTy discriminator sz al
    let pi := buildEnumPointee variants none sz al isPhantomPinned
    return { ty, pointee := pi }
  else
    let mut payloadAlign := 1
    let mut maxPayloadSize := 0
    let mut relVars : List (Int × List ResolvedTy × List Nat) := []
    for (disc, vFields) in variants do
      let mut fsas : List (Nat × Nat) := []
      for sf in vFields do
        let some sa := sizedLayoutOf? T sf.ty
          | throw s!"expected sized repr(C) enum variant field {repr sf.ty}"
        fsas := fsas ++ [sa]
      let (relOffs, cursor, varAl) := reprCFields none 0 1 fsas
      payloadAlign := max payloadAlign varAl
      maxPayloadSize := max maxPayloadSize (alignUp cursor varAl)
      relVars := relVars ++ [(disc, vFields, relOffs)]
    let payloadOff := alignUp tagSz payloadAlign
    let expAl := max minAlign (max tagAl.bytes.toNat payloadAlign)
    let sz : Size := ⟨alignUp (payloadOff + maxPayloadSize) expAl⟩
    let al ← mkAlign? expAl
    let mut vmap : SpecMap Int Variant := SpecMap.empty
    let mut inhabDiscs : List Int := []
    for (disc, vFields, relOffs) in relVars do
      let vSized := (relOffs.zip vFields).map fun (ro, sf) => (⟨payloadOff + ro⟩, sf.ty)
      let vty : Ty := .Tuple vSized { «end» := sz, align := al, packed_align := none } none
      let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
      let tagger := if vLayoutInhab then (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2 else SpecMap.empty
      if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
      vmap := (vmap.insert disc { ty := vty, tagger }).2
    let discriminator := buildTaggedDiscriminator tagTy inhabDiscs
    let ty : Ty := .Enum vmap discTy discriminator sz al
    let pi := buildEnumPointee variants none sz al isPhantomPinned
    return { ty, pointee := pi }

private def buildNpoEnum? (T : Type) [Target T] (variants : List (Int × List ResolvedTy))
    (uDisc : Int) (uFields : List ResolvedTy) (pDisc : Int) (pFields : List ResolvedTy)
    (nOff : Nat) (nIntTy : IntType) (pSz pAl minAlign : Nat) (discTy : IntType)
    (isPhantomPinned : Bool) (nVal : Int := 0) : Except String ResolvedTy := do
  let expAl := max minAlign pAl
  let expSz := alignUp pSz expAl
  let sz : Size := ⟨expSz⟩
  let al ← mkAlign? expAl
  let uSized := uFields.map fun sf => (Size.ZERO, sf.ty)
  let pSized := pFields.map fun sf => (Size.ZERO, sf.ty)
  let uVty : Ty := .Tuple uSized { «end» := sz, align := al, packed_align := none } none
  let pVty : Ty := .Tuple pSized { «end» := sz, align := al, packed_align := none } none
  let uTagger := (SpecMap.empty.insert ⟨nOff⟩ (nIntTy, nVal)).2
  let mut vmap : SpecMap Int Variant := SpecMap.empty
  for (disc, _) in variants do
    if disc == uDisc then
      vmap := (vmap.insert disc { ty := uVty, tagger := uTagger }).2
    else
      vmap := (vmap.insert disc { ty := pVty, tagger := SpecMap.empty }).2
  let discriminator : Discriminator :=
    .Branch ⟨nOff⟩ nIntTy (.Known pDisc) ((SpecMap.empty.insert (nVal, nVal + 1) (.Known uDisc)).2)
  let ty : Ty := .Enum vmap discTy discriminator sz al
  let pi := buildEnumPointee variants none sz al isPhantomPinned
  return { ty, pointee := pi }

/-! ## Tier 2 (Deterministic `#[repr(...)]`) & Tier 3 (Canonical `repr(Rust)`) -/

/-- Tier 2: deterministically compute the unique Rust Reference layout when `spec` has a
    layout-fixing `#[repr(...)]` (`repr(transparent)`, `repr(C)`, `repr(C, packed/align)`,
    `repr(C, prim)`, or `repr(prim)` enum). Returns `none` for unconstrained `repr(Rust)`. -/
def computeDeterministicLayout? (T : Type) [Target T] (spec : AdtReprSpec)
    (discTyOpt : Option IntType := none) (cEnumMinBytes : Nat := 4) :
    Except String (Option ResolvedTy) := do
  match spec with
  | .struct fields reprOpts isUnsafeCell isPhantomPinned _ =>
    if reprOpts.explicitDiscrType.isSome then
      throw "primitive representation is only valid on enums"
    if reprOpts.transparent then
      return some (← buildTransparentTuple? T fields reprOpts isUnsafeCell isPhantomPinned)
    else match reprOpts.reprAlgo with
    | .C =>
      return some (← buildSequentialStruct? T fields reprOpts.alignModif isUnsafeCell isPhantomPinned)
    | .Simd => return none
    | .Rust => return none
  | .union fields reprOpts isPhantomPinned =>
    if reprOpts.explicitDiscrType.isSome then
      throw "primitive representation is only valid on enums"
    if reprOpts.transparent || reprOpts.reprAlgo == .C then
      return some (← buildUnion? T fields reprOpts isPhantomPinned)
    else if reprOpts.reprAlgo == .Simd then
      throw "out-of-scope: simd: repr(simd) union is not supported in MiniRust"
    else
      return none
  | .enum variants reprOpts isPhantomPinned _ =>
    let discTy := defaultEnumDiscTy T reprOpts discTyOpt
    if reprOpts.transparent then
      checkTransparentExclusive reprOpts
      match variants with
      | [(disc, vFields)] =>
        let inner ← buildTransparentTuple? T vFields reprOpts false isPhantomPinned
        let .Tuple vSized head none := inner.ty
          | throw "repr(transparent) enum must be sized"
        let vmap := (SpecMap.empty.insert disc { ty := inner.ty, tagger := SpecMap.empty }).2
        let discr : Discriminator := if tyLayoutInhabited inner.ty then .Known disc else .Invalid
        let ty : Ty := .Enum vmap discTy discr head.«end» head.align
        let singleLive? := match discr with
          | .Known _ => some (vSized, vFields)
          | _ => none
        let pi := buildEnumPointee variants singleLive? head.«end» head.align isPhantomPinned
        return some { ty, pointee := pi }
      | _ => throw s!"repr(transparent) enum must have 1 variant, got {variants.length}"
    else
      let minAlign ← match reprOpts.alignModif with
        | none => pure 1
        | some (.Align a) =>
          if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
          pure a
        | some (.Pack _) => throw "repr(packed) is invalid on enums"
      match reprOpts.reprAlgo with
      | .Simd => throw "out-of-scope: simd: repr(simd) is not supported on enums"
      | .C =>
        if variants.isEmpty then
          throw "zero-variant enum cannot have repr(C)"
        let tagTy ← match reprOpts.explicitDiscrType with
          | some p => pure p
          | none => cEnumTagTy? cEnumMinBytes (variants.map Prod.fst)
        return some (← buildReprCEnum? T variants minAlign tagTy discTy isPhantomPinned)
      | .Rust =>
        match reprOpts.explicitDiscrType with
        | some tagTy =>
          return some (← buildReprPrimEnum? T variants minAlign tagTy discTy isPhantomPinned)
        | none =>
          -- `#[repr(Rust)]` NPO enums (`Option<&T>`, `Option<Box<T>>`, ...) are checked by
          -- `HasRepr.checkEnumRepr` so a valid `clientOracle` (e.g. `rustc`'s `Signed` niche
          -- branch) is accepted without syntactic `Signed`/`Unsigned` tagger mismatch against
          -- outer `clientOracle` containers; fallback synthesis handles NPO below when absent.
          return none
  | .opaque _ _ => return none

/-- Tier 3: synthesize a canonical `HasRepr`-valid layout for a `repr(Rust)` ADT (respecting
    any `align(N)` / `packed(N)` modifiers, zero-sized enum guarantees, `UnsafeCell`, and
    `PhantomPinned`). -/
def synthesizeFallbackLayout? (T : Type) [Target T] (spec : AdtReprSpec)
    (discTyOpt : Option IntType := none) : Except String ResolvedTy := do
  match spec with
  | .struct fields reprOpts isUnsafeCell isPhantomPinned _ =>
    if reprOpts.explicitDiscrType.isSome then
      throw "primitive representation is only valid on enums"
    buildSequentialStruct? T fields reprOpts.alignModif isUnsafeCell isPhantomPinned
      (isSimd := reprOpts.reprAlgo == .Simd)
  | .union fields reprOpts isPhantomPinned =>
    if reprOpts.reprAlgo == .Simd then
      throw "out-of-scope: simd: repr(simd) union is not supported in MiniRust"
    buildUnion? T fields reprOpts isPhantomPinned
  | .enum variants reprOpts isPhantomPinned _ =>
    if reprOpts.reprAlgo == .Simd then
      throw "out-of-scope: simd: repr(simd) is not supported on enums"
    let discTy := defaultEnumDiscTy T reprOpts discTyOpt
    let minAlign ← match reprOpts.alignModif with
      | none => pure 1
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        pure a
      | some (.Pack _) => throw "repr(packed) is invalid on enums"
    let inhabVariants := variants.filter fun (_, fs) => fs.all (fun sf => tyLayoutInhabited sf.ty)
    match variants with
    | [] =>
      if minAlign > 1 then
        throw s!"zero-variant enum cannot have repr(align({minAlign}))"
      let al0 ← mkAlign? minAlign
      let ty : Ty := .Enum SpecMap.empty discTy .Invalid Size.ZERO al0
      return {
        ty
        pointee := {
          layout := .Sized Size.ZERO al0
          inhabited := false
          unsafe_cells := .Sized []
          freeze := true
          unpin := !isPhantomPinned
        }
      }
    | _ =>
      let uninhabAll1Zst := variants.all fun (_, fs) =>
        fs.all (fun sf => tyLayoutInhabited sf.ty) ||
        fs.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1))
      if let some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, nVal, pSz, pAl) := findSingleNicheNpoEnumPair? T variants then
        buildNpoEnum? T variants uDisc uFs pDisc pFs nOff nIntTy pSz pAl minAlign discTy isPhantomPinned nVal
      else if inhabVariants.isEmpty || (inhabVariants.length == 1 && uninhabAll1Zst) then
        let isRust1ZstAbiUninhab : Bool :=
          reprOpts.reprAlgo == .Rust && reprOpts.explicitDiscrType.isNone &&
          inhabVariants.isEmpty &&
          variants.all (fun (_, vFields) =>
            vFields.any (fun sf => tyDefinitelyRustcAbiUninhabited sf.ty) &&
            vFields.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1)))
        let mut accAl := if isRust1ZstAbiUninhab then 1 else minAlign
        let mut maxEnd := 0
        let mut perVar : List (Int × List ResolvedTy × List (Offset × Ty)) := []
        for (disc, vFields) in variants do
          let mut fsas : List (Nat × Nat) := []
          for sf in vFields do
            let some sa := sizedLayoutOf? T sf.ty
              | throw s!"expected sized enum variant field {repr sf.ty}"
            fsas := fsas ++ [sa]
          let (offs, cursor, varAl) := reprCFields none 0 1 fsas
          let vSized := (offs.zip vFields).map fun (o, sf) => (⟨o⟩, sf.ty)
          accAl := max accAl varAl
          maxEnd := max maxEnd cursor
          perVar := perVar ++ [(disc, vFields, vSized)]
        let sz : Size := ⟨alignUp maxEnd accAl⟩
        let al ← mkAlign? accAl
        let mut vmap : SpecMap Int Variant := SpecMap.empty
        for (disc, _, vSized) in perVar do
          let vty : Ty := .Tuple vSized { «end» := sz, align := al, packed_align := none } none
          vmap := (vmap.insert disc { ty := vty, tagger := SpecMap.empty }).2
        let disc := match inhabVariants with
          | [(liveDisc, _)] => Discriminator.Known liveDisc
          | _ => Discriminator.Invalid
        let ty : Ty := .Enum vmap discTy disc sz al
        let singleLive? := match disc with
          | .Known liveDisc => (perVar.find? (·.1 == liveDisc)).map fun (_, vf, vs) => (vs, vf)
          | _ => none
        let pi := buildEnumPointee variants singleLive? sz al isPhantomPinned
        return { ty, pointee := pi }
      else
        buildReprPrimEnum? T variants minAlign discTy discTy isPhantomPinned
  | .opaque _ _ => throw "cannot synthesize layout for opaque ADT without rustc layout"

private def singleNicheForReconstruct? (T : Type) [Target T] (ty : Ty) (fuel : Nat := 16) :
    Option (Nat × IntType × Int × Nat × Nat) :=
  match singleNicheOf? T ty fuel with
  | some r => some r
  | none =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ty with
      | .Array elem cnt =>
        if cnt > 0 then
          match singleNicheForReconstruct? T elem fuel' with
          | some (innerOff, it, nVal, esz, eal) =>
            some (innerOff, it, nVal, esz * cnt.toNat, eal)
          | none => none
        else none
      | .Tuple fields head none =>
        if head.packed_align.isSome then none
        else
          let nonZsts := fields.filter fun (_, fty) =>
            match sizedLayoutOf? T fty with
            | some (0, 1) => false
            | _ => true
          match nonZsts with
          | [(off, innerTy)] =>
            match singleNicheForReconstruct? T innerTy fuel' with
            | some (innerOff, it, nVal, isz, ial) =>
              if head.«end».bytes.toNat == isz && head.align.bytes.toNat == ial then
                some (off.bytes.toNat + innerOff, it, nVal, isz, ial)
              else none
            | none => none
          | _ => none
      | .Enum ⟨[(_, var)]⟩ _ _ esz eal =>
        if var.tagger.entries.isEmpty then
          match singleNicheForReconstruct? T var.ty fuel' with
          | some (innerOff, it, nVal, isz, ial) =>
            if esz.bytes.toNat == isz && eal.bytes.toNat == ial then
              some (innerOff, it, nVal, isz, ial)
            else none
          | none => none
        else none
      | _ => none

private def synthPointeeTyForNomKey? (T : Type) [Target T] (b : PolyBundle) (ptNk : NominalTyKey)
    (ptPi : PointeeInfo) (fuel : Nat := 16) : Option Ty :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let psz := Target.ptrSize T
    let pal := Target.ptrAlign T
    let pi1 : PointeeInfo :=
      { layout := .Sized psz pal, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
    let piSlice : PointeeInfo :=
      { layout := .Slice (Size.fromBytesConst 1) Align.ONE, inhabited := true,
        unsafe_cells := .Slice [], freeze := true, unpin := true }
    let synthSizedElem (szBytes : Int) : Option Ty :=
      if szBytes == 0 then some unitTy
      else if szBytes == psz.bytes then some (.Ptr (.Raw .None))
      else if szBytes == 2 * psz.bytes then some (.Ptr (.Raw .ElementCount))
      else none
    match ptNk with
    | .unknown =>
      match ptPi.layout with
      | .TraitObject tn => some (.TraitObject tn)
      | .Sized sz _ => synthSizedElem sz.bytes
      | _ => none
    | .int it _ => some (.Int it)
    | .bool => some .Bool
    | .char => some IntType.charType
    | .rawByte => some rawByteTy
    | .never => some neverTy
    | .str => some (.Slice (.Int u8IntTy))
    | .fnDef _ => some unitTy
    | .fnPtr _ _ _ _ => some (.Ptr .FnPtr)
    | .vtablePtr tid => some (.Ptr (.VTablePtr ⟨mkName tid⟩))
    | .dynMetadata _ => some (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
    | .dynTrait tid .. => some (.TraitObject ⟨mkName tid⟩)
    | .rawPtr _ pNk =>
      let mk := (metaKindOfNominalKey? T b pNk fuel').getD .None
      some (.Ptr (.Raw mk))
    | .ref mutbl _ =>
      match ptPi.layout with
      | .Sized sz _ =>
        if sz.bytes == psz.bytes then some (.Ptr (.Ref mutbl pi1))
        else if sz.bytes == 2 * psz.bytes then some (.Ptr (.Ref mutbl piSlice))
        else none
      | _ => none
    | .box _ _ =>
      match ptPi.layout with
      | .Sized sz _ =>
        if sz.bytes == psz.bytes then some (.Ptr (.Box pi1))
        else if sz.bytes == 2 * psz.bytes then some (.Ptr (.Box piSlice))
        else none
      | _ => none
    | .nonNull _ =>
      match ptPi.layout with
      | .Sized sz _ =>
        if sz.bytes == psz.bytes then some (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
        else if sz.bytes == 2 * psz.bytes then some (.PatternedPrim (.Ptr (.Raw .ElementCount)) .PatternedPtrNonNull)
        else none
      | _ => none
    | .slice elemNk =>
      match ptPi.layout with
      | .Slice esz eal =>
        let elemPi : PointeeInfo :=
          { layout := .Sized esz eal, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
        let elemTy? := synthPointeeTyForNomKey? T b elemNk elemPi fuel' <|> synthSizedElem esz.bytes
        elemTy?.map Ty.Slice
      | _ => none
    | .array elemNk len =>
      match ptPi.layout with
      | .Sized sz eal =>
        if len == 0 then
          let elemTy := (synthPointeeTyForNomKey? T b elemNk pi1 fuel').getD (.Ptr (.Raw .None))
          some (.Array elemTy 0)
        else if len > 0 && sz.bytes % len == 0 then
          let eszBytes := sz.bytes / len
          let elemPi : PointeeInfo :=
            { layout := .Sized ⟨eszBytes.toNat⟩ eal, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
          let elemTy? := synthPointeeTyForNomKey? T b elemNk elemPi fuel' <|> synthSizedElem eszBytes
          elemTy?.map (Ty.Array · len)
        else none
      | _ => none
    | .adt dId subNoms subConsts =>
      match b.adts.find? (·.id == dId) with
      | some subAdt =>
        if subAdt.isBox then
          match ptPi.layout with
          | .Sized sz _ =>
            if sz.bytes == psz.bytes then some (.Ptr (.Box pi1))
            else if sz.bytes == 2 * psz.bytes then some (.Ptr (.Box piSlice))
            else none
          | _ => none
        else
          (b.oracle.entries.find? fun e =>
            !e.isCycleStub && !e.isCycleScratch &&
            e.declId == dId && e.constArgs == subConsts &&
            e.typeArgKeys == subNoms).map (·.monoTy)
      | none => none
    | _ => none
termination_by structural fuel

mutual
  private def internFnDefKeyClosed? (T : Type) [Target T] (b : PolyBundle) (fk : FnDefKey)
      (pts : Array PolyTyDef) (trs : Array PolyTraitRefDef) (fuel : Nat := 24) :
      Option (PolyCallee × Array PolyTyDef × Array PolyTraitRefDef) := do
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match fk with
      | .generic => none
      | .fun fid ts cs =>
        let mut ptsCur := pts
        let mut trsCur := trs
        let mut tIds : List PolyTyId := []
        for t in ts do
          let (tid, ptsN, trsN) ← internNomKeyClosed? T b t none ptsCur trsCur fuel'
          ptsCur := ptsN; trsCur := trsN
          tIds := tIds ++ [tid]
        let cArgs := cs.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
        some (.Fun { funId := fid, typeArgs := tIds, constArgs := cArgs, traitRefs := [] }, ptsCur, trsCur)
      | .builtin _ _ _ => none
      | .trait tid mid sk? ts cs =>
        let mut ptsCur := pts
        let mut trsCur := trs
        let mut tIds : List PolyTyId := []
        for t in ts do
          let (tId, ptsN, trsN) ← internNomKeyClosed? T b t none ptsCur trsCur fuel'
          ptsCur := ptsN; trsCur := trsN
          tIds := tIds ++ [tId]
        let (selfTy?, pts2, trs2) ← match sk? with
          | none => pure (none, ptsCur, trsCur)
          | some sk =>
            let (sId, ptsN, trsN) ← internNomKeyClosed? T b sk none ptsCur trsCur fuel'
            pure (some sId, ptsN, trsN)
        ptsCur := pts2; trsCur := trs2
        let trIdx := trsCur.size
        trsCur := trsCur.push (.BuiltinOrAuto tid false)
        let cArgs := cs.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
        some (.Trait trIdx mid tIds cArgs [] selfTy?, ptsCur, trsCur)
  termination_by structural fuel

  private def internResolvedTyClosed? (T : Type) [Target T] (b : PolyBundle) (rt : ResolvedTy)
      (pts : Array PolyTyDef) (trs : Array PolyTraitRefDef) (fuel : Nat := 24) :
      Option (PolyTyId × Array PolyTyDef × Array PolyTraitRefDef) := do
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match rt.nominalKey with
      | .unknown =>
        let dynTn? : Option TraitName := match rt.ty with
          | .TraitObject tn => some tn
          | _ => match rt.pointee.layout with
            | .TraitObject tn => some tn
            | _ => none
        match dynTn? with
        | some tn =>
          let td ← b.traits.find? (fun td => (⟨mkName td.id⟩ : TraitName) == tn)
          let mut ptsCur := pts
          let mut trsCur := trs
          let mut polyAssocs : List (Nat × Nat × List Nat × Option PolyTyId) := []
          for (trTid, aid, sp, nk?) in rt.dynAssocs do
            match nk? with
            | none =>
              polyAssocs := polyAssocs ++ [(trTid, aid, sp, none)]
            | some nk =>
              let (ptyId, ptsN, trsN) ← internNomKeyClosed? T b nk none ptsCur trsCur fuel'
              ptsCur := ptsN; trsCur := trsN
              polyAssocs := polyAssocs ++ [(trTid, aid, sp, some ptyId)]
          let mut assocTraitArgs : List (Option (List PolyTyId × List PolyConst)) := []
          for i in List.range rt.dynAssocs.length do
            let ak? : Option DynTraitArgKey :=
              if rt.dynAssocTraitArgs.isEmpty then some ([], []) else rt.dynAssocTraitArgs.getD i none
            match ak? with
            | none =>
              assocTraitArgs := assocTraitArgs ++ [none]
            | some (aNks, aConsts) =>
              let mut aTyIds : List PolyTyId := []
              for ank in aNks do
                let (aid, ptsN, trsN) ← internNomKeyClosed? T b ank none ptsCur trsCur fuel'
                ptsCur := ptsN; trsCur := trsN
                aTyIds := aTyIds ++ [aid]
              let aPolyConsts := aConsts.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
              assocTraitArgs := assocTraitArgs ++ [some (aTyIds, aPolyConsts)]
          let dynPid := ptsCur.size
          ptsCur := ptsCur.push (.DynTrait td.id polyAssocs rt.pointee.freeze rt.pointee.unpin
            assocTraitArgs rt.isRawUnpin rt.isRawUnsafeUnpin [])
          return (dynPid, ptsCur, trsCur)
        | none =>
          internNomKeyClosed? T b rt.nominalKey (some rt.ty) pts trs fuel'
      | nk =>
        internNomKeyClosed? T b nk (some rt.ty) pts trs fuel'
  termination_by structural fuel

  private def internNomKeyClosed? (T : Type) [Target T] (b : PolyBundle) (nk : NominalTyKey)
      (ty? : Option Ty) (pts : Array PolyTyDef) (trs : Array PolyTraitRefDef)
      (fuel : Nat := 24) :
      Option (PolyTyId × Array PolyTyDef × Array PolyTraitRefDef) := do
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let pushPt (d : PolyTyDef) (pts1 : Array PolyTyDef) := (pts1.size, pts1.push d)
      let internPointee (ptNk : NominalTyKey) (ptPi? : Option PointeeInfo)
          (pts0 : Array PolyTyDef) (trs0 : Array PolyTraitRefDef) :
          Option (PolyTyId × Array PolyTyDef × Array PolyTraitRefDef) := do
        match ptNk, ptPi? with
        | .unknown, some ptPi =>
          match ptPi.layout with
          | .TraitObject tn =>
            let td ← b.traits.find? (fun td => ⟨mkName td.id⟩ == tn)
            let (pid, pts1) := pushPt (.DynTrait td.id [] ptPi.freeze ptPi.unpin [] ptPi.unpin ptPi.unpin []) pts0
            some (pid, pts1, trs0)
          | _ =>
            let ptTy? := synthPointeeTyForNomKey? T b ptNk ptPi
            internNomKeyClosed? T b ptNk ptTy? pts0 trs0 fuel'
        | _, some ptPi =>
          let ptTy? := synthPointeeTyForNomKey? T b ptNk ptPi
          internNomKeyClosed? T b ptNk ptTy? pts0 trs0 fuel'
        | _, none =>
          internNomKeyClosed? T b ptNk none pts0 trs0 fuel'
      match nk with
      | .int it ps => let (pid, pts1) := pushPt (.Int it ps) pts; some (pid, pts1, trs)
      | .bool => let (pid, pts1) := pushPt .Bool pts; some (pid, pts1, trs)
      | .char => let (pid, pts1) := pushPt .Char pts; some (pid, pts1, trs)
      | .rawByte => let (pid, pts1) := pushPt .RawByte pts; some (pid, pts1, trs)
      | .never => let (pid, pts1) := pushPt .Never pts; some (pid, pts1, trs)
      | .str => let (pid, pts1) := pushPt .Str pts; some (pid, pts1, trs)
      | .vtablePtr tid => let (pid, pts1) := pushPt (.VTablePtr tid) pts; some (pid, pts1, trs)
      | .fnDef fk =>
        match fk with
        | .generic => let (pid, pts1) := pushPt (.FnDef none) pts; some (pid, pts1, trs)
        | _ =>
          match internFnDefKeyClosed? T b fk pts trs fuel' with
          | some (callee, pts1, trs1) =>
            let (pid, pts2) := pushPt (.FnDef (some callee)) pts1
            some (pid, pts2, trs1)
          | none =>
            let (pid, pts1) := pushPt (.FnDef none) pts
            some (pid, pts1, trs)
      | .fnPtr abi ins out? br =>
        let mut ptsCur := pts
        let mut trsCur := trs
        let mut inIds : List PolyTyId := []
        for iNk in ins do
          let (iid, ptsN, trsN) ← internNomKeyClosed? T b iNk none ptsCur trsCur fuel'
          ptsCur := ptsN; trsCur := trsN
          inIds := inIds ++ [iid]
        let (outId?, pts2, trs2) ← match out? with
          | none => pure (none, ptsCur, trsCur)
          | some oNk =>
            let (oid, ptsN, trsN) ← internNomKeyClosed? T b oNk none ptsCur trsCur fuel'
            pure (some oid, ptsN, trsN)
        ptsCur := pts2; trsCur := trs2
        let (pid, ptsF) := pushPt (.FnPtr abi inIds outId? br) ptsCur
        some (pid, ptsF, trsCur)
      | .dynTrait tid isFreeze isUnpin rawUnpin rawUnsafeUnpin autoTraitIds assocs assocTraitArgs =>
        let mut ptsCur := pts
        let mut trsCur := trs
        let mut polyAssocs : List (Nat × Nat × List Nat × Option PolyTyId) := []
        for (trTid, aid, sp, nk?) in assocs do
          match nk? with
          | none => polyAssocs := polyAssocs ++ [(trTid, aid, sp, none)]
          | some ank =>
            let (aidId, ptsN, trsN) ← internNomKeyClosed? T b ank none ptsCur trsCur fuel'
            ptsCur := ptsN; trsCur := trsN
            polyAssocs := polyAssocs ++ [(trTid, aid, sp, some aidId)]
        let mut polyTraitArgs : List (Option (List PolyTyId × List PolyConst)) := []
        for a? in assocTraitArgs do
          match a? with
          | none => polyTraitArgs := polyTraitArgs ++ [none]
          | some (aNks, aConsts) =>
            let mut aTyIds : List PolyTyId := []
            for ank in aNks do
              let (aidId, ptsN, trsN) ← internNomKeyClosed? T b ank none ptsCur trsCur fuel'
              ptsCur := ptsN; trsCur := trsN
              aTyIds := aTyIds ++ [aidId]
            let aPolyConsts := aConsts.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
            polyTraitArgs := polyTraitArgs ++ [some (aTyIds, aPolyConsts)]
        let (pid, ptsF) := pushPt (.DynTrait tid polyAssocs isFreeze isUnpin polyTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds) ptsCur
        some (pid, ptsF, trsCur)
      | .ref mutbl ptNk =>
        let ptPi? : Option PointeeInfo := match ty? with
          | some (.Ptr (.Ref _ pi)) => some pi
          | _ => none
        let (ptId, pts1, trs1) ← internPointee ptNk ptPi? pts trs
        let (pid, pts2) := pushPt (.Ref mutbl ptId) pts1
        some (pid, pts2, trs1)
      | .rawPtr mutbl ptNk =>
        let ptTy? : Option Ty := match ty? with
          | some (.Ptr (.Raw .None)) => some (.Ptr (.Raw .None))
          | some (.Ptr (.Raw .ElementCount)) =>
            some (.Slice (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))
          | some (.Ptr (.Raw (.VTablePointer tn))) =>
            some (.TraitObject tn)
          | _ => none
        let (ptId, pts1, trs1) ← internNomKeyClosed? T b ptNk ptTy? pts trs fuel'
        let (pid, pts2) := pushPt (.RawPtr mutbl ptId) pts1
        some (pid, pts2, trs1)
      | .box ptNk allocNk? =>
        let ptPi? : Option PointeeInfo := match ty? with
          | some (.Ptr (.Box pi)) => some pi
          | _ => none
        let (ptId, pts1, trs1) ← internPointee ptNk ptPi? pts trs
        match allocNk? with
        | none =>
          let (pid, pts2) := pushPt (.Box ptId none) pts1
          some (pid, pts2, trs1)
        | some aNk =>
          let (aId, pts2, trs2) ← internNomKeyClosed? T b aNk none pts1 trs1 fuel'
          let (pid, pts3) := pushPt (.Box ptId (some aId)) pts2
          some (pid, pts3, trs2)
      | .nonNull ptNk =>
        let ptTy? : Option Ty := match ty? with
          | some (.PatternedPrim (.Ptr (.Raw .None)) _) => some (.Ptr (.Raw .None))
          | some (.PatternedPrim (.Ptr (.Raw .ElementCount)) _) =>
            some (.Slice (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))
          | some (.PatternedPrim (.Ptr (.Raw (.VTablePointer tn))) _) =>
            some (.TraitObject tn)
          | _ => none
        let (ptId, pts1, trs1) ← internNomKeyClosed? T b ptNk ptTy? pts trs fuel'
        let (rawId, pts2) := pushPt (.RawPtr .Immutable ptId) pts1
        let (pid, pts3) := pushPt (.Pattern rawId (some .PatternedPtrNonNull)) pts2
        some (pid, pts3, trs1)
      | .dynMetadata ptNk =>
        let ptTy? : Option Ty :=
          if ptNk == .unknown then some (.Ptr (.Raw .None)) else none
        let (ptId, pts1, trs1) ← internNomKeyClosed? T b ptNk ptTy? pts trs fuel'
        let (pid, pts2) := pushPt (.DynMetadata ptId) pts1
        some (pid, pts2, trs1)
      | .ptrMetadata ptNk =>
        let ptTy? : Option Ty :=
          if ptNk == .unknown then
            match ty? with
            | some (.Int _) => some (.Slice (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))
            | _ => some (.Ptr (.Raw .None))
          else none
        let (ptId, pts1, trs1) ← internNomKeyClosed? T b ptNk ptTy? pts trs fuel'
        let (pid, pts2) := pushPt (.PtrMetadata ptId) pts1
        some (pid, pts2, trs1)
      | .array elemNk len =>
        let elemTy? : Option Ty := match ty? with
          | some (.Array et _) => some et
          | _ => none
        let (eId, pts1, trs1) ← internNomKeyClosed? T b elemNk elemTy? pts trs fuel'
        let (pid, pts2) := pushPt (.Array eId (.Int len ⟨.Signed, Target.ptrSize T⟩)) pts1
        some (pid, pts2, trs1)
      | .slice elemNk =>
        let elemTy? : Option Ty := match ty? with
          | some (.Slice et) => some et
          | _ => none
        let (eId, pts1, trs1) ← internNomKeyClosed? T b elemNk elemTy? pts trs fuel'
        let (pid, pts2) := pushPt (.Slice eId) pts1
        some (pid, pts2, trs1)
      | .pattern baseNk pat =>
        let baseTy? : Option Ty := match ty? with
          | some (.PatternedPrim bt _) => some bt
          | other => other
        let (bId, pts1, trs1) ← internNomKeyClosed? T b baseNk baseTy? pts trs fuel'
        let (pid, pts2) := pushPt (.Pattern bId pat) pts1
        some (pid, pts2, trs1)
      | .adt dId subNoms subConsts =>
        let subAdt ← b.adts.find? (·.id == dId)
        if subAdt.isBox then
          let ptNk ← subNoms[0]?
          let ptPi? : Option PointeeInfo := match ty? with
            | some (.Ptr (.Box pi)) => some pi
            | _ => none
          let (ptId, pts1, trs1) ← internPointee ptNk ptPi? pts trs
          match subNoms[1]? with
          | none =>
            let (pid, pts2) := pushPt (.Box ptId none) pts1
            some (pid, pts2, trs1)
          | some aNk =>
            let (aId, pts2, trs2) ← internNomKeyClosed? T b aNk none pts1 trs1 fuel'
            let (pid, pts3) := pushPt (.Box ptId (some aId)) pts2
            some (pid, pts3, trs2)
        else
          let matchingEntries := b.oracle.entries.filter fun e =>
            !e.isCycleStub && !e.isCycleScratch &&
            e.declId == dId && e.constArgs == subConsts &&
            e.typeArgKeys == subNoms
          let tupleFieldTys : List Ty := match ty? with
            | some (.Tuple fields _ uField?) => fields.map Prod.snd ++ uField?.toList
            | _ => []
          let isUnknownLikeTy : Ty → Bool
            | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) | .TraitObject _ => true
            | .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull => true
            | _ => false
          let mut ptsCur := pts
          let mut trsCur := trs
          let mut subIds : List PolyTyId := []
          for (snk, subIdx) in subNoms.zipIdx do
            let subTy? : Option Ty :=
              if subAdt.isTuple && tupleFieldTys.length == subNoms.length then
                match snk with
                | .unknown =>
                  match tupleFieldTys[subIdx]? with
                  | some ft => if isUnknownLikeTy ft then some ft else tupleFieldTys.find? isUnknownLikeTy
                  | none => tupleFieldTys.find? isUnknownLikeTy
                | _ => tupleFieldTys[subIdx]?
              else if (subAdt.isUnsafeCell || subAdt.isUnsafePinned ||
                  (match subAdt.kind with | .Struct [fid] => b.polyTypes[fid]? == some (.TypeVar 0 0) | _ => false)) &&
                  subIdx == 0 && tupleFieldTys.length == 1 then
                tupleFieldTys[0]?
              else none
            let (sid, ptsN, trsN) ← internNomKeyClosed? T b snk subTy? ptsCur trsCur fuel'
            ptsCur := ptsN; trsCur := trsN
            subIds := subIds ++ [sid]
          let mut subTrIds : List TraitRefId := []
          if subAdt.numTraitClauses > 0 then
            let matchEntry? := matchingEntries.find? fun e =>
              e.traitRefs.length == subAdt.numTraitClauses
            match matchEntry? with
            | some e =>
              let entryEnv ← (buildEntryEnv? T b e).toOption
              for rtr in entryEnv.traitArgs do
                let (tid, ptsN, trsN) ← internResolvedTraitRefClosed? T b rtr ptsCur trsCur fuel'
                ptsCur := ptsN; trsCur := trsN
                subTrIds := subTrIds ++ [tid]
            | none => none
          let cArgs := subConsts.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
          let (pid, ptsF) := pushPt (.Adt dId subIds cArgs subTrIds) ptsCur
          some (pid, ptsF, trsCur)
      | .float _ | .unsupported _ => none
      | .unknown =>
        match ty? with
        | some (.Ptr (.Raw .None)) =>
          let (u8Id, pts1) := pushPt (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩ false) pts
          let (pid, pts2) := pushPt (.RawPtr .Immutable u8Id) pts1
          some (pid, pts2, trs)
        | some (.Ptr (.Raw .ElementCount)) =>
          let (u8Id, pts1) := pushPt (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩ false) pts
          let (slId, pts2) := pushPt (.Slice u8Id) pts1
          let (pid, pts3) := pushPt (.RawPtr .Immutable slId) pts2
          some (pid, pts3, trs)
        | some (.Ptr (.Raw (.VTablePointer tn))) =>
          match b.traits.find? (fun td => ⟨mkName td.id⟩ == tn) with
          | some td =>
            let (dynId, pts1) := pushPt (.DynTrait td.id [] td.impliedFreeze td.impliedUnpin [] td.impliedUnpin td.impliedUnpin []) pts
            let (pid, pts2) := pushPt (.RawPtr .Immutable dynId) pts1
            some (pid, pts2, trs)
          | none => none
        | some (.Ptr .FnPtr) =>
          let (pid, pts1) := pushPt (.FnPtr "Rust" [] none 0) pts
          some (pid, pts1, trs)
        | some (.Ptr (.VTablePtr tn)) =>
          match b.traits.find? (fun td => ⟨mkName td.id⟩ == tn) with
          | some td =>
            let (pid, pts1) := pushPt (.VTablePtr td.id) pts
            some (pid, pts1, trs)
          | none => none
        | some (.TraitObject tn) =>
          match b.traits.find? (fun td => ⟨mkName td.id⟩ == tn) with
          | some td =>
            let (pid, pts1) := pushPt (.DynTrait td.id [] td.impliedFreeze td.impliedUnpin [] td.impliedUnpin td.impliedUnpin []) pts
            some (pid, pts1, trs)
          | none => none
        | some (.Tuple [] head none) =>
          if head.«end» == Size.ZERO && head.align == Align.ONE then
            let (pid, pts1) := pushPt (.FnDef none) pts
            some (pid, pts1, trs)
          else none
        | some (.Int it) =>
          let (pid, pts1) := pushPt (.Int it false) pts
          some (pid, pts1, trs)
        | some (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) =>
          let (u8Id, pts1) := pushPt (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩ false) pts
          let (pid, pts2) := pushPt (.DynMetadata u8Id) pts1
          some (pid, pts2, trs)
        | none =>
          let (u8Id, pts1) := pushPt (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩ false) pts
          let (pid, pts2) := pushPt (.RawPtr .Immutable u8Id) pts1
          some (pid, pts2, trs)
        | _ => none
  termination_by structural fuel

  private def internResolvedTraitRefClosed? (T : Type) [Target T] (b : PolyBundle)
      (rtr : ResolvedTraitRef) (pts : Array PolyTyDef) (trs : Array PolyTraitRefDef)
      (fuel : Nat := 24) :
      Option (TraitRefId × Array PolyTyDef × Array PolyTraitRefDef) := do
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let pushTr (d : PolyTraitRefDef) (trs1 : Array PolyTraitRefDef) := (trs1.size, trs1.push d)
      match rtr with
      | .Impl implId iTyArgs iCArgs iTrs =>
        let timpl ← b.traitImpls.find? (·.id == implId)
        let mut ptsCur := pts
        let mut trsCur := trs
        let mut tyIds : List PolyTyId := []
        for rt in iTyArgs do
          let (pid, ptsN, trsN) ← internResolvedTyClosed? T b rt ptsCur trsCur fuel'
          ptsCur := ptsN; trsCur := trsN
          tyIds := tyIds ++ [pid]
        let mut trIds : List TraitRefId := []
        for subTr in iTrs do
          let (tid, ptsN, trsN) ← internResolvedTraitRefClosed? T b subTr ptsCur trsCur fuel'
          ptsCur := ptsN; trsCur := trsN
          trIds := trIds ++ [tid]
        let cArgs := iCArgs.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
        let (tid, trsF) := pushTr (.TraitImpl implId timpl.traitId tyIds cArgs trIds) trsCur
        some (tid, ptsCur, trsF)
      | .Builtin tid assocs isCopyClone =>
        let mut ptsCur := pts
        let mut trsCur := trs
        let mut assocIds : List (Nat × PolyTyId) := []
        for (aid, art) in assocs do
          let (pid, ptsN, trsN) ← internResolvedTyClosed? T b art ptsCur trsCur fuel'
          ptsCur := ptsN; trsCur := trsN
          assocIds := assocIds ++ [(aid, pid)]
        let (trId, trsF) := pushTr (.BuiltinOrAuto tid false [] assocIds none isCopyClone) trsCur
        some (trId, ptsCur, trsF)
      | .NoopDestruct =>
        let destructTid := (b.traits.find? (·.langItem == some "Destruct")).map (·.id) |>.getD 0
        let (trId, trsF) := pushTr (.BuiltinOrAuto destructTid true) trs
        some (trId, pts, trsF)
      | .UnknownDestruct =>
        let destructTid := (b.traits.find? (·.langItem == some "Destruct")).map (·.id) |>.getD 0
        let (trId, trsF) := pushTr (.BuiltinOrAuto destructTid false) trs
        some (trId, pts, trsF)
      | .UnsupportedDynAssocBound _ => none
      | .Dyn tid dTys dConsts _ _ superPath _ _ =>
        let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
        let bCand : PolyBundle := { b with polyTypes := pts, traitRefs := trs }
        for candIdx in [0:trs.size] do
          if let .ok gotTr := resolveTraitRef? T bCand emptyEnv candIdx 24 then
            if gotTr.beqExact rtr then
              return (candIdx, pts, trs)
        let rSelf ← dTys[0]?
        let tn : TraitName ← match rSelf.ty with
          | .TraitObject tn => some tn
          | _ => match rSelf.pointee.layout with
            | .TraitObject tn => some tn
            | _ => none
        let rootTd ← b.traits.find? (fun td => (⟨mkName td.id⟩ : TraitName) == tn)
        let (dynPtyId, pts1, trs1) ← internResolvedTyClosed? T b rSelf pts trs fuel'
        let mut ptsCur := pts1
        let mut trsCur := trs1
        let mut extraTyIds : List PolyTyId := []
        for dt in dTys.drop 1 do
          let (pid, ptsN, trsN) ← internResolvedTyClosed? T b dt ptsCur trsCur fuel'
          ptsCur := ptsN; trsCur := trsN
          extraTyIds := extraTyIds ++ [pid]
        let cArgs := dConsts.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
        if superPath.isEmpty then
          let (trId, trsF) := pushTr (.Dyn tid (dynPtyId :: extraTyIds) cArgs) trsCur
          some (trId, ptsCur, trsF)
        else
          let bCur : PolyBundle := { b with polyTypes := ptsCur, traitRefs := trsCur }
          let mut rootTrId? : Option TraitRefId := none
          for rIdx in [0:trsCur.size] do
            if let .ok (.Dyn rTid rTs _ _ _ [] _ _) :=
                resolveTraitRef? T bCur emptyEnv rIdx 24 then
              if rTid == rootTd.id &&
                  rTs[0]?.map (fun r0 =>
                    r0 == rSelf && r0.dynAssocDestructs == rSelf.dynAssocDestructs &&
                    r0.isRawUnpin == rSelf.isRawUnpin && r0.isRawUnsafeUnpin == rSelf.isRawUnsafeUnpin) == some true then
                rootTrId? := some rIdx
                break
          let mut curTrId : TraitRefId := 0
          match rootTrId? with
          | some rIdx => curTrId := rIdx
          | none =>
            let (newRootId, trsR) := pushTr (.Dyn rootTd.id [dynPtyId] []) trsCur
            curTrId := newRootId
            trsCur := trsR
          let mut curTid := rootTd.id
          for (cid, stepIdx) in superPath.zipIdx do
            let curTd ← b.traits.find? (·.id == curTid)
            let (nextTid, _, _) ← curTd.parentClauseSpecs[cid]?
            let isLast := stepIdx + 1 == superPath.length
            let stepTys := if isLast then dynPtyId :: extraTyIds else [dynPtyId]
            let stepConsts := if isLast then cArgs else []
            let (newTrId, trsN) := pushTr (.ParentClause curTrId cid nextTid stepTys stepConsts) trsCur
            curTrId := newTrId
            trsCur := trsN
            curTid := nextTid
          if curTid == tid then
            some (curTrId, ptsCur, trsCur)
          else
            none
  termination_by structural fuel
end

private def validEntryTraitRefs (T : Type) [Target T] (bundle : PolyBundle)
    (rTys : List ResolvedTy) (mConsts : List Int)
    (trArgs : List TraitRefId) (rTraits : List ResolvedTraitRef) : PolyBundle × List TraitRefId :=
  if rTraits.isEmpty then (bundle, [])
  else
    let baseEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := [] }
    let checkRefs (b : PolyBundle) (refs : List TraitRefId) : Bool :=
      refs.length == rTraits.length &&
      (refs.zip rTraits).all fun (trId, expTr) =>
        match resolveTraitRef? T b baseEnv trId with
        | .ok gotTr =>
          gotTr == expTr ||
          (match gotTr, expTr with
           | .NoopDestruct, .UnknownDestruct => true
           | .Builtin tid [] _, .UnknownDestruct | .Builtin tid [] _, .NoopDestruct =>
             match b.traits.find? (·.id == tid) with
             | some td => td.langItem == some "Destruct"
             | none => false
           | _, _ => false)
        | .error _ =>
          match expTr with
          | .UnknownDestruct => true
          | .Builtin tid [] _ =>
            match b.traits.find? (·.id == tid) with
            | some td => b.isIgnoredClauseTrait td.id
            | none => false
          | _ => false
    if checkRefs bundle trArgs then (bundle, trArgs)
    else
      let interned? : Option (List TraitRefId × Array PolyTyDef × Array PolyTraitRefDef) := do
        let mut pts := bundle.polyTypes
        let mut trs := bundle.traitRefs
        let mut outIds : List TraitRefId := []
        for rtr in rTraits do
          let (tid, pts', trs') ← internResolvedTraitRefClosed? T bundle rtr pts trs 24
          pts := pts'; trs := trs'
          outIds := outIds ++ [tid]
        return (outIds, pts, trs)
      match interned? with
      | some (outIds, pts', trs') =>
        let bundle' := { bundle with polyTypes := pts', traitRefs := trs' }
        if checkRefs bundle' outIds then (bundle', outIds) else (bundle, [])
      | none => (bundle, [])

@[nospecialize] private def layoutFieldsSortedByAlign (T : Type) [Target T]
    (packed? : Option Nat) (startOff startAl : Nat) (vFields : List ResolvedTy) :
    Option (List (Offset × Ty) × Nat × Nat) := do
  let indexed ← vFields.zipIdx.mapM fun (rf, idx) => do
    let (sz, al) ← sizedLayoutOf? T rf.ty
    let effAl := effAlign packed? al
    let hasNiche := (singleNicheForReconstruct? T rf.ty).isSome
    return (idx, rf, sz, effAl, hasNiche)
  let sorted := indexed.toArray.qsort fun a b =>
    let (_, _, _, alA, nA) := a
    let (_, _, _, alB, nB) := b
    if alA != alB then alA > alB
    else if nA != nB then nA && !nB
    else a.1 < b.1
  let mut cursor := startOff
  let mut accAl := startAl
  let mut offMap : Array (Nat × Offset × Ty) := #[]
  for (origIdx, rf, sz, effAl, _) in sorted do
    let off := alignUp cursor effAl
    cursor := off + sz
    accAl := max accAl effAl
    offMap := offMap.push (origIdx, ⟨off⟩, rf.ty)
  let ordered := (offMap.qsort (fun a b => a.1 < b.1)).toList.map fun (_, off, ty) => (off, ty)
  return (ordered, cursor, accAl)

@[nospecialize] private def reconstructFromPointeeEntry? (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (poe : OracleEntry) (targetPi : PointeeInfo)
    (rawU rawUU : Bool) (discTyOpt : Option IntType) (cEnumMinBytes : Nat) :
    Option ResolvedTy :=
  if targetPi.unpin != (rawU && rawUU) then none
  else
    let mkCand (ty : Ty) : Option ResolvedTy :=
      let cand : ResolvedTy := {
        ty, pointee := targetPi, rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU
      }
      match checkAdtHasRepr T prog spec cand cEnumMinBytes with
      | .ok () => some cand
      | .error _ => none
    match spec with
    | .struct fields reprOpts _ _ _ =>
      if reprOpts.reprAlgo != .Rust || reprOpts.transparent then none
      else
        let (specSized, specUnsized) := splitStructFields fields
        let packed? : Option Align := match reprOpts.alignModif with
          | some (.Pack p) => (mkAlign? p).toOption
          | _ => none
        let packedNat? : Option Nat := match reprOpts.alignModif with
          | some (.Pack p) => some p
          | _ => none
        let minAl : Nat := match reprOpts.alignModif with
          | some (.Align a) => a
          | _ => 1
        let tryOffsets : Option ResolvedTy :=
          match poe.pointeeFieldOffsets?, targetPi.layout, specUnsized with
          | some offs, .Sized tSz tAl, none =>
            if offs.length == specSized.length then
              let sizedFields := (offs.zip specSized).map fun (o, rf) => (⟨o⟩, rf.ty)
              mkCand (.Tuple sizedFields { «end» := tSz, align := tAl, packed_align := packed? } none)
            else none
          | some offs, .Tuple tHead _, some u =>
            if offs.length == specSized.length + 1 then
              let sizedFields := (offs.dropLast.zip specSized).map fun (o, rf) => (⟨o⟩, rf.ty)
              mkCand (.Tuple sizedFields tHead (some u.ty))
            else none
          | _, _, _ => none
        let tryWitnessTuple : Option ResolvedTy :=
          match poe.monoTy, targetPi.layout, specUnsized with
          | .Tuple poeSized poeHead none, .Sized _ _, none =>
            if poeSized.length == specSized.length then
              let sizedFields := (poeSized.zip specSized).map fun ((off, _), rf) => (off, rf.ty)
              mkCand (.Tuple sizedFields poeHead none)
            else none
          | .Tuple poeSized poeHead (some _), .Tuple _ _, some u =>
            if poeSized.length == specSized.length then
              let sizedFields := (poeSized.zip specSized).map fun ((off, _), rf) => (off, rf.ty)
              mkCand (.Tuple sizedFields poeHead (some u.ty))
            else none
          | _, _, _ => none
        tryOffsets <|> tryWitnessTuple <|> (do
          let (.Sized tSz tAl, none) := (targetPi.layout, specUnsized) | none
          let trySortedWith (cellOrder : Option Bool) := do
            let indexed ← specSized.zipIdx.mapM fun (rf, idx) => do
              let (sz, al) ← sizedLayoutOf? T rf.ty
              let effAl := effAlign packedNat? al
              let hasNiche := (singleNicheForReconstruct? T rf.ty).isSome
              let hasCell := match rf.pointee.unsafe_cells with
                | .Sized cs => !cs.isEmpty
                | _ => !rf.pointee.freeze
              return (idx, rf, sz, effAl, hasNiche, hasCell)
            let sorted := indexed.toArray.qsort fun a b =>
              let (_, _, _, alA, nA, cA) := a
              let (_, _, _, alB, nB, cB) := b
              if alA != alB then alA > alB
              else if nA != nB then nA && !nB
              else match cellOrder with
                | some true => if cA != cB then cA && !cB else a.1 < b.1
                | some false => if cA != cB then !cA && cB else a.1 < b.1
                | none => a.1 < b.1
            let mut cursor := 0
            let mut accAl := minAl
            let mut offMap : Array (Nat × Offset × Ty) := #[]
            for (origIdx, rf, sz, effAl, _, _) in sorted do
              let off := alignUp cursor effAl
              cursor := off + sz
              accAl := max accAl effAl
              offMap := offMap.push (origIdx, ⟨off⟩, rf.ty)
            let sizedFields := (offMap.qsort (fun a b => a.1 < b.1)).toList.map fun (_, off, ty) => (off, ty)
            if cursor <= tSz.bytes.toNat && tAl.bytes.toNat >= accAl &&
                tSz.bytes.toNat % tAl.bytes.toNat == 0 then
              mkCand (.Tuple sizedFields { «end» := tSz, align := tAl, packed_align := packed? } none)
            else none
          let trySeq := do
            let fsas ← specSized.mapM fun sf => sizedLayoutOf? T sf.ty
            let (offs, cursor, compAl) := reprCFields packedNat? 0 minAl fsas
            if cursor <= tSz.bytes.toNat && tAl.bytes.toNat >= compAl &&
                tSz.bytes.toNat % tAl.bytes.toNat == 0 then
              let sizedFields := (offs.zip specSized).map fun (o, rf) => (⟨o⟩, rf.ty)
              mkCand (.Tuple sizedFields { «end» := tSz, align := tAl, packed_align := packed? } none)
            else none
          trySortedWith none <|> trySeq <|> trySortedWith (some false) <|> trySortedWith (some true))
    | .enum variants reprOpts _ _ =>
      if reprOpts.reprAlgo != .Rust || reprOpts.transparent then none
      else match targetPi.layout with
      | .Sized tSz tAl =>
        let tryWitnessEnum : Option ResolvedTy :=
          match poe.monoTy with
          | .Enum poeVmap poeDiscTy poeDisc poeSz poeAl =>
            if poeSz != tSz || poeAl != tAl then none
            else do
              let mut vmap : SpecMap Int Variant := SpecMap.empty
              for (disc, vFs) in variants do
                let poeVar ← poeVmap.get disc
                match poeVar.ty with
                | .Tuple poeVSized poeVHead none =>
                  if poeVSized.length != vFs.length then none
                  let vSized := (poeVSized.zip vFs).map fun ((off, _), rf) => (off, rf.ty)
                  vmap := (vmap.insert disc { ty := .Tuple vSized poeVHead none, tagger := poeVar.tagger }).2
                | _ => none
              mkCand (.Enum vmap poeDiscTy poeDisc tSz tAl)
          | _ => none
        if reprOpts.explicitDiscrType.isSome then tryWitnessEnum
        else
        let discTy := defaultEnumDiscTy T reprOpts discTyOpt
        let minAl : Nat := match reprOpts.alignModif with
          | some (.Align a) => a
          | _ => 1
        let inhabVariants := variants.filter fun (_, fs) => fs.all (fun sf => tyLayoutInhabited sf.ty)
        -- 1. Try 2-variant single-niche NPO (with alignment-sorted multi-field payload support).
        let tryNpo : Option ResolvedTy := match variants with
          | [(d0, fs0), (d1, fs1)] =>
            let tryOrder (uDisc : Int) (uFs : List ResolvedTy) (pDisc : Int) (pFs : List ResolvedTy) :
                Option ResolvedTy := do
              if !(uFs.all (fun sf => tyLayoutInhabited sf.ty) &&
                   pFs.all (fun sf => tyLayoutInhabited sf.ty)) then none
              let uAll1Zst := uFs.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1))
              let (pSized, cursor, pAl) ← layoutFieldsSortedByAlign T none 0 1 pFs
              if cursor > tSz.bytes.toNat || tAl.bytes.toNat < max minAl pAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let pVty : Ty := .Tuple pSized { «end» := tSz, align := tAl, packed_align := none } none
              (pSized.zip pFs).findSome? fun ((fOff, fTy), sf) => do
                let (nOff, nIntTy, nVal, _, _) ← singleNicheForReconstruct? T fTy
                let .Sized cells := sf.pointee.unsafe_cells | none
                let absOff := fOff.bytes.toNat + nOff
                let nSz := nIntTy.size.bytes.toNat
                let overlapsCell := cells.any fun (cOff, cSz) =>
                  let cs := cOff.bytes.toNat
                  let cl := cSz.bytes.toNat
                  cl > 0 && absOff < cs + cl && cs < absOff + nSz
                if overlapsCell then none
                else
                  let tryUSized (uSized : List (Offset × Ty)) : Option ResolvedTy := do
                    let uVty : Ty := .Tuple uSized { «end» := tSz, align := tAl, packed_align := none } none
                    let uTagger : SpecMap Offset (IntType × Int) :=
                      (SpecMap.empty.insert ⟨absOff⟩ (nIntTy, nVal)).2
                    let vmap : SpecMap Int Variant :=
                      (((SpecMap.empty : SpecMap Int Variant).insert uDisc { ty := uVty, tagger := uTagger }).2.insert
                        pDisc { ty := pVty, tagger := SpecMap.empty }).2
                    let discr : Discriminator :=
                      .Branch ⟨absOff⟩ nIntTy (.Known pDisc)
                        ((SpecMap.empty.insert (nVal, nVal + 1) (.Known uDisc)).2)
                    mkCand (.Enum vmap discTy discr tSz tAl)
                  if uAll1Zst then
                    tryUSized (uFs.map fun sf => (Size.ZERO, sf.ty))
                  else
                    let afterHit := do
                      let (uSizedAfter, uEndAfter, uAlAfter) ← layoutFieldsSortedByAlign T none (absOff + nSz) 1 uFs
                      if uEndAfter <= tSz.bytes.toNat && tAl.bytes.toNat >= max minAl uAlAfter then
                        tryUSized uSizedAfter
                      else none
                    let beforeHit := do
                      let (uSizedBefore, uEndBefore, uAlBefore) ← layoutFieldsSortedByAlign T none 0 1 uFs
                      if uEndBefore <= absOff && tAl.bytes.toNat >= max minAl uAlBefore then
                        tryUSized uSizedBefore
                      else none
                    afterHit <|> beforeHit
            tryOrder d0 fs0 d1 fs1 <|> tryOrder d1 fs1 d0 fs0
          | _ => none
        -- 2. Try tagless `Variants::Single` (0 or 1 inhabited variants, using recorded offsets or align-sorted/seq).
        let trySingle : Option ResolvedTy :=
          if inhabVariants.length > 1 then none
          else
            let tryPerVar (layoutVar : Int → List ResolvedTy → Option (List (Offset × Ty) × Nat × Nat)) :
                Option ResolvedTy := do
              let isRust1ZstAbiUninhab : Bool :=
                reprOpts.reprAlgo == .Rust && reprOpts.explicitDiscrType.isNone &&
                inhabVariants.isEmpty && !variants.isEmpty &&
                variants.all (fun (_, vFs) =>
                  vFs.any (fun sf => tyDefinitelyRustcAbiUninhabited sf.ty) &&
                  vFs.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1)))
              let mut accAl := if isRust1ZstAbiUninhab then 1 else minAl
              let mut maxEnd := 0
              let mut vmap : SpecMap Int Variant := SpecMap.empty
              for (disc, vFs) in variants do
                let (vSized, cursor, vAl) ← layoutVar disc vFs
                accAl := max accAl vAl
                maxEnd := max maxEnd cursor
                let vty : Ty := .Tuple vSized { «end» := tSz, align := tAl, packed_align := none } none
                vmap := (vmap.insert disc { ty := vty, tagger := SpecMap.empty }).2
              if maxEnd > tSz.bytes.toNat || tAl.bytes.toNat < accAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let disc := match inhabVariants with
                | [(liveDisc, _)] => Discriminator.Known liveDisc
                | _ => Discriminator.Invalid
              mkCand (.Enum vmap discTy disc tSz tAl)
            let tryRecorded := match poe.pointeeFieldOffsets?, inhabVariants with
              | some offs, [(liveDisc, _)] =>
                tryPerVar fun disc vFs =>
                  if disc == liveDisc && offs.length == vFs.length then do
                    let mut maxEnd := 0
                    let mut accAl := 1
                    let mut vs : List (Offset × Ty) := []
                    for (o, sf) in offs.zip vFs do
                      let (sz, al) ← sizedLayoutOf? T sf.ty
                      maxEnd := max maxEnd (o + sz)
                      accAl := max accAl al
                      vs := vs ++ [(⟨o⟩, sf.ty)]
                    return (vs, maxEnd, accAl)
                  else layoutFieldsSortedByAlign T none 0 1 vFs
              | _, _ => none
            tryRecorded <|>
              tryPerVar (fun _ vFs => layoutFieldsSortedByAlign T none 0 1 vFs) <|>
              tryPerVar (fun _ vFs => do
                let fsas ← vFs.mapM fun sf => sizedLayoutOf? T sf.ty
                let (offs, cursor, vAl) := reprCFields none 0 1 fsas
                return ((offs.zip vFs).map fun (o, sf) => (⟨o⟩, sf.ty), cursor, vAl))
        -- 3. Try tagged multi-variant enum (tag before fields or tag after align-sorted fields).
        let tryTagged : Option ResolvedTy :=
          let tagCands : List IntType := [
            { signed := .Unsigned, size := ⟨1⟩ },
            { signed := .Unsigned, size := ⟨2⟩ },
            { signed := .Unsigned, size := ⟨4⟩ },
            { signed := .Unsigned, size := ⟨8⟩ },
            discTy,
            { signed := .Signed, size := ⟨1⟩ },
            { signed := .Signed, size := ⟨2⟩ },
            { signed := .Signed, size := ⟨4⟩ },
            { signed := .Signed, size := ⟨8⟩ }
          ]
          tagCands.findSome? fun tagTy => do
            let tagAl ← tagTy.align? T
            let tagSz := tagTy.size.bytes.toNat
            let tagAlN := tagAl.bytes.toNat
            let tryTagHead : Option ResolvedTy := do
              let mut accAl := max minAl tagAlN
              let mut maxEnd := tagSz
              let mut vmap : SpecMap Int Variant := SpecMap.empty
              let mut inhabDiscs : List Int := []
              for (disc, vFs) in variants do
                let (vSized, cursor, vAl) ← layoutFieldsSortedByAlign T none tagSz tagAlN vFs
                accAl := max accAl vAl
                maxEnd := max maxEnd cursor
                let vty : Ty := .Tuple vSized { «end» := tSz, align := tAl, packed_align := none } none
                let vLayoutInhab := vFs.all (fun sf => tyLayoutInhabited sf.ty)
                let tagger := if vLayoutInhab then (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2 else SpecMap.empty
                if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
                vmap := (vmap.insert disc { ty := vty, tagger }).2
              if maxEnd > tSz.bytes.toNat || tAl.bytes.toNat < accAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let discriminator := buildTaggedDiscriminator tagTy inhabDiscs
              mkCand (.Enum vmap discTy discriminator tSz tAl)
            let tryTagTail : Option ResolvedTy := do
              let mut maxCursor := 0
              let mut maxPayloadAl := max minAl tagAlN
              let mut perVar : List (Int × List ResolvedTy × List (Offset × Ty)) := []
              for (disc, vFs) in variants do
                let (vSized, cursor, vAl) ← layoutFieldsSortedByAlign T none 0 1 vFs
                maxCursor := max maxCursor cursor
                maxPayloadAl := max maxPayloadAl vAl
                perVar := perVar ++ [(disc, vFs, vSized)]
              let tagOff := alignUp maxCursor tagAlN
              let maxEnd := tagOff + tagSz
              if maxEnd > tSz.bytes.toNat || tAl.bytes.toNat < maxPayloadAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let mut vmap : SpecMap Int Variant := SpecMap.empty
              let mut inhabDiscs : List Int := []
              for (disc, vFs, vSized) in perVar do
                let vty : Ty := .Tuple vSized { «end» := tSz, align := tAl, packed_align := none } none
                let vLayoutInhab := vFs.all (fun sf => tyLayoutInhabited sf.ty)
                let tagger := if vLayoutInhab then (SpecMap.empty.insert ⟨tagOff⟩ (tagTy, disc)).2 else SpecMap.empty
                if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
                vmap := (vmap.insert disc { ty := vty, tagger }).2
              let cmap := inhabDiscs.foldl (fun (m : SpecMap (Int × Int) Discriminator) d =>
                (m.insert (d, d + 1) (.Known d)).2) SpecMap.empty
              let discriminator : Discriminator := .Branch ⟨tagOff⟩ tagTy .Invalid cmap
              mkCand (.Enum vmap discTy discriminator tSz tAl)
            tryTagHead <|> tryTagTail
        tryWitnessEnum <|> tryNpo <|> trySingle <|> tryTagged
      | _ => none
    | .union fields reprOpts _ =>
      if reprOpts.reprAlgo != .Rust || reprOpts.transparent then none
      else match targetPi.layout with
      | .Sized tSz tAl =>
        let uFields := fields.map fun rf => (Size.ZERO, rf.ty)
        let chunks := normalizeOffsetSizeCells (uFields.foldl (fun acc (off, fty) =>
          acc ++ shiftCells off (tyDataChunks T fty)) [])
        mkCand (.Union uFields chunks tSz tAl)
      | _ => none
    | _ => none

/-- Resolve a missing (non-`rustc`-fixed) ADT instantiation via Tier 2 (deterministic repr)
    then Tier 3 (`clientOracle`, or canonical `HasRepr`-valid synthesis), verifying every
    produced layout with `checkAdtHasRepr`. -/
@[nospecialize] def resolveMissingAdt? (T : Type) [Target T] (prog : Program)
    (clientOracle : LayoutOracle) (adt : PolyAdtDecl)
    (rTys : List ResolvedTy) (mConsts : List Int)
    (rTraits : List ResolvedTraitRef := [])
    (resolveField : MonoEnv → PolyTyId → Except String ResolvedTy)
    (cEnumMinBytes : Nat := 4)
    (traitArgKeys : List (Option TraitArgKey) := [])
    (targetPoEntry? : Option OracleEntry := none)
    (embeddedTy? : Option Ty := none) :
    Except String ResolvedTy := do
  let isPhantomPinned := adt.isPhantomPinned
  let isUnsafePinned := adt.isUnsafePinned
  let isPinnedLeaf := isPhantomPinned || isUnsafePinned
  let isUnsafeWrapper := adt.isUnsafeCell || isUnsafePinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  if isUnsafeWrapper && matchesKindOpaque adt.kind then
    let some inner := rTys.head?
      | throw s!"UnsafeCell/UnsafePinned (#{adt.id}) missing type argument"
    let r ← buildTransparentTuple? T [inner] { transparent := true } true isPinnedLeaf
    let (rawU, rawUU) :=
      if isUnsafePinned then (false, false)
      else (inner.isRawUnpin, inner.isRawUnsafeUnpin)
    let r' : ResolvedTy := { r with
      pointee := { r.pointee with unpin := rawU && rawUU }
      rawUnpin? := some rawU
      rawUnsafeUnpin? := some rawUU }
    checkAdtHasRepr T prog (.struct [inner] { transparent := true } true isPinnedLeaf false) r' cEnumMinBytes
    return r'
  let env : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
  let spec : AdtReprSpec ← match adt.kind with
    | .Struct fields =>
      pure (.struct (← fields.mapM (resolveField env)) adt.repr isUnsafeWrapper isPhantomPinned isUnit)
    | .Union fields =>
      pure (.union (← fields.mapM (resolveField env)) adt.repr isPhantomPinned)
    | .Enum variants =>
      let rVars ← variants.mapM fun (_, disc, fs) => do
        return (disc, ← fs.mapM (resolveField env))
      pure (.enum rVars adt.repr isPhantomPinned adt.enumDiscrTy)
    | .Opaque | .Alias _ =>
      throw s!"cannot synthesize layout for opaque/alias Adt `{adt.name}` (#{adt.id})"
  let structuralRawUnpin : Bool := match spec with
    | .struct fields _ _ _ _ => !isPinnedLeaf && fields.all (·.isRawUnpin)
    | .union fields _ _ => !isPinnedLeaf && fields.all (·.isRawUnpin)
    | .enum variants _ _ _ => !isPinnedLeaf && variants.all fun (_, fs) => fs.all (·.isRawUnpin)
    | .opaque _ _ => !isPinnedLeaf
  let structuralRawUnsafeUnpin : Bool := match spec with
    | .struct fields _ _ _ _ => !isPinnedLeaf && fields.all (·.isRawUnsafeUnpin)
    | .union fields _ _ => !isPinnedLeaf && fields.all (·.isRawUnsafeUnpin)
    | .enum variants _ _ _ => !isPinnedLeaf && variants.all fun (_, fs) => fs.all (·.isRawUnsafeUnpin)
    | .opaque _ _ => !isPinnedLeaf
  let evalMarkerRule (rule : PolyUnpinRule) (structural : Bool)
      (getVar : ResolvedTy → Bool) (traitName : String) : Except String Bool :=
    match evalMarkerRule? rule rTys (some structural) getVar with
    | some b => return b
    | none =>
      throw s!"out-of-scope: complex-unpin-impl: cannot determine {traitName} for `{adt.name}` (#{adt.id}) without rustc oracle"
  let expectedRawUnpin? : Except String Bool :=
    evalMarkerRule adt.unpinRule structuralRawUnpin ResolvedTy.isRawUnpin "Unpin"
  let expectedRawUnsafeUnpin? : Except String Bool :=
    evalMarkerRule adt.unsafeUnpinRule structuralRawUnsafeUnpin ResolvedTy.isRawUnsafeUnpin "UnsafeUnpin"
  let applyUnpinRule (r : ResolvedTy) : Except String ResolvedTy := do
    let rawU ← expectedRawUnpin?
    let rawUU ← expectedRawUnsafeUnpin?
    return { r with
      pointee := { r.pointee with unpin := rawU && rawUU }
      rawUnpin? := some rawU
      rawUnsafeUnpin? := some rawUU }
  match ← computeDeterministicLayout? T spec adt.enumDiscrTy cEnumMinBytes with
  | some det =>
    let det' ← applyUnpinRule det
    checkAdtHasRepr T prog spec det' cEnumMinBytes
    return det'
  | none =>
    let mNomKeys := rTys.map (·.nominalKey)
    let clientLk := clientOracle.lookup? adt.id mNomKeys mConsts (normTraitArgKeys traitArgKeys)
    let clientHit? ← match clientLk with
      | some ce =>
        if ce.pointeeOnly then
          pure none
        else
          match ce.pointeeInfo with
          | none => pure none
          | some pi =>
            let rawU ← expectedRawUnpin?
            let rawUU ← expectedRawUnsafeUnpin?
            let expUnpin := rawU && rawUU
            let targetOk := match targetPoEntry?.bind (·.pointeeInfo) with
              | some tPi => pi == tPi
              | none => true
            if pi.unpin != expUnpin || !targetOk then
              pure none
            else
              let r : ResolvedTy := { ty := ce.monoTy, pointee := pi, rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU }
              match checkAdtHasRepr T prog spec r cEnumMinBytes with
              | .ok () => pure (some r)
              | .error _ => pure none
      | none => pure none
    match clientHit? with
    | some r => return r
    | none =>
      let embeddedHit? ← match embeddedTy? with
        | none => pure none
        | some eTy =>
          let rawU ← expectedRawUnpin?
          let rawUU ← expectedRawUnsafeUnpin?
          let expUnpin := rawU && rawUU
          let piOpt : Option PointeeInfo := match spec, eTy with
            | .struct fields _ isUC isPP _, .Tuple sizedFields _ _ =>
              let (specSized, specUnsized) := splitStructFields fields
              (structPointeeInfo? T eTy specSized specUnsized sizedFields isUC isPP).toOption
            | .union fields _ isPP, .Union _ _ sz al =>
              let frz := fields.all (·.pointee.freeze)
              some {
                layout := .Sized sz al
                inhabited := true
                unsafe_cells := .Sized (if frz || sz.raw == 0 then [] else [(Size.ZERO, sz)])
                freeze := frz
                unpin := if isPP then false else fields.all (·.pointee.unpin)
              }
            | .enum variants _ isPP _, .Enum vmap _ disc sz al =>
              let singleLive? := match disc with
                | .Known d =>
                  match vmap.get d, variants.find? (·.1 == d) with
                  | some v, some (_, specFs) =>
                    if v.tagger.entries.isEmpty then
                      match v.ty with
                      | .Tuple vSized _ none => some (vSized, specFs)
                      | _ => none
                    else none
                  | _, _ => none
                | _ => none
              some (buildEnumPointee variants singleLive? sz al isPP)
            | _, _ => none
          match piOpt with
          | none => pure none
          | some pi =>
            let targetOk := match targetPoEntry?.bind (·.pointeeInfo) with
              | some tPi => pi == tPi
              | none => true
            if pi.unpin != expUnpin || !targetOk then pure none
            else
              let r : ResolvedTy := { ty := eTy, pointee := pi, rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU }
              match checkAdtHasRepr T prog spec r cEnumMinBytes with
              | .ok () => pure (some r)
              | .error _ => pure none
      match embeddedHit? with
      | some r => return r
      | none =>
        let effTargetPo? : Option OracleEntry := targetPoEntry?.orElse fun _ =>
          match clientLk with
          | some ce => if ce.pointeeOnly then some ce else none
          | none => none
        let poReconstructed? ← match effTargetPo? with
          | some poe =>
            match poe.pointeeInfo with
            | some tPi =>
              let rawU ← expectedRawUnpin?
              let rawUU ← expectedRawUnsafeUnpin?
              pure (reconstructFromPointeeEntry? T prog spec poe tPi rawU rawUU adt.enumDiscrTy cEnumMinBytes)
            | none => pure none
          | none => pure none
        match poReconstructed? with
        | some r => return r
        | none =>
          let syn ← synthesizeFallbackLayout? T spec adt.enumDiscrTy
          let syn' ← applyUnpinRule syn
          let synMatched? : Option ResolvedTy :=
            match embeddedTy?, syn'.ty with
            | some (.Enum _ _ (.Branch _ eDiscIntTy _ _) _ _),
              .Enum ⟨vEntries⟩ dt (.Branch off sDiscIntTy fb children) sz al =>
              if sDiscIntTy.size == eDiscIntTy.size && sDiscIntTy.signed != eDiscIntTy.signed then
                let vEntries' := vEntries.map fun (k, v) =>
                  let tagger' := SpecMap.mk (v.tagger.entries.map fun (toff, (it, tv)) =>
                    (toff, (if it == sDiscIntTy then eDiscIntTy else it, tv)))
                  (k, { v with tagger := tagger' })
                let cand : ResolvedTy := {
                  syn' with
                  ty := .Enum ⟨vEntries'⟩ dt (.Branch off eDiscIntTy fb children) sz al
                }
                match checkAdtHasRepr T prog spec cand cEnumMinBytes with
                | .ok () => some cand
                | .error _ => none
              else none
            | _, _ => none
          match synMatched? with
          | some r => return r
          | none =>
            checkAdtHasRepr T prog spec syn' cEnumMinBytes
            return syn'
where
  matchesKindOpaque : PolyAdtKind → Bool
    | .Opaque => true
    | _ => false

/-! ## Demand-Driven Oracle Completion Across Reachable Functions -/

private def findAdtDecl? (bundle : PolyBundle) (id : Nat) : Except String PolyAdtDecl :=
  match bundle.adts.find? (·.id == id) with
  | some a => return a
  | none => throw s!"missing PolyAdtDecl {id}"

private def findPolyFun? (bundle : PolyBundle) (id : Nat) : Except String PolyFunction :=
  match bundle.functions.find? (·.id == id) with
  | some f => return f
  | none => throw (bundle.formatMissingFunError id)

private def findImpl? (bundle : PolyBundle) (id : Nat) : Except String PolyTraitImpl :=
  match bundle.traitImpls.find? (·.id == id) with
  | some ti => return ti
  | none => throw s!"missing PolyTraitImpl {id}"

private def getPolyTyDef? (bundle : PolyBundle) (id : PolyTyId) : Except String PolyTyDef :=
  if h : id < bundle.polyTypes.size then return bundle.polyTypes[id]
  else throw s!"invalid PolyTyId {id}"

private def getTraitRef? (bundle : PolyBundle) (id : TraitRefId) : Except String PolyTraitRefDef :=
  if h : id < bundle.traitRefs.size then return bundle.traitRefs[id]
  else throw s!"invalid TraitRefId {id}"

private abbrev AdtKey := Nat × List NominalTyKey × List Int × List (Option TraitArgKey)

private def evalPolyNomKey (T : Type) [Target T] (b : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) (fuel : Nat := 64) : NominalTyKey :=
  (evalNominalTyKey? T b env id fuel).toOption.getD .unknown

private def evalPolyTraitArgKeys? (T : Type) [Target T] (b : PolyBundle) (env : MonoEnv)
    (trIds : List TraitRefId) (fuel : Nat := 64) : Except String (List (Option TraitArgKey)) := do
  return normTraitArgKeys (← trIds.mapM (evalTraitArgKey? T b env · fuel))

private def stubMarkersForKey (b : PolyBundle) (nk : NominalTyKey) (fuel : Nat := 24) :
    Bool × Bool × Bool :=
  match fuel with
  | 0 => (true, true, true)
  | fuel' + 1 =>
    match nk with
    | .int _ _ | .bool | .char | .rawByte | .never | .str
    | .rawPtr _ _ | .nonNull _ | .dynMetadata _ | .vtablePtr _
    | .fnDef _ | .fnPtr _ _ _ _ | .ptrMetadata _ => (true, true, true)
    | .ref _ _ => (true, true, true)
    | .box _ none => (true, true, true)
    | .box _ (some a) => stubMarkersForKey b a fuel'
    | .array e len => if len == 0 then (true, true, true) else stubMarkersForKey b e fuel'
    | .slice e | .pattern e _ => stubMarkersForKey b e fuel'
    | .dynTrait _ f _ ru ruu .. => (f, ru, ruu)
    | .adt dId subNoms subConsts =>
      match b.oracle.entries.find? (fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts &&
          e.pointeeInfo.isSome) with
      | some e =>
        match e.pointeeInfo with
        | some pi => (pi.freeze, e.rawUnpin?.getD pi.unpin, e.rawUnsafeUnpin?.getD pi.unpin)
        | none => (true, true, true)
      | none =>
        match b.adts.find? (·.id == dId) with
        | none => (true, true, true)
        | some adt =>
          if adt.isPhantomPinned || adt.isUnsafePinned then (true, false, false)
          else if adt.isPhantomData then
            let (_, u0, _) := match subNoms[0]? with
              | some s0 => stubMarkersForKey b s0 fuel'
              | none => (true, true, true)
            (true, u0, true)
          else if adt.isBox then
            match subNoms[1]? with
            | some a1 => stubMarkersForKey b a1 fuel'
            | none => (true, true, true)
          else if adt.isUnsafeCell then
            let (_, u0, uu0) := match subNoms[0]? with
              | some s0 => stubMarkersForKey b s0 fuel'
              | none => (true, true, true)
            (false, u0, uu0)
          else
            let ruleVal (r : PolyUnpinRule) (pick : Bool × Bool × Bool → Bool) (defVal : Bool) : Bool :=
              match r with
              | .Always v => v
              | .IfTypeVars mVars _ isNeg =>
                if mVars.any (fun v => subNoms[v]?.isNone) then defVal
                else
                  let cond := mVars.all (fun v => match subNoms[v]? with | some sn => pick (stubMarkersForKey b sn fuel') | none => false)
                  if isNeg then !cond else cond
              | .Structural =>
                subNoms.foldl (fun acc sn => acc && pick (stubMarkersForKey b sn fuel')) true
              | .Unknown => defVal
            (ruleVal adt.freezeRule (·.1) true,
             ruleVal adt.unpinRule (·.2.1) true,
             ruleVal adt.unsafeUnpinRule (·.2.2) true)
    | .float _ | .unsupported _ | .unknown => (true, true, true)

private def stubInhabForKey (b : PolyBundle) (nk : NominalTyKey) (fallback : Bool) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => fallback
  | fuel' + 1 =>
    match nk with
    | .never => false
    | .int _ _ | .bool | .char | .rawByte | .str
    | .rawPtr _ _ | .nonNull _ | .dynMetadata _ | .vtablePtr _
    | .fnDef _ | .fnPtr _ _ _ _ | .ptrMetadata _ | .dynTrait .. | .slice _ => true
    | .ref _ p | .box p none => stubInhabForKey b p fallback fuel'
    | .box p (some a) => stubInhabForKey b p fallback fuel' && stubInhabForKey b a fallback fuel'
    | .array e len => len == 0 || stubInhabForKey b e fallback fuel'
    | .pattern base _ => stubInhabForKey b base fallback fuel'
    | .adt dId subNoms subConsts =>
      match b.oracle.entries.find? (fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts &&
          e.pointeeInfo.isSome) with
      | some e => (e.pointeeInfo.map (·.inhabited)).getD fallback
      | none =>
        match b.adts.find? (·.id == dId) with
        | some adt =>
          if adt.kind == .Enum [] then false else fallback
        | none => fallback
    | .float _ | .unsupported _ | .unknown => fallback

private def upsertOracleEntry (b : PolyBundle) (e : OracleEntry) : PolyBundle :=
  let same (cur : OracleEntry) : Bool :=
    cur.matchesKey e.declId e.typeArgKeys e.constArgs e.traitArgKeys
  let pick (oldE newE : OracleEntry) : OracleEntry :=
    if !oldE.pointeeOnly && newE.pointeeOnly && !oldE.isCycleStub then oldE else newE
  let rec go (xs : List OracleEntry) (replaced : Bool) : List OracleEntry :=
    match xs with
    | [] => if replaced then [] else [e]
    | x :: rest =>
      if same x then
        if replaced then go rest true
        else pick x e :: go rest true
      else x :: go rest replaced
  withOracleEntries b (go b.oracle.entries false)

private def collectEmbeddedPtrPointees (ty : Ty) (nk : NominalTyKey) (fuel : Nat) :
    List (Nat × List NominalTyKey × List Int × PointeeInfo) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match ty, nk with
    | .Ptr (.Ref _ ipi), .ref _ (.adt dId subNoms subConsts) =>
      [(dId, subNoms, subConsts, ipi)]
    | .Ptr (.Box ipi), .box (.adt dId subNoms subConsts) _ =>
      [(dId, subNoms, subConsts, ipi)]
    | .Ptr (.Box ipi), .adt _ (.adt dId subNoms subConsts :: _) _ =>
      [(dId, subNoms, subConsts, ipi)]
    | .Tuple sfs _ u?, .adt _ subNoms _ =>
      let fTys := sfs.map Prod.snd ++ u?.toList
      (fTys.zip subNoms).flatMap fun (ft, fnk) =>
        collectEmbeddedPtrPointees ft fnk fuel'
    | .Array ety _, .array enk _ =>
      collectEmbeddedPtrPointees ety enk fuel'
    | .Slice ety, .slice enk =>
      collectEmbeddedPtrPointees ety enk fuel'
    | .PatternedPrim bt _, .pattern enk _ =>
      collectEmbeddedPtrPointees bt enk fuel'
    | _, .pattern enk none =>
      collectEmbeddedPtrPointees ty enk fuel'
    | _, _ => []
termination_by structural fuel

private def mkNomKeyStubEnv (noms : List NominalTyKey) (consts : List Int) : MonoEnv :=
  { tyArgs := noms.map fun nk =>
      { ty := .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
        pointee := { layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
        nominalKey := nk }
    constArgs := consts
    traitArgs := [] }

mutual
  private def collectHintsFromTyAndAdt (T : Type) [Target T] (bundle : PolyBundle)
      (adt : PolyAdtDecl) (env : MonoEnv) (ty : Ty) (fuel : Nat) :
      List (Nat × List NominalTyKey × List Int × PointeeInfo) ×
      List (Nat × List NominalTyKey × List Int × Ty) :=
    match fuel with
    | 0 => ([], [])
    | fuel' + 1 =>
      match adt.kind, ty with
      | .Struct fs, .Tuple sfs _ u? =>
        let fTys := sfs.map Prod.snd ++ u?.toList
        (fTys.zip fs).foldl (fun (ps, ts) (ft, fid) =>
          let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
          (ps ++ p1, ts ++ t1)) ([], [])
      | .Union fs, .Union ufs _ _ _ =>
        ((ufs.map Prod.snd).zip fs).foldl (fun (ps, ts) (ft, fid) =>
          let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
          (ps ++ p1, ts ++ t1)) ([], [])
      | .Enum vs, .Enum vmap _ _ _ _ =>
        vs.foldl (fun (ps, ts) (_, disc, fs) =>
          match vmap.get disc with
          | some var =>
            match var.ty with
            | .Tuple vSized _ none =>
              ((vSized.map Prod.snd).zip fs).foldl (fun (ps0, ts0) (ft, fid) =>
                let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
                (ps0 ++ p1, ts0 ++ t1)) (ps, ts)
            | _ => (ps, ts)
          | none => (ps, ts)) ([], [])
      | _, _ => ([], [])
  termination_by structural fuel

  private def collectHintsFromTyAndPoly (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (ty : Ty) (pid : PolyTyId) (fuel : Nat) :
      List (Nat × List NominalTyKey × List Int × PointeeInfo) ×
      List (Nat × List NominalTyKey × List Int × Ty) :=
    match fuel with
    | 0 => ([], [])
    | fuel' + 1 =>
      match bundle.polyTypes[pid]? with
      | none => ([], [])
      | some (.Ref _ ptId) =>
        match ty with
        | .Ptr (.Ref _ ipi) =>
          match evalPolyNomKey T bundle env ptId 24 with
          | .adt dId subNoms subConsts => ([(dId, subNoms, subConsts, ipi)], [])
          | _ => ([], [])
        | _ => ([], [])
      | some (.Box ptId _) =>
        match ty with
        | .Ptr (.Box ipi) =>
          match evalPolyNomKey T bundle env ptId 24 with
          | .adt dId subNoms subConsts => ([(dId, subNoms, subConsts, ipi)], [])
          | _ => ([], [])
        | _ => ([], [])
      | some (.Array elemId _) =>
        match ty with
        | .Array ety _ => collectHintsFromTyAndPoly T bundle env ety elemId fuel'
        | _ => ([], [])
      | some (.Slice elemId) =>
        match ty with
        | .Slice ety => collectHintsFromTyAndPoly T bundle env ety elemId fuel'
        | _ => ([], [])
      | some (.Pattern baseId _) =>
        match ty with
        | .PatternedPrim bt _ => collectHintsFromTyAndPoly T bundle env bt baseId fuel'
        | _ => collectHintsFromTyAndPoly T bundle env ty baseId fuel'
      | some (.Adt dId subTArgs subCArgs _) =>
        match bundle.adts.find? (·.id == dId) with
        | none => ([], [])
        | some subAdt =>
          let subNoms := subTArgs.map (evalPolyNomKey T bundle env · 24)
          match subCArgs.mapM (fun c => (resolveConstInt? T bundle env c).toOption) with
          | none => ([], [])
          | some subConsts =>
            match subAdt.kind with
            | .Alias inner =>
              collectHintsFromTyAndPoly T bundle (mkNomKeyStubEnv subNoms subConsts) ty inner fuel'
            | _ =>
              if subAdt.isBox then
                match ty, subTArgs[0]? with
                | .Ptr (.Box ipi), some ptId =>
                  match evalPolyNomKey T bundle env ptId 24 with
                  | .adt pId pNoms pConsts => ([(pId, pNoms, pConsts, ipi)], [])
                  | _ => ([], [])
                | _, _ => ([], [])
              else if subAdt.isTuple then
                match ty with
                | .Tuple sfs _ u? =>
                  let fTys := sfs.map Prod.snd ++ u?.toList
                  (fTys.zip subTArgs).foldl (fun (ps, ts) (ft, fid) =>
                    let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
                    (ps ++ p1, ts ++ t1)) ([], [])
                | _ => ([], [])
              else if subAdt.isUnsafeCell || subAdt.isUnsafePinned then
                match ty, subTArgs[0]? with
                | .Tuple [(_, fty)] _ none, some innerId =>
                  collectHintsFromTyAndPoly T bundle env fty innerId fuel'
                | .Tuple _ _ (some uty), some innerId =>
                  collectHintsFromTyAndPoly T bundle env uty innerId fuel'
                | _, _ => ([], [])
              else
                let (ps, ts) := collectHintsFromTyAndAdt T bundle subAdt (mkNomKeyStubEnv subNoms subConsts) ty fuel'
                (ps, (dId, subNoms, subConsts, ty) :: ts)
      | _ => ([], [])
  termination_by structural fuel
end

private def findEmbeddedPtrPointeeInBundle? (T : Type) [Target T] (bundle : PolyBundle)
    (targetDeclId : Nat) (targetNoms : List NominalTyKey) (targetConsts : List Int) :
    Option PointeeInfo :=
  bundle.oracle.entries.findSome? fun oe =>
    if oe.isCycleStub || oe.isCycleScratch || oe.pointeeOnly then none
    else match bundle.adts.find? (·.id == oe.declId) with
      | none => none
      | some oeAdt =>
        let (ps, _) := collectHintsFromTyAndAdt T bundle oeAdt (mkNomKeyStubEnv oe.typeArgKeys oe.constArgs) oe.monoTy 16
        ps.findSome? fun (edId, edNoms, edConsts, epi) =>
          if edId == targetDeclId && edNoms == targetNoms && edConsts == targetConsts then some epi else none

private def findEmbeddedPtrPointeesInBundle (T : Type) [Target T] (bundle : PolyBundle)
    (targetDeclId : Nat) (targetNoms : List NominalTyKey) (targetConsts : List Int) :
    List PointeeInfo :=
  Id.run do
    let mut acc : List PointeeInfo := []
    for oe in bundle.oracle.entries do
      if oe.isCycleStub || oe.isCycleScratch || oe.pointeeOnly then continue
      if let some oeAdt := bundle.adts.find? (·.id == oe.declId) then
        let (ps, _) := collectHintsFromTyAndAdt T bundle oeAdt (mkNomKeyStubEnv oe.typeArgKeys oe.constArgs) oe.monoTy 16
        for (edId, edNoms, edConsts, epi) in ps do
          if edId == targetDeclId && edNoms == targetNoms && edConsts == targetConsts && !acc.contains epi then
            acc := acc ++ [epi]
    return acc

private def findEmbeddedAdtTyInBundle? (T : Type) [Target T] (bundle : PolyBundle)
    (targetDeclId : Nat) (targetNoms : List NominalTyKey) (targetConsts : List Int) :
    Option Ty :=
  bundle.oracle.entries.findSome? fun oe =>
    if oe.isCycleStub || oe.isCycleScratch || oe.pointeeOnly then none
    else match bundle.adts.find? (·.id == oe.declId) with
      | none => none
      | some oeAdt =>
        let (_, ts) := collectHintsFromTyAndAdt T bundle oeAdt (mkNomKeyStubEnv oe.typeArgKeys oe.constArgs) oe.monoTy 16
        ts.findSome? fun (edId, edNoms, edConsts, ety) =>
          if edId == targetDeclId && edNoms == targetNoms && edConsts == targetConsts then some ety else none

private def placeholderPointeeForMeta (mk : PointerMetaKind) : PointeeInfo × Ty :=
  match mk with
  | .None =>
    ({ layout := .Sized Size.ZERO Align.ONE
       inhabited := true
       unsafe_cells := .Sized []
       freeze := true
       unpin := true },
     .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none)
  | .ElementCount =>
    ({ layout := .Slice Size.ZERO Align.ONE
       inhabited := true
       unsafe_cells := .Slice []
       freeze := true
       unpin := true },
     .Slice (.Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none))
  | .VTablePointer tn =>
    ({ layout := .TraitObject tn
       inhabited := true
       unsafe_cells := .TraitObject
       freeze := false
       unpin := false },
     .TraitObject tn)

private def placeholderTyForLayout : LayoutStrategy → Ty
  | .Sized sz al => .Tuple [] { «end» := sz, align := al, packed_align := none } none
  | .Slice sz al =>
    .Slice (.Tuple [] { «end» := sz, align := al, packed_align := none } none)
  | .TraitObject tn => .TraitObject tn
  | .Tuple head tail =>
    .Tuple [] head (some (placeholderTyForLayout tail))

private def isDirectMissingAdtNk (b : PolyBundle) (nk : NominalTyKey) : Bool :=
  match nk with
  | .adt dId subNoms subConsts =>
    match b.adts.find? (·.id == dId) with
    | none => true
    | some a =>
      if a.isBox || a.isPhantomData || a.isPhantomPinned || a.isGlobalAlloc ||
          a.isUnsafeCell || a.isUnsafePinned || a.isTuple then
        false
      else
        !(b.oracle.entries.any fun ae =>
          !ae.isCycleStub && !ae.isCycleScratch &&
          ae.declId == dId && ae.constArgs == subConsts && ae.typeArgKeys == subNoms)
  | _ => false

private def placeholderTyForPointee (pi : PointeeInfo) : Ty :=
  opaqueWitnessTy pi

mutual
  private def resolvedTraitRefHasCycleStub : ResolvedTraitRef → Bool
    | .Impl _ tyArgs _ traitArgs =>
      tyArgs.any (·.isCycleStub) || resolvedTraitRefListHasCycleStub traitArgs
    | .Builtin _ assocTypes _ =>
      assocTypes.any (fun (_, r) => r.isCycleStub)
    | .Dyn _ typeArgs _ _ _ _ _ _ =>
      typeArgs.any (·.isCycleStub)
    | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => false

  private def resolvedTraitRefListHasCycleStub : List ResolvedTraitRef → Bool
    | [] => false
    | tr :: rest => resolvedTraitRefHasCycleStub tr || resolvedTraitRefListHasCycleStub rest
end

private def poOffsetsFor (adt : PolyAdtDecl) (ty : Ty) : Option (List Nat) :=
  match adt.kind, ty with
  | .Struct _, .Tuple sfs head (some _) => some (sfs.map (·.1.bytes.toNat) ++ [head.«end».bytes.toNat])
  | .Struct _, .Tuple sfs _ none => some (sfs.map (·.1.bytes.toNat))
  | .Enum _, .Enum vmap _ (.Known liveDisc) _ _ =>
    match (vmap.entries.find? (fun (d, _) => d == liveDisc)).map Prod.snd with
    | some v =>
      if v.tagger.entries.isEmpty then
        match v.ty with
        | .Tuple sfs _ none => some (sfs.map (·.1.bytes.toNat))
        | _ => none
      else none
    | none => none
  | _, _ => none

private def stripNewStubs (orig : PolyBundle) (updated : PolyBundle) : PolyBundle :=
  let keepIds := orig.oracle.entries
  let cleaned := updated.oracle.entries.filter fun e =>
    (!e.isCycleStub && !e.isCycleScratch) ||
    keepIds.any (fun k =>
      k.isCycleStub == e.isCycleStub && k.isCycleScratch == e.isCycleScratch &&
      e.matchesKey k.declId k.typeArgKeys k.constArgs k.traitArgKeys)
  withOracleEntries updated cleaned

private def seedStubArgForPoly? (T : Type) [Target T] (cur : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) (forcePo : Bool) (stubInhab : Bool) (fuel : Nat := 24)
    (prog? : Option Program := none) (progDepth : Nat := 3) :
    Except String PolyBundle := do
  match fuel with
  | 0 => return cur
  | fuel' + 1 =>
    if (resolvePoly? T cur env id forcePo).isOk then
      return cur
    match ← getPolyTyDef? cur id with
    | .Array elem _ | .Slice elem | .Pattern elem _
    | .Ref _ elem | .RawPtr _ elem | .PtrMetadata elem | .DynMetadata elem =>
      seedStubArgForPoly? T cur env elem forcePo stubInhab fuel' prog? progDepth
    | .Box elem alloc? =>
      let cur1 ← match alloc? with
        | some a => seedStubArgForPoly? T cur env a false stubInhab fuel' prog? progDepth
        | none => pure cur
      seedStubArgForPoly? T cur1 env elem true stubInhab fuel' prog? progDepth
    | .Adt aDeclId aTArgs aCArgs aTrArgs =>
      let aAdt ← findAdtDecl? cur aDeclId
      let mut cur1 := cur
      for (t, tIdx) in aTArgs.zipIdx do
        let tPo := !adtUsesTypeVarByValue cur1 aAdt tIdx
        cur1 ← seedStubArgForPoly? T cur1 env t tPo stubInhab fuel' prog? progDepth
      let mConsts ← aCArgs.mapM (resolveConstInt? T cur1 env)
      if aTrArgs.length != aAdt.numTraitClauses then
        return cur1
      match aAdt.kind with
      | .Alias inner =>
        let mut rTys : List ResolvedTy := []
        for (t, tIdx) in aTArgs.zipIdx do
          let po := !adtUsesTypeVarByValue cur1 aAdt tIdx
          match resolvePoly? T cur1 env t po with
          | .ok r => rTys := rTys ++ [r]
          | .error _ =>
            match resolvePoly? T cur1 env t true with
            | .ok r => rTys := rTys ++ [r]
            | .error _ => return cur1
        let rTraits ← aTrArgs.mapM (resolveTraitRef? T cur1 env)
        let aliasEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
        return ← seedStubArgForPoly? T cur1 aliasEnv inner forcePo stubInhab fuel' prog? progDepth
      | _ => pure ()
      let mNomKeys := aTArgs.map (evalPolyNomKey T cur1 env ·)
      let mTrKeys ← evalPolyTraitArgKeys? T cur1 env aTrArgs
      let hasEntry := cur1.oracle.entries.any fun e =>
        (!e.isCycleStub || !e.pointeeOnly || forcePo) &&
        e.matchesKey aDeclId mNomKeys mConsts mTrKeys
      if hasEntry then
        return cur1
      let mut rTys : List ResolvedTy := []
      let mut okArgs := true
      let mut anyPo := false
      for (t, tIdx) in aTArgs.zipIdx do
        let po := !adtUsesTypeVarByValue cur1 aAdt tIdx
        match resolvePoly? T cur1 env t po with
        | .ok r =>
          if r.isPointeeOnly then anyPo := true
          rTys := rTys ++ [r]
        | .error _ =>
          match resolvePoly? T cur1 env t true with
          | .ok r =>
            anyPo := true
            rTys := rTys ++ [r]
          | .error _ => okArgs := false
      if !okArgs then
        return cur1
      let rTraits ← aTrArgs.mapM (resolveTraitRef? T cur1 env)
      let mk ← resolveMetaKind? T cur1 env id
      let (basePi, stubTy) := placeholderPointeeForMeta mk
      let stubNk : NominalTyKey := .adt aAdt.id mNomKeys mConsts
      let (frz, ru, ruu) := stubMarkersForKey cur1 stubNk
      let inh := stubInhabForKey cur1 stubNk stubInhab
      let mut stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
      let mut effStubTy := stubTy
      let mut effRU := ru
      let mut effRUU := ruu
      if let some prog := prog? then
        if aAdt.kind matches .Struct _ | .Union _ | .Enum _ then
          let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
          let fieldIds : List PolyTyId := match aAdt.kind with
            | .Struct fs | .Union fs => fs
            | .Enum vs => vs.flatMap (·.2.2)
            | _ => []
          let mut fieldB := cur1
          for fid in fieldIds do
            fieldB ← seedStubArgForPoly? T fieldB fieldEnv fid true stubInhab fuel'
              (if progDepth > 1 && fuel' > 1 then some prog else none) (progDepth - 1)
          if let .ok rReal := resolveMissingAdt? T prog { entries := [] } aAdt rTys mConsts rTraits
              (fun e fid => resolvePoly? T fieldB e fid true) fieldB.cEnumMinBytes mTrKeys none
              (findEmbeddedAdtTyInBundle? T fieldB aAdt.id mNomKeys mConsts) then
            stubPi := rReal.pointee
            effStubTy := rReal.ty
            effRU := rReal.isRawUnpin
            effRUU := rReal.isRawUnsafeUnpin
      let stubEntry : OracleEntry := {
        declId := aAdt.id
        typeArgKeys := mNomKeys
        constArgs := mConsts
        traitArgKeys := mTrKeys
        name := aAdt.name
        traitRefs := []
        monoTy := effStubTy
        pointeeInfo := some stubPi
        rawUnpin? := some effRU
        rawUnsafeUnpin? := some effRUU
        markerTraitsExact := false
        pointeeOnly := anyPo
        isCycleStub := true
        isCycleScratch := true
      }
      return upsertOracleEntry cur1 stubEntry
    | _ => return cur
termination_by fuel

private def seedPtrAdtStubs? (T : Type) [Target T] (cur : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) (stubInhab : Bool) (fuel : Nat := 24) (behindPtr : Bool := false) :
    Except String PolyBundle := do
  match fuel with
  | 0 => return cur
  | fuel' + 1 =>
    let d ← getPolyTyDef? cur id
    if behindPtr then
      match d with
      | .Pattern inner _ | .Array inner _ | .Slice inner =>
        seedPtrAdtStubs? T cur env inner stubInhab fuel' true
      | .Ref _ pt | .RawPtr _ pt | .PtrMetadata pt | .DynMetadata pt =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt none =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt (some allocId) =>
        let cur1 ← seedPtrAdtStubs? T cur env allocId stubInhab fuel' false
        seedPtrAdtStubs? T cur1 env pt stubInhab fuel' true
      | .Adt pDeclId ptTArgs ptCArgs ptTrArgs =>
        let ptAdt ← findAdtDecl? cur pDeclId
        if ptAdt.isPhantomData || ptAdt.isPhantomPinned || ptAdt.isGlobalAlloc then
          return cur
        if ptAdt.isBox then
          let mut cur1 := cur
          if let some pt0 := ptTArgs[0]? then
            cur1 ← seedPtrAdtStubs? T cur1 env pt0 stubInhab fuel' true
          if let some alloc1 := ptTArgs[1]? then
            cur1 ← seedPtrAdtStubs? T cur1 env alloc1 stubInhab fuel' false
          return cur1
        if ptAdt.isUnsafeCell || ptAdt.isUnsafePinned || ptAdt.isTuple then
          let mut cur1 ← ptTArgs.foldlM (fun acc t => seedPtrAdtStubs? T acc env t stubInhab fuel' true) cur
          let mNomKeys := ptTArgs.map (evalPolyNomKey T cur1 env ·)
          let mConsts ← ptCArgs.mapM (resolveConstInt? T cur1 env)
          if ptTrArgs.length != ptAdt.numTraitClauses then
            return cur1
          let mTrKeys ← evalPolyTraitArgKeys? T cur1 env ptTrArgs
          let hasEntry := cur1.oracle.entries.any fun e =>
            e.matchesKey pDeclId mNomKeys mConsts mTrKeys
          if hasEntry then
            return cur1
          let mut rTys : List ResolvedTy := []
          let mut okArgs := true
          for t in ptTArgs do
            match resolvePoly? T cur1 env t true with
            | .ok r => rTys := rTys ++ [r]
            | .error _ => okArgs := false
          if !okArgs then
            return cur1
          let selfRes? : Option (ResolvedTy × Bool × Bool) :=
            if ptAdt.isTuple then
              (buildSequentialStruct? T rTys ptAdt.repr.alignModif false false).toOption.map fun r =>
                (r, rTys.all (·.isRawUnpin), rTys.all (·.isRawUnsafeUnpin))
            else
              match rTys[0]? with
              | some rIn =>
                let isPinned := ptAdt.isUnsafePinned
                (buildTransparentTuple? T [rIn] { transparent := true } true isPinned).toOption.map fun r =>
                  let (ru, ruu) := if isPinned then (false, false) else (rIn.isRawUnpin, rIn.isRawUnsafeUnpin)
                  ({ r with pointee := { r.pointee with unpin := ru && ruu } }, ru, ruu)
              | none => none
          let some (rSelf, ru, ruu) := selfRes?
            | return cur1
          let stubEntry : OracleEntry := {
            declId := ptAdt.id
            typeArgKeys := mNomKeys
            constArgs := mConsts
            traitArgKeys := mTrKeys
            name := ptAdt.name
            traitRefs := []
            monoTy := rSelf.ty
            pointeeInfo := some rSelf.pointee
            rawUnpin? := some ru
            rawUnsafeUnpin? := some ruu
            markerTraitsExact := false
            pointeeOnly := true
            isCycleStub := true
            isCycleScratch := true
          }
          return upsertOracleEntry cur1 stubEntry
        if let .Alias inner := ptAdt.kind then
          let mConsts ← ptCArgs.mapM (resolveConstInt? T cur env)
          if ptTrArgs.length != ptAdt.numTraitClauses then
            return cur
          let mut cur1 := cur
          for (st, stIdx) in ptTArgs.zipIdx do
            let stPo := !adtUsesTypeVarByValue cur1 ptAdt stIdx
            cur1 ← seedPtrAdtStubs? T cur1 env st stubInhab fuel' false
            if stPo then
              cur1 ← seedStubArgForPoly? T cur1 env st true stubInhab fuel'
          let mut rTys : List ResolvedTy := []
          let mut okAlias := true
          for (st, stIdx) in ptTArgs.zipIdx do
            let po := !adtUsesTypeVarByValue cur1 ptAdt stIdx
            match resolvePoly? T cur1 env st po with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              match resolvePoly? T cur1 env st true with
              | .ok r => rTys := rTys ++ [r]
              | .error _ => okAlias := false
          if !okAlias then
            return cur1
          let rTraits ← ptTrArgs.mapM (resolveTraitRef? T cur1 env)
          let aliasEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
          return ← seedPtrAdtStubs? T cur1 aliasEnv inner stubInhab fuel' true
        let mut cur1 ← ptTArgs.foldlM (fun acc t => seedPtrAdtStubs? T acc env t stubInhab fuel' false) cur
        for (t, tIdx) in ptTArgs.zipIdx do
          let po := !adtUsesTypeVarByValue cur1 ptAdt tIdx
          cur1 ← seedStubArgForPoly? T cur1 env t po stubInhab fuel'
        let mNomKeys := ptTArgs.map (evalPolyNomKey T cur1 env ·)
        let mConsts ← ptCArgs.mapM (resolveConstInt? T cur1 env)
        if ptTrArgs.length != ptAdt.numTraitClauses then
          return cur1
        let mTrKeys ← evalPolyTraitArgKeys? T cur1 env ptTrArgs
        let hasEntry := cur1.oracle.entries.any fun e =>
          e.matchesKey pDeclId mNomKeys mConsts mTrKeys
        if hasEntry then
          return cur1
        let mut rTys : List ResolvedTy := []
        let mut okArgs := true
        for (t, tIdx) in ptTArgs.zipIdx do
          let po := !adtUsesTypeVarByValue cur1 ptAdt tIdx
          match resolvePoly? T cur1 env t po with
          | .ok r => rTys := rTys ++ [r]
          | .error _ =>
            match resolvePoly? T cur1 env t true with
            | .ok r => rTys := rTys ++ [r]
            | .error _ => okArgs := false
        if !okArgs then
          return cur1
        let mk ← resolveMetaKind? T cur1 env id
        let (basePi, stubTy) := placeholderPointeeForMeta mk
        let stubNk : NominalTyKey := .adt ptAdt.id mNomKeys mConsts
        let (frz, ru, ruu) := stubMarkersForKey cur1 stubNk
        let inh := stubInhabForKey cur1 stubNk stubInhab
        let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
        let stubEntry : OracleEntry := {
          declId := ptAdt.id
          typeArgKeys := mNomKeys
          constArgs := mConsts
          traitArgKeys := mTrKeys
          name := ptAdt.name
          traitRefs := []
          monoTy := stubTy
          pointeeInfo := some stubPi
          rawUnpin? := some ru
          rawUnsafeUnpin? := some ruu
          markerTraitsExact := false
          pointeeOnly := true
          isCycleStub := true
          isCycleScratch := true
        }
        return upsertOracleEntry cur1 stubEntry
      | _ => return cur
    else
      match d with
      | .Array elem _ | .Slice elem | .Pattern elem _ =>
        seedPtrAdtStubs? T cur env elem stubInhab fuel' false
      | .Ref _ pt | .RawPtr _ pt | .PtrMetadata pt | .DynMetadata pt =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt none =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt (some allocId) =>
        let cur1 ← seedPtrAdtStubs? T cur env allocId stubInhab fuel' false
        seedPtrAdtStubs? T cur1 env pt stubInhab fuel' true
      | .Adt subId subTArgs subCArgs subTrArgs =>
        let subAdt ← findAdtDecl? cur subId
        match subAdt.kind with
        | .Alias inner =>
          let mConsts ← subCArgs.mapM (resolveConstInt? T cur env)
          if subTrArgs.length == subAdt.numTraitClauses then
            let mut cur1 := cur
            for (st, stIdx) in subTArgs.zipIdx do
              let stPo := !adtUsesTypeVarByValue cur1 subAdt stIdx
              cur1 ← seedPtrAdtStubs? T cur1 env st stubInhab fuel' false
              if stPo then
                cur1 ← seedStubArgForPoly? T cur1 env st true stubInhab fuel'
            let mut rTys : List ResolvedTy := []
            let mut okAlias := true
            for (st, stIdx) in subTArgs.zipIdx do
              let po := !adtUsesTypeVarByValue cur1 subAdt stIdx
              match resolvePoly? T cur1 env st po with
              | .ok r => rTys := rTys ++ [r]
              | .error _ =>
                match resolvePoly? T cur1 env st true with
                | .ok r => rTys := rTys ++ [r]
                | .error _ => okAlias := false
            if okAlias then
              let rTraits ← subTrArgs.mapM (resolveTraitRef? T cur1 env)
              let aliasEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
              return ← seedPtrAdtStubs? T cur1 aliasEnv inner stubInhab fuel' false
            return cur1
          else
            return cur
        | _ =>
          let mut cur1 := cur
          for (st, stIdx) in subTArgs.zipIdx do
            if !adtUsesTypeVarByValue cur1 subAdt stIdx then
              cur1 ← seedStubArgForPoly? T cur1 env st true stubInhab fuel'
            cur1 ← seedPtrAdtStubs? T cur1 env st stubInhab fuel' false
          return cur1
      | _ => return cur
termination_by fuel

private def coneTypeVarIsCycleStub (bundle : PolyBundle) (env : MonoEnv) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
  | _ => false

private def conePtrMetadataNominalKey (bundle : PolyBundle) (mk : PointerMetaKind)
    (pointeeKey : NominalTyKey) : NominalTyKey :=
  match mk with
  | .None =>
    match (bundle.adts.find? fun a =>
        a.isTuple && (match a.kind with | .Struct [] => true | _ => false)).map (·.id) with
    | some uid => .adt uid [] []
    | none => .ptrMetadata pointeeKey
  | .ElementCount => .int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } true
  | .VTablePointer tn => .dynMetadata (tailDynTraitKey bundle pointeeKey tn.1.raw.toNat)

private def scalarConeResolved? (T : Type) [Target T] (ty : Ty)
    (inhabited : Bool := true) (unpin : Bool := true) : Option ResolvedTy :=
  (ty.layout? T).map fun layout =>
    { ty
      pointee := {
        layout
        inhabited
        unsafe_cells := .Sized []
        freeze := true
        unpin
      } }

private def normConeBoxAllocKey? (bundle : PolyBundle) (allocKey : NominalTyKey) : Option NominalTyKey :=
  match allocKey with
  | .adt declId [] [] =>
    match bundle.adts.find? (·.id == declId) with
    | some adt => if adt.isGlobalAlloc then none else some allocKey
    | none => some allocKey
  | _ => some allocKey

private def resolveFromCommittedFieldCone? (T : Type) [Target T] (b : PolyBundle)
    (env : MonoEnv) (tid : PolyTyId) (fuel : Nat := 24) : Option ResolvedTy :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if let .ok r := resolvePoly? T b env tid true then
      some r
    else
      match b.polyTypes[tid]? with
      | some (.Ref mutbl pt) =>
        (resolveFromCommittedFieldCone? T b env pt fuel').bind fun rPt =>
          (scalarConeResolved? T (.Ptr (.Ref mutbl rPt.pointee)) (inhabited := rPt.pointee.inhabited)).map fun r =>
            { r with isCycleStub := rPt.isCycleStub, nominalKey := .ref mutbl rPt.nominalKey }
      | some (.Box pt alloc?) =>
        let allocRes? : Option (Bool × Bool × Option NominalTyKey) := match alloc? with
          | none => some (false, true, none)
          | some allocId =>
            (resolveFromCommittedFieldCone? T b env allocId fuel').bind fun rAlloc =>
              let isGlobal : Bool := match rAlloc.nominalKey with
                | .adt allocDeclId [] [] => (b.adts.find? (·.id == allocDeclId)).map (·.isGlobalAlloc) |>.getD false
                | _ => false
              if !isGlobal then none
              else if !rAlloc.isCycleStub &&
                  (rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE ||
                   !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
                   rAlloc.pointee.unsafe_cells != .Sized []) then none
              else some (rAlloc.isCycleStub, rAlloc.pointee.inhabited, normConeBoxAllocKey? b rAlloc.nominalKey)
        allocRes?.bind fun (allocCyc, allocInhab, allocKey?) =>
          (resolveFromCommittedFieldCone? T b env pt fuel').bind fun rPt =>
            (scalarConeResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited && allocInhab)).map fun r =>
              { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }
      | some (.RawPtr mutbl pt) =>
        let mk? := (resolveMetaKind? T b env pt).toOption <|>
          (resolveFromCommittedFieldCone? T b env pt fuel').map (·.pointee.layout.metaKind)
        mk?.bind fun mk =>
          (scalarConeResolved? T (.Ptr (.Raw mk))).map fun r =>
            { r with
              isCycleStub := coneTypeVarIsCycleStub b env pt
              nominalKey := .rawPtr mutbl (evalPolyNomKey T b env pt) }
      | some (.PtrMetadata pt) =>
        let mk? := (resolveMetaKind? T b env pt).toOption <|>
          (resolveFromCommittedFieldCone? T b env pt fuel').map (·.pointee.layout.metaKind)
        mk?.bind fun mk =>
          let ty := match mk with
            | .None => unitTy
            | .ElementCount => .Int (IntType.usizeTy T)
            | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
          (scalarConeResolved? T ty).map fun r =>
            { r with
              isCycleStub := coneTypeVarIsCycleStub b env pt
              nominalKey := conePtrMetadataNominalKey b mk (evalPolyNomKey T b env pt) }
      | some (.DynMetadata pt) =>
        (scalarConeResolved? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)).map fun r =>
          { r with
            isCycleStub := coneTypeVarIsCycleStub b env pt
            nominalKey := .dynMetadata (evalPolyNomKey T b env pt) }
      | some (.Pattern base patOpt) =>
        (resolveFromCommittedFieldCone? T b env base fuel').bind fun r =>
          let nomKey : NominalTyKey := match patOpt with
            | some .PatternedPtrNonNull =>
              match b.polyTypes[base]? with
              | some (.RawPtr _ pt) => .nonNull (evalPolyNomKey T b env pt)
              | _ => .pattern r.nominalKey (some .PatternedPtrNonNull)
            | _ => .pattern r.nominalKey patOpt
          match patOpt with
          | none => some { r with nominalKey := nomKey }
          | some pat =>
            if r.isPointeeOnly then none
            else
              let pty := applyPrimPattern r.ty pat
              if !isWellFormedPatternedPrim T pty then none
              else
                let inh := match pty with
                  | .PatternedPrim innerBase mergedPat =>
                    r.pointee.inhabited && patternedPrimStepInhabited innerBase mergedPat
                  | _ => r.pointee.inhabited
                some { r with
                  ty := pty
                  pointee := { r.pointee with inhabited := inh }
                  nominalKey := nomKey }
      | some (.Slice elem) =>
        (resolveFromCommittedFieldCone? T b env elem fuel').bind fun rE =>
          if rE.isPointeeOnly then none
          else
            let ty := Ty.Slice rE.ty
            match ty.layout? T, rE.pointee.unsafe_cells with
            | some layout, .Sized ecells =>
              some {
                ty
                pointee := {
                  layout
                  inhabited := true
                  unsafe_cells := .Slice ecells
                  freeze := rE.pointee.freeze
                  unpin := rE.pointee.unpin
                }
                isPointeeOnly := false
                isCycleStub := rE.isCycleStub
                nominalKey := .slice rE.nominalKey
                rawUnpin? := rE.rawUnpin?
                rawUnsafeUnpin? := rE.rawUnsafeUnpin?
              }
            | _, _ => none
      | some (.Array elem cnt) =>
        match (resolveConstInt? T b env cnt).toOption, resolveFromCommittedFieldCone? T b env elem fuel' with
        | some n, some rE =>
          if n >= 0 then
            match rE.pointee.layout, rE.pointee.unsafe_cells with
            | .Sized esz eal, .Sized ecells =>
              (Size.fromBytes (esz.bytes * n)).bind fun totalSz =>
                if !Target.validSize T totalSz then none
                else
                  let pi : PointeeInfo := {
                    layout := .Sized totalSz eal
                    inhabited := rE.pointee.inhabited || n == 0
                    unsafe_cells := .Sized (arrayUnsafeCells esz n.toNat ecells)
                    freeze := rE.pointee.freeze
                    unpin := rE.pointee.unpin
                  }
                  let poOut := rE.isPointeeOnly && n != 0
                  some {
                    ty := .Array rE.ty n
                    pointee := pi
                    isPointeeOnly := poOut
                    nominalKey := .array rE.nominalKey n
                    rawUnpin? := rE.rawUnpin?
                    rawUnsafeUnpin? := rE.rawUnsafeUnpin?
                  }
            | _, _ => none
          else none
        | _, _ => none
      | some (.Adt dId subTArgs subCArgs subTrArgs) =>
        match b.adts.find? (·.id == dId) with
        | none => none
        | some a =>
          match a.kind with
          | .Alias inner =>
            match subCArgs.mapM (fun c => (resolveConstInt? T b env c).toOption),
                  subTArgs.mapM (resolveFromCommittedFieldCone? T b env · fuel'),
                  (subTrArgs.mapM (resolveTraitRef? T b env)).toOption with
            | some mCs, some rSubTys, some rTrs =>
              let aliasEnv : MonoEnv := { tyArgs := rSubTys, constArgs := mCs, traitArgs := rTrs }
              resolveFromCommittedFieldCone? T b aliasEnv inner fuel'
            | _, _, _ => none
          | _ =>
            if a.isBox then
              match subTArgs[0]? with
              | none => none
              | some pt =>
                let allocRes? : Option (Bool × Bool × Option NominalTyKey) := match subTArgs[1]? with
                  | none => some (false, true, none)
                  | some allocId =>
                    (resolveFromCommittedFieldCone? T b env allocId fuel').bind fun rAlloc =>
                      let isGlobal : Bool := match rAlloc.nominalKey with
                        | .adt allocDeclId [] [] => (b.adts.find? (·.id == allocDeclId)).map (·.isGlobalAlloc) |>.getD false
                        | _ => false
                      if !isGlobal then none
                      else if !rAlloc.isCycleStub &&
                          (rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE ||
                           !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
                           rAlloc.pointee.unsafe_cells != .Sized []) then none
                      else some (rAlloc.isCycleStub, rAlloc.pointee.inhabited, normConeBoxAllocKey? b rAlloc.nominalKey)
                allocRes?.bind fun (allocCyc, allocInhab, allocKey?) =>
                  (resolveFromCommittedFieldCone? T b env pt fuel').bind fun rPt =>
                    (scalarConeResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited && allocInhab)).map fun r =>
                      { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }
            else if a.isPhantomData then
              let (aRU, cyc) := match subTArgs[0]? with
                | none => (true, false)
                | some s0 =>
                  match resolveFromCommittedFieldCone? T b env s0 fuel' with
                  | some r0 => (r0.isRawUnpin, r0.isCycleStub)
                  | none => ((stubMarkersForKey b (evalPolyNomKey T b env s0)).2.1, false)
              (scalarConeResolved? T unitTy (unpin := aRU)).map fun r =>
                { r with
                  isCycleStub := cyc
                  nominalKey := evalPolyNomKey T b env tid
                  rawUnpin? := some aRU
                  rawUnsafeUnpin? := some true }
            else if a.isPhantomPinned then
              (scalarConeResolved? T unitTy (unpin := false)).map fun r =>
                { r with
                  nominalKey := evalPolyNomKey T b env tid
                  rawUnpin? := some false
                  rawUnsafeUnpin? := some false }
            else if a.isGlobalAlloc then
              (scalarConeResolved? T unitTy).map fun r =>
                { r with
                  nominalKey := evalPolyNomKey T b env tid
                  rawUnpin? := some true
                  rawUnsafeUnpin? := some true }
            else if a.isTuple then
              match subTArgs.mapM (resolveFromCommittedFieldCone? T b env · fuel') with
              | none => none
              | some rSubTys =>
                match (buildSequentialStruct? T rSubTys a.repr.alignModif false false).toOption with
                | none => none
                | some rStruct =>
                  let poOut := rSubTys.any (·.isPointeeOnly)
                  some {
                    ty := rStruct.ty
                    pointee := rStruct.pointee
                    isPointeeOnly := poOut
                    nominalKey := evalPolyNomKey T b env tid
                    rawUnpin? := some (rSubTys.all (·.isRawUnpin))
                    rawUnsafeUnpin? := some (rSubTys.all (·.isRawUnsafeUnpin))
                  }
            else if a.isUnsafeCell || a.isUnsafePinned then
              match subTArgs[0]?.bind (resolveFromCommittedFieldCone? T b env · fuel') with
              | none => none
              | some rInner =>
                let isPinned := a.isUnsafePinned
                match (buildTransparentTuple? T [rInner] { transparent := true } true isPinned).toOption with
                | none => none
                | some rWrap =>
                  let (ru, ruu) := if isPinned then (false, false) else (rInner.isRawUnpin, rInner.isRawUnsafeUnpin)
                  let pi : PointeeInfo := { rWrap.pointee with unpin := ru && ruu }
                  some {
                    ty := rWrap.ty
                    pointee := pi
                    isPointeeOnly := rInner.isPointeeOnly
                    nominalKey := evalPolyNomKey T b env tid
                    rawUnpin? := some ru
                    rawUnsafeUnpin? := some ruu
                  }
            else
              match subCArgs.mapM (fun c => (resolveConstInt? T b env c).toOption),
                    (evalPolyTraitArgKeys? T b env subTrArgs).toOption with
              | some mCs, some trKeys =>
                if subTrArgs.length != a.numTraitClauses then none
                else
                  let argNoms := subTArgs.map (evalPolyNomKey T b env ·)
                  let chosen? := b.oracle.entries.find? fun e =>
                    !e.isCycleStub && !e.isCycleScratch &&
                    e.matchesKey dId argNoms mCs trKeys
                  match chosen? with
                  | some e =>
                    e.pointeeInfo.map fun epi => {
                      ty := e.monoTy
                      pointee := epi
                      isPointeeOnly := e.pointeeOnly
                      nominalKey := .adt dId argNoms mCs
                      rawUnpin? := e.rawUnpin?
                      rawUnsafeUnpin? := e.rawUnsafeUnpin?
                    }
                  | none => none
              | _, _ => none
      | _ => none
termination_by structural fuel

private def inferPointeeWitness? (T : Type) [Target T] (prog : Program)
    (b : PolyBundle) (adt : PolyAdtDecl) (fieldEnv : MonoEnv)
    (targetPi : PointeeInfo) (rawU rawUU : Bool) : Option ResolvedTy := do
  let resolveField (fid : PolyTyId) : Option ResolvedTy :=
    (resolvePoly? T b fieldEnv fid true).toOption <|>
    resolveFromCommittedFieldCone? T b fieldEnv fid 24
  let isUnsafeWrapper := adt.isUnsafeCell || adt.isUnsafePinned
  let isPhantomPinned := adt.isPhantomPinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  let spec : AdtReprSpec ← match adt.kind with
    | .Struct fs => do
      let rfs ← fs.mapM resolveField
      pure (.struct rfs adt.repr isUnsafeWrapper isPhantomPinned isUnit)
    | .Union fs => do
      let rfs ← fs.mapM resolveField
      pure (.union rfs adt.repr isPhantomPinned)
    | .Enum vs => do
      let rvs ← vs.mapM fun (_, disc, fs) => do
        let rfs ← fs.mapM resolveField
        pure (disc, rfs)
      pure (.enum rvs adt.repr isPhantomPinned adt.enumDiscrTy)
    | _ => none
  let dummyPoe : OracleEntry := {
    declId := adt.id, typeArgKeys := [], constArgs := [],
    name := adt.name,
    monoTy := opaqueWitnessTy targetPi, pointeeInfo := some targetPi,
    rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU,
    markerTraitsExact := false, pointeeOnly := true
  }
  reconstructFromPointeeEntry? T prog spec dummyPoe targetPi rawU rawUU adt.enumDiscrTy b.cEnumMinBytes

private def inferPointeeFieldOffsets? (T : Type) [Target T] (prog : Program)
    (b : PolyBundle) (adt : PolyAdtDecl) (fieldEnv : MonoEnv)
    (targetPi : PointeeInfo) (rawU rawUU : Bool) : Option (List Nat) :=
  (inferPointeeWitness? T prog b adt fieldEnv targetPi rawU rawUU).bind fun r =>
    poOffsetsFor adt r.ty

private def localScalarPointee? (T : Type) [Target T] (ty : Ty) (inhabited : Bool := true) :
    Option PointeeInfo :=
  (ty.layout? T).map fun layout =>
    { layout, inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true }

private def resolveNominalKeyConeTy? (T : Type) [Target T] (b : PolyBundle)
    (nk : NominalTyKey) (stubInhab : Bool) (fuel : Nat := 24)
    (allowAdtStub : Bool := false) (targetTy? : Option Ty := none) : PolyBundle × Option ResolvedTy :=
  match fuel with
  | 0 => (b, none)
  | fuel' + 1 =>
    match nk with
    | .int it _ =>
      (b, (localScalarPointee? T (.Int it)).map fun pi =>
        { ty := .Int it, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .bool =>
      (b, (localScalarPointee? T .Bool).map fun pi =>
        { ty := .Bool, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .char =>
      (b, (localScalarPointee? T IntType.charType).map fun pi =>
        { ty := IntType.charType, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .rawByte =>
      (b, (localScalarPointee? T rawByteTy).map fun pi =>
        { ty := rawByteTy, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .never =>
      (b, (localScalarPointee? T neverTy false).map fun pi =>
        { ty := neverTy, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .str =>
      let ty := Ty.Slice (.Int u8IntTy)
      (b, (ty.layout? T).map fun layout =>
        { ty, pointee := { layout, inhabited := true, unsafe_cells := .Slice [], freeze := true, unpin := true },
          isPointeeOnly := false, nominalKey := .str, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .fnDef _ =>
      (b, (localScalarPointee? T unitTy).map fun pi =>
        { ty := unitTy, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .fnPtr .. =>
      (b, (localScalarPointee? T (.Ptr .FnPtr)).map fun pi =>
        { ty := .Ptr .FnPtr, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .vtablePtr tid =>
      let ty := Ty.Ptr (.VTablePtr ⟨mkName tid⟩)
      (b, (localScalarPointee? T ty).map fun pi =>
        { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .rawPtr _ ptNk =>
      match metaKindOfNominalKey? T b ptNk 40 with
      | some mk =>
        let ty := Ty.Ptr (.Raw mk)
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | none => (b, none)
    | .nonNull ptNk =>
      match metaKindOfNominalKey? T b ptNk 40 with
      | some mk =>
        let ty := Ty.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | none => (b, none)
    | .dynMetadata _ =>
      let ty := Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
      (b, (localScalarPointee? T ty).map fun pi =>
        { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .ptrMetadata ptNk =>
      match metaKindOfNominalKey? T b ptNk 40 with
      | some .None =>
        let ty := unitTy
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | some .ElementCount =>
        let ty := Ty.Int ⟨.Unsigned, Target.ptrSize T⟩
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | some (.VTablePointer _) =>
        let ty := Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | none => (b, none)
    | .dynTrait .. =>
      (b, resolveNominalTyKey? T b nk 40 true)
    | .pattern baseNk none =>
      resolveNominalKeyConeTy? T b baseNk stubInhab fuel' allowAdtStub targetTy?
    | .pattern baseNk (some pat) =>
      let baseTy? := targetTy?.bind fun | .PatternedPrim bt _ => some bt | _ => none
      let (b1, rBase?) := resolveNominalKeyConeTy? T b baseNk stubInhab fuel' allowAdtStub baseTy?
      match rBase? with
      | none => (b1, none)
      | some rBase =>
        let ty := applyPrimPattern rBase.ty pat
        if !isWellFormedPatternedPrim T ty then (b1, none)
        else
          let inh := match ty with
            | .PatternedPrim innerBase mergedPat =>
              rBase.pointee.inhabited && patternedPrimStepInhabited innerBase mergedPat
            | _ => rBase.pointee.inhabited
          let pi : PointeeInfo := { rBase.pointee with inhabited := inh }
          (b1, some { rBase with ty, pointee := pi, nominalKey := nk })
    | .slice elemNk =>
      let elemTy? := targetTy?.bind fun | .Slice et => some et | _ => none
      let (b1, rE?) := resolveNominalKeyConeTy? T b elemNk stubInhab fuel' false elemTy?
      match rE? with
      | none => (b1, none)
      | some rE =>
        match rE.pointee.layout, rE.pointee.unsafe_cells with
        | .Sized esz eal, .Sized ecells =>
          let pi : PointeeInfo := {
            layout := .Slice esz eal
            inhabited := true
            unsafe_cells := .Slice ecells
            freeze := rE.pointee.freeze
            unpin := rE.pointee.unpin
          }
          (b1, some {
            ty := .Slice rE.ty
            pointee := pi
            isPointeeOnly := rE.isPointeeOnly
            nominalKey := nk
            rawUnpin? := rE.rawUnpin?
            rawUnsafeUnpin? := rE.rawUnsafeUnpin?
          })
        | _, _ => (b1, none)
    | .array elemNk len =>
      if len < 0 then (b, none)
      else
        let elemTy? := targetTy?.bind fun | .Array et _ => some et | _ => none
        let (b1, rE?) := resolveNominalKeyConeTy? T b elemNk stubInhab fuel' false elemTy?
        match rE? with
        | none => (b1, none)
        | some rE =>
          match rE.pointee.layout, rE.pointee.unsafe_cells with
          | .Sized esz eal, .Sized ecells =>
            match Size.fromBytes (esz.bytes * len) with
            | none => (b1, none)
            | some totalSz =>
              if !Target.validSize T totalSz then (b1, none)
              else
                let pi : PointeeInfo := {
                  layout := .Sized totalSz eal
                  inhabited := rE.pointee.inhabited || len == 0
                  unsafe_cells := .Sized (arrayUnsafeCells esz len.toNat ecells)
                  freeze := rE.pointee.freeze
                  unpin := rE.pointee.unpin
                }
                let poOut := rE.isPointeeOnly && len != 0
                let arrTy := Ty.Array rE.ty len
                (b1, some {
                  ty := arrTy
                  pointee := pi
                  isPointeeOnly := poOut
                  nominalKey := nk
                  rawUnpin? := rE.rawUnpin?
                  rawUnsafeUnpin? := rE.rawUnsafeUnpin?
                })
          | _, _ => (b1, none)
    | .ref mutbl ptNk =>
      let vtName? : Option TraitName :=
        if mutbl == .Immutable then
          match ptNk with
          | .adt dId [] [] => ((b.adts.find? (fun (a : PolyAdtDecl) => a.id == dId)).bind (·.vtableTraitId?)).map (⟨mkName ·⟩)
          | _ => none
        else none
      match vtName? with
      | some vtName =>
        let ty := Ty.Ptr (.VTablePtr vtName)
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | none =>
        let (b1, rPt?) := resolveNominalKeyConeTy? T b ptNk stubInhab fuel'
        match rPt? with
        | some rPt =>
          let ty := Ty.Ptr (.Ref mutbl rPt.pointee)
          (b1, (localScalarPointee? T ty).map fun pi =>
            { ty, pointee := pi, isPointeeOnly := rPt.isPointeeOnly, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
        | none =>
          match ptNk with
          | .adt ptDecl ptNoms ptConsts =>
            match b1.adts.find? (fun (a : PolyAdtDecl) => a.id == ptDecl) with
            | none => (b1, none)
            | some ptAdt =>
              let mk := (metaKindOfNominalKey? T b1 ptNk 40).getD .None
              let (basePi, _) := placeholderPointeeForMeta mk
              let (frz, ru, ruu) := stubMarkersForKey b1 ptNk
              let inh := stubInhabForKey b1 ptNk stubInhab
              let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
              let stubTy := opaqueWitnessTy stubPi
              let stubEntry : OracleEntry := {
                declId := ptAdt.id
                typeArgKeys := ptNoms
                constArgs := ptConsts
                name := ptAdt.name
                monoTy := stubTy
                pointeeInfo := some stubPi
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              let b2 := upsertOracleEntry b1 stubEntry
              let ty := Ty.Ptr (.Ref mutbl stubPi)
              (b2, (localScalarPointee? T ty).map fun pi =>
                { ty, pointee := pi, isPointeeOnly := true, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
          | _ => (b1, none)
    | .box ptNk allocNk? =>
      let (b1, allocInh?) := match allocNk? with
        | none => (b, some true)
        | some aNk =>
          match aNk with
          | .adt aid [] [] =>
            if (b.adts.find? (fun (a : PolyAdtDecl) => a.id == aid)).map (fun (a : PolyAdtDecl) => a.isGlobalAlloc) |>.getD false then (b, some true) else (b, none)
          | _ => (b, none)
      match allocInh? with
      | none => (b1, none)
      | some _ =>
        let (b2, rPt?) := resolveNominalKeyConeTy? T b1 ptNk stubInhab fuel'
        match rPt? with
        | some rPt =>
          let ty := Ty.Ptr (.Box rPt.pointee)
          (b2, (localScalarPointee? T ty).map fun pi =>
            { ty, pointee := pi, isPointeeOnly := rPt.isPointeeOnly, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
        | none =>
          match ptNk with
          | .adt ptDecl ptNoms ptConsts =>
            match b2.adts.find? (fun (a : PolyAdtDecl) => a.id == ptDecl) with
            | none => (b2, none)
            | some ptAdt =>
              let mk := (metaKindOfNominalKey? T b2 ptNk 40).getD .None
              let (basePi, _) := placeholderPointeeForMeta mk
              let (frz, ru, ruu) := stubMarkersForKey b2 ptNk
              let inh := stubInhabForKey b2 ptNk stubInhab
              let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
              let stubTy := opaqueWitnessTy stubPi
              let stubEntry : OracleEntry := {
                declId := ptAdt.id
                typeArgKeys := ptNoms
                constArgs := ptConsts
                name := ptAdt.name
                monoTy := stubTy
                pointeeInfo := some stubPi
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              let b3 := upsertOracleEntry b2 stubEntry
              let ty := Ty.Ptr (.Box stubPi)
              (b3, (localScalarPointee? T ty).map fun pi =>
                { ty, pointee := pi, isPointeeOnly := true, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
          | _ => (b2, none)
    | .adt dId subNoms subConsts =>
      match b.adts.find? (·.id == dId) with
      | none => (b, none)
      | some a =>
        if a.isBox then
          match subNoms[0]? with
          | none => (b, none)
          | some ptNk =>
            let (b1, rBox?) := resolveNominalKeyConeTy? T b (.box ptNk subNoms[1]?) stubInhab fuel'
            (b1, rBox?.map fun rb => { rb with nominalKey := nk })
        else if a.isPhantomData then
          let (b1, aRU?) := match subNoms[0]? with
            | none => (b, some true)
            | some s0 =>
              let (b', r0?) := resolveNominalKeyConeTy? T b s0 stubInhab fuel'
              (b', r0?.map (·.isRawUnpin) <|> some (stubMarkersForKey b' s0).2.1)
          match aRU? with
          | none => (b1, none)
          | some aRU =>
            let ty := placeholderTyForLayout (.Sized Size.ZERO Align.ONE)
            let pi : PointeeInfo := {
              layout := .Sized Size.ZERO Align.ONE, inhabited := true,
              unsafe_cells := .Sized [], freeze := true, unpin := aRU
            }
            (b1, some { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some aRU, rawUnsafeUnpin? := some true })
        else if a.isPhantomPinned then
          let ty := placeholderTyForLayout (.Sized Size.ZERO Align.ONE)
          let pi : PointeeInfo := {
            layout := .Sized Size.ZERO Align.ONE, inhabited := true,
            unsafe_cells := .Sized [], freeze := true, unpin := false
          }
          (b, some { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some false, rawUnsafeUnpin? := some false })
        else if a.isGlobalAlloc then
          let ty := placeholderTyForLayout (.Sized Size.ZERO Align.ONE)
          let pi : PointeeInfo := {
            layout := .Sized Size.ZERO Align.ONE, inhabited := true,
            unsafe_cells := .Sized [], freeze := true, unpin := true
          }
          (b, some { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
        else if a.isTuple then
          Id.run do
            let subTys : List Ty := match targetTy? with
              | some (.Tuple fs _ u) => fs.map Prod.snd ++ u.toList
              | _ => []
            let mut bAcc := b
            let mut rSubs : List ResolvedTy := []
            for (snk, sIdx) in subNoms.zipIdx do
              let (bNext, rSub?) := resolveNominalKeyConeTy? T bAcc snk stubInhab fuel' false subTys[sIdx]?
              bAcc := bNext
              match rSub? with
              | some rs => rSubs := rSubs ++ [rs]
              | none => return (bAcc, none)
            if let some t@(.Tuple fs _ none) := targetTy? then
              if fs.length == rSubs.length && !rSubs.any (·.isPointeeOnly) && (t.checkWf T (traitsStubProgram bAcc)).isOk then
                if let some (.Sized tSz tAl) := t.layout? T then
                  let mut rem := rSubs
                  let mut matched : List (Offset × ResolvedTy) := []
                  let mut allMatched := true
                  for (off, ft) in fs do
                    match rem.findIdx? (fun rs => rs.ty == ft) with
                    | some idx =>
                      if let some rs := rem[idx]? then
                        matched := matched ++ [(off, rs)]
                        rem := rem.eraseIdx idx
                      else allMatched := false
                    | none => allMatched := false
                  if allMatched && rem.isEmpty then
                    let rawCells : List (Offset × Size) := Id.run do
                      let mut acc : List (Offset × Size) := []
                      for (off, rs) in matched do
                        if let .Sized fc := rs.pointee.unsafe_cells then
                          acc := acc ++ shiftCells off fc
                      return acc
                    let cells := (normalizeCells rawCells).map fun (o, s) => (⟨o⟩, ⟨s⟩)
                    let ru := rSubs.all (·.isRawUnpin)
                    let ruu := rSubs.all (·.isRawUnsafeUnpin)
                    let pi : PointeeInfo := {
                      layout := .Sized tSz tAl
                      inhabited := rSubs.all (·.pointee.inhabited)
                      unsafe_cells := .Sized cells
                      freeze := rSubs.all (·.pointee.freeze)
                      unpin := ru && ruu
                    }
                    return (bAcc, some {
                      ty := t
                      pointee := pi
                      isPointeeOnly := false
                      nominalKey := nk
                      rawUnpin? := some ru
                      rawUnsafeUnpin? := some ruu
                    })
            match (buildSequentialStruct? T rSubs a.repr.alignModif false false).toOption with
            | none => return (bAcc, none)
            | some rStruct =>
              let poOut := rSubs.any (·.isPointeeOnly)
              return (bAcc, some {
                ty := rStruct.ty
                pointee := rStruct.pointee
                isPointeeOnly := poOut
                nominalKey := nk
                rawUnpin? := some (rSubs.all (·.isRawUnpin))
                rawUnsafeUnpin? := some (rSubs.all (·.isRawUnsafeUnpin))
              })
        else if a.isUnsafeCell || a.isUnsafePinned then
          match subNoms[0]? with
          | none => (b, none)
          | some innerNk =>
            let innerTy? := targetTy?.bind fun
              | .Tuple [(_, it)] _ none => some it
              | .Tuple [] _ (some it) => some it
              | _ => none
            let (b1, rInner?) := resolveNominalKeyConeTy? T b innerNk stubInhab fuel' false innerTy?
            match rInner? with
            | none => (b1, none)
            | some rInner =>
              let isPinned := a.isUnsafePinned
              match (buildTransparentTuple? T [rInner] { transparent := true } true isPinned).toOption with
              | none => (b1, none)
              | some rWrap =>
                let (ru, ruu) := if isPinned then (false, false) else (rInner.isRawUnpin, rInner.isRawUnsafeUnpin)
                let pi : PointeeInfo := { rWrap.pointee with unpin := ru && ruu }
                (b1, some {
                  ty := rWrap.ty
                  pointee := pi
                  isPointeeOnly := rInner.isPointeeOnly
                  nominalKey := nk
                  rawUnpin? := some ru
                  rawUnsafeUnpin? := some ruu
                })
        else
          let matches_ := b.oracle.entries.filter fun e =>
            !e.isCycleStub && !e.isCycleScratch &&
            e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts
          let chosen? := matches_.find? (fun e => !e.pointeeOnly) <|> matches_.head?
          match chosen? with
          | some e =>
            (b, e.pointeeInfo.map fun epi => {
              ty := e.monoTy
              pointee := epi
              isPointeeOnly := e.pointeeOnly
              nominalKey := nk
              rawUnpin? := e.rawUnpin?
              rawUnsafeUnpin? := e.rawUnsafeUnpin?
            })
          | none =>
            if !allowAdtStub then (b, none)
            else
              let mk := (metaKindOfNominalKey? T b nk 40).getD .None
              let (basePi, stubTy) := placeholderPointeeForMeta mk
              let (frz, ru, ruu) := stubMarkersForKey b nk
              let inh := stubInhabForKey b nk stubInhab
              let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
              let stubEntry : OracleEntry := {
                declId := a.id
                typeArgKeys := subNoms
                constArgs := subConsts
                name := a.name
                monoTy := stubTy
                pointeeInfo := some stubPi
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              let b1 := upsertOracleEntry b stubEntry
              (b1, some {
                ty := stubTy
                pointee := stubPi
                isPointeeOnly := true
                nominalKey := nk
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
              })
    | .float _ | .unsupported _ => (b, none)
    | .unknown =>
      match targetTy? with
      | some ty@(.Ptr (.Raw _)) | some ty@(.Ptr .FnPtr) | some ty@(.Ptr (.VTablePtr _)) =>
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := .unknown,
            rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | some ty@(.Tuple [] head none) =>
        if head.«end» == Size.ZERO && head.align == Align.ONE && head.packed_align.isNone then
          (b, (localScalarPointee? T ty).map fun pi =>
            { ty, pointee := pi, isPointeeOnly := false, nominalKey := .unknown,
              rawUnpin? := some true, rawUnsafeUnpin? := some true })
        else (b, none)
      | _ => (b, none)
termination_by structural fuel

private inductive ClauseMatchRes where
  | matched (tMap : List (Nat × NominalTyKey)) (cMap : List (Nat × Int))
  | mismatch
  | unknown

private def matchPolyConstPatLC (pc : PolyConst) (cv : Int)
    (tMap : List (Nat × NominalTyKey)) (cMap : List (Nat × Int)) : ClauseMatchRes :=
  match pc with
  | .Int v _ => if v == cv then .matched tMap cMap else .mismatch
  | .Bool b => if (if b then 1 else 0) == cv then .matched tMap cMap else .mismatch
  | .Var 0 vi =>
    match cMap.find? (·.1 == vi) with
    | some (_, prev) => if prev == cv then .matched tMap cMap else .mismatch
    | none => .matched tMap ((vi, cv) :: cMap)
  | _ => .unknown

private def evalPolyConstIntLC? (envConsts : List Int) : PolyConst → Option Int
  | .Int v _ => some v
  | .Bool b => some (if b then 1 else 0)
  | .Var 0 vi => envConsts[vi]?
  | _ => none

private def normBoxAllocNkLC? (bundle : PolyBundle) (allocKey : NominalTyKey) : Option NominalTyKey :=
  match allocKey with
  | .adt declId [] [] =>
    match bundle.adts.find? (·.id == declId) with
    | some adt => if adt.isGlobalAlloc then none else some allocKey
    | none => some allocKey
  | _ => some allocKey

private def matchPolyImplPatLC (bundle : PolyBundle) (patId : PolyTyId) (nk : NominalTyKey)
    (tMap : List (Nat × NominalTyKey)) (cMap : List (Nat × Int))
    (fuel : Nat := 16) : ClauseMatchRes :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    if nk == .unknown then .unknown
    else match bundle.polyTypes[patId]? with
      | some (.TypeVar 0 vi) =>
        match tMap.find? (·.1 == vi) with
        | some (_, prev) => if prev == nk then .matched tMap cMap else .mismatch
        | none => .matched ((vi, nk) :: tMap) cMap
      | some (.Int it ps) => match nk with | .int it2 ps2 => if it == it2 && ps == ps2 then .matched tMap cMap else .mismatch | _ => .mismatch
      | some .Bool => match nk with | .bool => .matched tMap cMap | _ => .mismatch
      | some .Char => match nk with | .char => .matched tMap cMap | _ => .mismatch
      | some .RawByte => match nk with | .rawByte => .matched tMap cMap | _ => .mismatch
      | some .Never => match nk with | .never => .matched tMap cMap | _ => .mismatch
      | some .Str => match nk with | .str => .matched tMap cMap | _ => .mismatch
      | some (.Ref m inner) =>
        match nk with
        | .ref m2 innerNk => if m == m2 then matchPolyImplPatLC bundle inner innerNk tMap cMap fuel' else .mismatch
        | _ => .mismatch
      | some (.RawPtr m inner) =>
        match nk with
        | .rawPtr m2 innerNk => if m == m2 then matchPolyImplPatLC bundle inner innerNk tMap cMap fuel' else .mismatch
        | _ => .mismatch
      | some (.Slice inner) =>
        match nk with
        | .slice innerNk => matchPolyImplPatLC bundle inner innerNk tMap cMap fuel'
        | _ => .mismatch
      | some (.Array inner cnt) =>
        match nk with
        | .array innerNk nkCnt =>
          match matchPolyConstPatLC cnt nkCnt tMap cMap with
          | .matched tm cm => matchPolyImplPatLC bundle inner innerNk tm cm fuel'
          | other => other
        | _ => .mismatch
      | some (.Box inner alloc?) =>
        match nk with
        | .box innerNk allocNk? =>
          match matchPolyImplPatLC bundle inner innerNk tMap cMap fuel' with
          | .matched tm cm =>
            match alloc?, allocNk? with
            | none, none => .matched tm cm
            | some aId, some aNk => matchPolyImplPatLC bundle aId aNk tm cm fuel'
            | _, _ => .mismatch
          | other => other
        | _ => .mismatch
      | some (.Pattern inner patOpt) =>
        match patOpt, nk with
        | some .PatternedPtrNonNull, .nonNull innerNk =>
          match bundle.polyTypes[inner]? with
          | some (.RawPtr _ pt) => matchPolyImplPatLC bundle pt innerNk tMap cMap fuel'
          | _ => .mismatch
        | _, .pattern innerNk patOpt2 =>
          if patOpt == patOpt2 then matchPolyImplPatLC bundle inner innerNk tMap cMap fuel' else .mismatch
        | _, _ => .mismatch
      | some (.PtrMetadata inner) =>
        match nk with
        | .ptrMetadata innerNk => matchPolyImplPatLC bundle inner innerNk tMap cMap fuel'
        | _ => .mismatch
      | some (.DynMetadata inner) =>
        match nk with
        | .dynMetadata innerNk => matchPolyImplPatLC bundle inner innerNk tMap cMap fuel'
        | _ => .mismatch
      | some (.VTablePtr tid) =>
        match nk with
        | .vtablePtr tid2 => if tid == tid2 then .matched tMap cMap else .mismatch
        | _ => .mismatch
      | some (.Adt pd subTs subCs _) =>
        match nk with
        | .adt nd subNs subCs2 =>
          if pd != nd || subTs.length != subNs.length || subCs.length != subCs2.length then .mismatch
          else
            let resT : ClauseMatchRes := (subTs.zip subNs).foldl (fun acc (pt, sn) =>
              match acc with
              | .matched tm cm => matchPolyImplPatLC bundle pt sn tm cm fuel'
              | other => other) (.matched tMap cMap)
            match resT with
            | .matched tm cm =>
              (subCs.zip subCs2).foldl (fun acc (pc, cv) =>
                match acc with
                | .matched tm2 cm2 => matchPolyConstPatLC pc cv tm2 cm2
                | other => other) (.matched tm cm)
            | other => other
        | _ => .mismatch
      | some (.FnDef _) => match nk with | .fnDef _ => .unknown | _ => .mismatch
      | some (.FnPtr ..) => match nk with | .fnPtr .. => .unknown | _ => .mismatch
      | some (.DynTrait ..) => match nk with | .dynTrait .. => .unknown | _ => .mismatch
      | _ => .unknown
termination_by structural fuel

mutual
  private def evalClauseNomKeyLC? (bundle : PolyBundle) (envNoms : List NominalTyKey)
      (envConsts : List Int) (clauseSpecs : List (Nat × List PolyTyId × List PolyConst))
      (pid : PolyTyId) (fuel : Nat := 32) : Option NominalTyKey :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match bundle.polyTypes[pid]? with
      | some (.TypeVar 0 vi) => envNoms[vi]?
      | some (.Int it ps) => some (.int it ps)
      | some .Bool => some .bool
      | some .Char => some .char
      | some .RawByte => some .rawByte
      | some .Never => some .never
      | some .Str => some .str
      | some (.VTablePtr tid) => some (.vtablePtr tid)
      | some (.Ref m inner) => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel').map (.ref m)
      | some (.RawPtr m inner) => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel').map (.rawPtr m)
      | some (.Box inner alloc?) => do
        let iNk ← evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel'
        let aNk? ← match alloc? with
          | none => pure none
          | some aId =>
            let aNk ← evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs aId fuel'
            pure (normBoxAllocNkLC? bundle aNk)
        return .box iNk aNk?
      | some (.Slice inner) => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel').map .slice
      | some (.Array inner cnt) => do
        let iNk ← evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel'
        let v ← evalPolyConstIntLC? envConsts cnt
        if v < 0 then none else some (.array iNk v)
      | some (.Pattern inner patOpt) =>
        match patOpt with
        | some .PatternedPtrNonNull =>
          match bundle.polyTypes[inner]? with
          | some (.RawPtr _ pt) => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs pt fuel').map .nonNull
          | _ => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel').map (fun k => .pattern k patOpt)
        | _ => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel').map (fun k => .pattern k patOpt)
      | some (.PtrMetadata inner) => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel').map .ptrMetadata
      | some (.DynMetadata inner) => (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs inner fuel').map .dynMetadata
      | some (.Adt aid subTs subCs _) => do
        let sns ← subTs.mapM (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs · fuel')
        let scs ← subCs.mapM (evalPolyConstIntLC? envConsts)
        match bundle.adts.find? (·.id == aid) with
        | some subAdt =>
          if subAdt.isBox then
            match sns[0]? with
            | some ptNk => return .box ptNk (sns[1]?.bind (normBoxAllocNkLC? bundle))
            | none => none
          else
            match subAdt.kind with
            | .Alias inner => evalClauseNomKeyLC? bundle sns scs subAdt.traitClauseSpecs inner fuel'
            | _ => return .adt aid sns scs
        | none => return .adt aid sns scs
      | some (.TraitType trId assocId gatTys gatCs gatTrs) => do
        if !gatTrs.isEmpty then none
        else
          let (timpl, boundNks, boundCs) ← resolveTrRefToImplLC? bundle envNoms envConsts clauseSpecs trId fuel'
          let gatNks ← gatTys.mapM (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs · fuel')
          let gatConstVals ← gatCs.mapM (evalPolyConstIntLC? envConsts)
          let (_, assocPid) ← timpl.types.find? (·.1 == assocId)
          evalClauseNomKeyLC? bundle (boundNks ++ gatNks) (boundCs ++ gatConstVals) timpl.clauseSpecs assocPid fuel'
      | _ => none
  termination_by structural fuel

  private def resolveTrRefToImplLC? (bundle : PolyBundle) (envNoms : List NominalTyKey)
      (envConsts : List Int) (clauseSpecs : List (Nat × List PolyTyId × List PolyConst))
      (trId : TraitRefId) (fuel : Nat := 16) :
      Option (PolyTraitImpl × List NominalTyKey × List Int) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match bundle.traitRefs[trId]? with
      | some (.Clause 0 ci cTid) => do
        let (sTid, sTys, sCs) ← clauseSpecs[ci]?
        if sTid != cTid then none
        else matchClauseToImplByNomKeyLC? bundle sTid sTys sCs envNoms envConsts clauseSpecs fuel'
      | some (.TraitImpl implId _ iTys iCs _) => do
        let timpl ← bundle.traitImpls.find? (·.id == implId)
        if timpl.isNegative then none
        else
          let boundNks ← iTys.mapM (evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs · fuel')
          let boundCs ← iCs.mapM (evalPolyConstIntLC? envConsts)
          return (timpl, boundNks, boundCs)
      | some (.ParentClause base parentClauseIdx pTid pTys pCs) =>
        let direct? :=
          if !pTys.isEmpty then matchClauseToImplByNomKeyLC? bundle pTid pTys pCs envNoms envConsts clauseSpecs fuel'
          else none
        direct? <|> do
          let (subImpl, subBoundNks, subBoundCs) ← resolveTrRefToImplLC? bundle envNoms envConsts clauseSpecs base fuel'
          let viaImplied? := match subImpl.impliedTraitRefs[parentClauseIdx]? with
            | some parTrId => resolveTrRefToImplLC? bundle subBoundNks subBoundCs subImpl.clauseSpecs parTrId fuel'
            | none => none
          viaImplied? <|> do
            let subTr ← bundle.traits.find? (·.id == subImpl.traitId)
            let (parTid, parTys, parCs) ← subTr.parentClauseSpecs[parentClauseIdx]?
            let subTrNks ← subImpl.implTypeArgs.mapM (evalClauseNomKeyLC? bundle subBoundNks subBoundCs subImpl.clauseSpecs · fuel')
            let subTrCs ← subImpl.implConstArgs.mapM (evalPolyConstIntLC? subBoundCs)
            matchClauseToImplByNomKeyLC? bundle parTid parTys parCs subTrNks subTrCs [] fuel'
      | some (.ItemClause base itemAssocId itemClauseIdx iTid _ _ _ traitTys traitCs) =>
        let direct? :=
          if !traitTys.isEmpty then matchClauseToImplByNomKeyLC? bundle iTid traitTys traitCs envNoms envConsts clauseSpecs fuel'
          else none
        direct? <|> do
          let (subImpl, subBoundNks, subBoundCs) ← resolveTrRefToImplLC? bundle envNoms envConsts clauseSpecs base fuel'
          let (_, icTrs) ← subImpl.typeClauses.find? (·.1 == itemAssocId)
          let icTrId ← icTrs[itemClauseIdx]?
          resolveTrRefToImplLC? bundle subBoundNks subBoundCs subImpl.clauseSpecs icTrId fuel'
      | _ => none
  termination_by structural fuel

  private def matchClauseToImplByNomKeyLC? (bundle : PolyBundle) (cTid : Nat) (cTys : List PolyTyId)
      (cConsts : List PolyConst) (envNoms : List NominalTyKey) (envConsts : List Int)
      (clauseSpecs : List (Nat × List PolyTyId × List PolyConst)) (fuel : Nat := 16) :
      Option (PolyTraitImpl × List NominalTyKey × List Int) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match cConsts.mapM (evalPolyConstIntLC? envConsts) with
      | none => none
      | some expCs => Id.run do
        let mut cands : List (PolyTraitImpl × List NominalTyKey × List Int) := []
        let mut ambiguous := false
        for timpl in bundle.traitImpls do
          if !timpl.isNegative && timpl.traitId == cTid &&
              timpl.implTypeArgs.length == cTys.length &&
              timpl.implConstArgs.length == expCs.length then
            let resT : ClauseMatchRes := (timpl.implTypeArgs.zip cTys).foldl (fun acc (pt, et) =>
              match acc with
              | .matched tm cm =>
                match evalClauseNomKeyLC? bundle envNoms envConsts clauseSpecs et fuel' with
                | some nk => matchPolyImplPatLC bundle pt nk tm cm fuel'
                | none => .unknown
              | other => other) (.matched [] [])
            let resC : ClauseMatchRes := match resT with
              | .matched tm cm =>
                (timpl.implConstArgs.zip expCs).foldl (fun acc (pc, cv) =>
                  match acc with
                  | .matched tm2 cm2 => matchPolyConstPatLC pc cv tm2 cm2
                  | other => other) (.matched tm cm)
              | other => other
            match resC with
            | .mismatch => pure ()
            | .unknown => ambiguous := true
            | .matched tm cm =>
              let boundNks? := (List.range timpl.numTypeVars).mapM fun vi => (tm.find? (·.1 == vi)).map Prod.snd
              let boundCs? := (List.range timpl.numConstVars).mapM fun vi => (cm.find? (·.1 == vi)).map Prod.snd
              match boundNks?, boundCs? with
              | some bnks, some bcs => cands := (timpl, bnks, bcs) :: cands
              | _, _ => ambiguous := true
        if ambiguous then return none
        match cands with
        | [only] => return some only
        | _ => return none
  termination_by structural fuel
end

private def resolveClauseByNomKey? (T : Type) [Target T] (b : PolyBundle)
    (cTid : Nat) (cTys : List PolyTyId) (cConsts : List PolyConst)
    (envNoms : List NominalTyKey) (envConsts : List Int)
    (clauseSpecs : List (Nat × List PolyTyId × List PolyConst))
    (isDestruct : Bool) (rfuel : Nat := 8) : Option ResolvedTraitRef :=
  let isDestructTrait : Bool := isDestruct ||
    match b.traits.find? (·.id == cTid) with
    | some tr => tr.langItem == some "Destruct" || tr.name == "core::marker::Destruct"
    | none => false
  if isDestructTrait then some .UnknownDestruct
  else if b.isIgnoredClauseTrait cTid then some (.Builtin cTid [] false)
  else
    match rfuel with
    | 0 => none
    | rfuel' + 1 => do
      let (timpl, boundNks, boundCs) ← matchClauseToImplByNomKeyLC? b cTid cTys cConsts envNoms envConsts clauseSpecs 16
      let subTrs ←
        if timpl.numTraitClauses == 0 then pure []
        else if timpl.clauseSpecs.length != timpl.numTraitClauses then none
        else timpl.clauseSpecs.mapM fun (sTid, sTys, sCs) =>
          resolveClauseByNomKey? T b sTid sTys sCs boundNks boundCs timpl.clauseSpecs false rfuel'
      let boundRts ← boundNks.mapM fun bnk =>
        (resolveNominalKeyConeTy? T b bnk true 24 false).2 <|>
        (resolveNominalKeyConeTy? T b bnk true 24 true).2
      return ResolvedTraitRef.Impl timpl.id boundRts boundCs subTrs
termination_by structural rfuel

private def collectClauseBoundNks (b : PolyBundle)
    (clauseSpecs : List (Nat × List PolyTyId × List PolyConst))
    (envNoms : List NominalTyKey) (envConsts : List Int) (cfuel : Nat := 8) :
    List NominalTyKey :=
  match cfuel with
  | 0 => []
  | cfuel' + 1 =>
    clauseSpecs.flatMap fun (cTid, cTys, cConsts) =>
      match matchClauseToImplByNomKeyLC? b cTid cTys cConsts envNoms envConsts clauseSpecs 16 with
      | some (timpl, boundNks, boundCs) =>
        boundNks ++ collectClauseBoundNks b timpl.clauseSpecs boundNks boundCs cfuel'
      | none => []

private def traitArgKeyOfResolved (b : PolyBundle) : ResolvedTraitRef → Option TraitArgKey
  | .Impl implId rTys cs rTrs =>
    let ignored := match b.traitImpls.find? (·.id == implId) with
      | some timpl => b.isIgnoredClauseTrait timpl.traitId
      | none => false
    if ignored then none
    else
      some (.impl implId (rTys.map (·.nominalKey)) cs (normTraitArgKeys (rTrs.map (traitArgKeyOfResolved b))))
  | .Builtin tid assocTypes _ =>
    if b.isIgnoredClauseTrait tid then none
    else some (.builtin tid (assocTypes.map fun (aid, r) => (aid, r.nominalKey)))
  | .Dyn tid _ _ _ _ superPath _ nonSelfArgKey? =>
    if b.isIgnoredClauseTrait tid then none
    else some (.dyn tid superPath nonSelfArgKey?)
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => none

private def traitArgKeysOfResolved (b : PolyBundle) (rTrs : List ResolvedTraitRef) :
    List (Option TraitArgKey) :=
  normTraitArgKeys (rTrs.map (traitArgKeyOfResolved b))

mutual
  private def ensurePointeeFieldConeDeps? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (cur : PolyBundle) (env : MonoEnv)
      (fid : PolyTyId) (fuel : Nat := 32) (seenAdts : List Nat := [])
      (behindPtr : Bool := false) : Except String PolyBundle := do
    match fuel with
    | 0 => return cur
    | fuel' + 1 =>
      let d ← getPolyTyDef? cur fid
      match d with
      | .Array elem _ | .Slice elem | .Pattern elem _ =>
        ensurePointeeFieldConeDeps? T prog clientOracle cur env elem fuel' seenAdts behindPtr
      | .Ref _ pt | .RawPtr _ pt | .PtrMetadata pt | .DynMetadata pt =>
        ensurePointeeFieldConeDeps? T prog clientOracle cur env pt fuel' seenAdts true
      | .Box pt alloc? =>
        let b1 ← match alloc? with
          | some aId => ensurePointeeFieldConeDeps? T prog clientOracle cur env aId fuel' seenAdts behindPtr
          | none => pure cur
        ensurePointeeFieldConeDeps? T prog clientOracle b1 env pt fuel' seenAdts true
      | .Adt subId tArgs cArgs trArgs =>
        let subAdt ← findAdtDecl? cur subId
        if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
          return cur
        if subAdt.isBox then
          let mut b := cur
          for (t, tIdx) in tArgs.zipIdx do
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts (tIdx == 0 || behindPtr)
          return b
        if subAdt.isUnsafeCell || subAdt.isUnsafePinned || subAdt.isTuple then
          let mut b := cur
          for t in tArgs do
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts behindPtr
          return b
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let subNomKeys := tArgs.map (evalPolyNomKey T cur env ·)
        let subTrKeys ← if trArgs.length == subAdt.numTraitClauses then
            evalPolyTraitArgKeys? T cur env trArgs
          else pure []
        let hasExisting := cur.oracle.entries.any fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.matchesKey subId subNomKeys mConsts subTrKeys
        if hasExisting then
          let mut b := cur
          for (t, tIdx) in tArgs.zipIdx do
            if adtUsesTypeVarByValue b subAdt tIdx then
              b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts behindPtr
          return b
        if !(subAdt.kind matches .Alias _) && behindPtr && seenAdts.contains subId then
          return cur
        let mut b := cur
        for (t, tIdx) in tArgs.zipIdx do
          if adtUsesTypeVarByValue b subAdt tIdx then
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts behindPtr
        match subAdt.kind with
        | .Alias inner =>
          if trArgs.length != subAdt.numTraitClauses then
            return b
          let mut rTys : List ResolvedTy := []
          for (t, tIdx) in tArgs.zipIdx do
            let po := !adtUsesTypeVarByValue b subAdt tIdx
            match resolvePoly? T b env t po with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              match resolveFromCommittedFieldCone? T b env t 24 with
              | some r => rTys := rTys ++ [r]
              | none => return b
          let rTraits ← trArgs.mapM (resolveTraitRef? T b env)
          let aliasEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
          return ← ensurePointeeFieldConeDeps? T prog clientOracle b aliasEnv inner fuel' seenAdts behindPtr
        | _ => pure ()
        let preResolved : List (Option ResolvedTy) :=
          tArgs.map (resolveFromCommittedFieldCone? T b env · 24)
        let mut synthSuccess? : Option PolyBundle := none
        for stubInhab in [true, false] do
          if synthSuccess?.isSome then break
          let mut seededB := b
          for (t, tIdx) in tArgs.zipIdx do
            if (preResolved.getD tIdx none).isNone then
              seededB ← seedPtrAdtStubs? T seededB env t stubInhab 24
              if !adtUsesTypeVarByValue seededB subAdt tIdx then
                seededB ← seedStubArgForPoly? T seededB env t true stubInhab 64 (some prog)
          let mut rTysForSynth : List ResolvedTy := []
          let mut rTysForEntry : List ResolvedTy := []
          let mut argsOk := true
          let mut allOkWithoutStub := true
          for (t, tIdx) in tArgs.zipIdx do
            if let some rPre := preResolved.getD tIdx none then
              rTysForSynth := rTysForSynth ++ [rPre]
              rTysForEntry := rTysForEntry ++ [rPre]
            else
              let po := !adtUsesTypeVarByValue seededB subAdt tIdx
              let okWithoutStub := (resolvePoly? T b env t po).isOk
              if !okWithoutStub then allOkWithoutStub := false
              match resolvePoly? T seededB env t po with
              | .ok r =>
                rTysForSynth := rTysForSynth ++ [r]
                let rEnt := if okWithoutStub then r else { r with isPointeeOnly := true }
                rTysForEntry := rTysForEntry ++ [rEnt]
              | .error _ =>
                match resolvePoly? T seededB env t true with
                | .ok r =>
                  rTysForSynth := rTysForSynth ++ [r]
                  let rEnt := if okWithoutStub then r else { r with isPointeeOnly := true }
                  rTysForEntry := rTysForEntry ++ [rEnt]
                | .error _ => argsOk := false
          if !argsOk then
            break
          if argsOk && trArgs.length == subAdt.numTraitClauses then
            let rTraits ← trArgs.mapM (resolveTraitRef? T seededB env)
            let fieldEnv : MonoEnv := { tyArgs := rTysForEntry, constArgs := mConsts, traitArgs := rTraits }
            let subFieldIds : List PolyTyId := match subAdt.kind with
              | .Struct fs | .Union fs => fs
              | .Enum vs => vs.flatMap (·.2.2)
              | _ => []
            for sfid in subFieldIds do
              seededB ← seedPtrAdtStubs? T seededB fieldEnv sfid stubInhab 24
            match resolveMissingAdt? T prog clientOracle subAdt rTysForSynth mConsts rTraits
                (fun e f =>
                  match resolvePoly? T seededB e f true with
                  | .ok r => .ok r
                  | .error err =>
                    match resolveFromCommittedFieldCone? T seededB e f 24 with
                    | some r => .ok r
                    | none => .error err)
                seededB.cEnumMinBytes subTrKeys none
                (findEmbeddedAdtTyInBundle? T seededB subAdt.id subNomKeys mConsts) with
            | .error _ => pure ()
            | .ok rPass1 =>
              let cleanB := stripNewStubs b seededB
              let (ptEx, fEx?, uEx?, uuEx?) :=
                computeSynthesizedEntryExactness T cleanB subAdt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
              let poOffsets? := poOffsetsFor subAdt rPass1.ty
              let hasByValPoArg : Bool := (rTysForEntry.zipIdx).any fun (r, idx) =>
                adtUsesTypeVarByValue cleanB subAdt idx && r.isPointeeOnly
              let canFull := allOkWithoutStub && !hasByValPoArg &&
                (match subAdt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)
              let candB ← ensureAdtFieldConeDeps? T prog clientOracle cleanB subAdt fieldEnv fuel' (subId :: seenAdts)
              let mut refreshedRTys : List ResolvedTy := []
              let mut refreshChanged := false
              for (t, rOld) in tArgs.zip rTysForEntry do
                let rNew := (resolveFromCommittedFieldCone? T candB env t 24).getD rOld
                if rNew != rOld then refreshChanged := true
                refreshedRTys := refreshedRTys ++ [rNew]
              let (candB, entryTrRefs) :=
                validEntryTraitRefs T candB refreshedRTys mConsts trArgs rTraits
              let effEntry : OracleEntry :=
                if !refreshChanged then
                  {
                    declId := subAdt.id
                    typeArgKeys := subNomKeys
                    constArgs := mConsts
                    traitArgKeys := subTrKeys
                    name := subAdt.name
                    traitRefs := entryTrRefs
                    monoTy := rPass1.ty
                    pointeeInfo := some rPass1.pointee
                    rawUnpin? := rPass1.rawUnpin?
                    rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
                    freezeExact? := fEx?
                    unpinExact? := uEx?
                    unsafeUnpinExact? := uuEx?
                    markerTraitsExact := ptEx
                    pointeeOnly := !canFull
                    pointeeFieldOffsets? := if canFull then none else poOffsets?
                    isCycleStub := false
                    isCycleScratch := false
                  }
                else
                  let effFieldEnv : MonoEnv := { tyArgs := refreshedRTys, constArgs := mConsts, traitArgs := rTraits }
                  let (rEff, offsEff?) :=
                    match resolveMissingAdt? T prog clientOracle subAdt refreshedRTys mConsts rTraits
                        (fun e f =>
                          match resolvePoly? T candB e f true with
                          | .ok r => .ok r
                          | .error err =>
                            match resolveFromCommittedFieldCone? T candB e f 24 with
                            | some r => .ok r
                            | none => .error err) candB.cEnumMinBytes subTrKeys none
                        (findEmbeddedAdtTyInBundle? T candB subAdt.id subNomKeys mConsts) with
                    | .ok rC => (rC, poOffsetsFor subAdt rC.ty)
                    | .error _ => (rPass1, poOffsets?)
                  let (ePtEx, eFEx?, eUEx?, eUuEx?) :=
                    computeSynthesizedEntryExactness T candB subAdt effFieldEnv rEff.isRawUnpin rEff.isRawUnsafeUnpin
                  let hasByValPoRef := (refreshedRTys.zipIdx).any fun (r, idx) =>
                    adtUsesTypeVarByValue candB subAdt idx && r.isPointeeOnly
                  let canFullRef := canFull && !hasByValPoRef && !refreshedRTys.any (·.isPointeeOnly)
                  {
                    declId := subAdt.id
                    typeArgKeys := subNomKeys
                    constArgs := mConsts
                    traitArgKeys := subTrKeys
                    name := subAdt.name
                    traitRefs := entryTrRefs
                    monoTy := rEff.ty
                    pointeeInfo := some rEff.pointee
                    rawUnpin? := rEff.rawUnpin?
                    rawUnsafeUnpin? := rEff.rawUnsafeUnpin?
                    freezeExact? := eFEx?
                    unpinExact? := eUEx?
                    unsafeUnpinExact? := eUuEx?
                    markerTraitsExact := ePtEx
                    pointeeOnly := !canFullRef
                    pointeeFieldOffsets? := if canFullRef then none else offsEff?
                    isCycleStub := false
                    isCycleScratch := false
                  }
              let committedB := upsertOracleEntry candB effEntry
              match checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB effEntry with
              | .ok () => synthSuccess? := some committedB
              | .error _ =>
                if !effEntry.pointeeOnly then
                  let fallbackPo := { effEntry with pointeeOnly := true, pointeeFieldOffsets? := poOffsets? }
                  let cbPo := upsertOracleEntry candB fallbackPo
                  match checkOracleEntryHasRepr T (traitsStubProgram cbPo) cbPo fallbackPo with
                  | .ok () => synthSuccess? := some cbPo
                  | .error _ => pure ()
                else pure ()
          if preResolved.all Option.isSome then break
        return synthSuccess?.getD b
      | .TypeVar d vid =>
        if d == 0 then
          if let some rArg := env.tyArgs[vid]? then
            if rArg.isPointeeOnly then
              return ← ensureNominalKeyConeDeps? T prog clientOracle cur rArg.nominalKey (some rArg.pointee) fuel' seenAdts behindPtr (some rArg.ty)
        return cur
      | _ => return cur
  termination_by structural fuel

  private def ensureAdtFieldConeDeps? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (cur : PolyBundle) (adt : PolyAdtDecl)
      (env : MonoEnv) (fuel : Nat := 32) (seenAdts : List Nat := []) : Except String PolyBundle := do
    match fuel with
    | 0 => return cur
    | fuel' + 1 =>
      let mut b := cur
      let seen' := if seenAdts.contains adt.id then seenAdts else adt.id :: seenAdts
      match adt.kind with
      | .Struct fs | .Union fs =>
        for fid in fs do
          b ← ensurePointeeFieldConeDeps? T prog clientOracle b env fid fuel' seen' false
      | .Enum vs =>
        for (_, _, fs) in vs do
          for fid in fs do
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env fid fuel' seen' false
      | .Opaque | .Alias _ => pure ()
      return b
  termination_by structural fuel

  private def ensureNominalKeyConeDeps? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (cur : PolyBundle) (nk : NominalTyKey)
      (targetPi? : Option PointeeInfo := none) (fuel : Nat := 32)
      (seenAdts : List Nat := []) (behindPtr : Bool := false)
      (targetTy? : Option Ty := none) : Except String PolyBundle := do
    match fuel with
    | 0 => return cur
    | fuel' + 1 =>
      match nk with
      | .pattern elemNk _ =>
        let elemTy? := targetTy?.bind fun | .PatternedPrim bt _ => some bt | _ => none
        ensureNominalKeyConeDeps? T prog clientOracle cur elemNk none fuel' seenAdts behindPtr elemTy?
      | .slice elemNk =>
        let elemTy? := targetTy?.bind fun | .Slice et => some et | _ => none
        let elemPi? := targetPi?.bind fun pi =>
          match pi.layout, pi.unsafe_cells with
          | .Slice eSz eAl, .Slice eCs =>
            some { layout := .Sized eSz eAl, inhabited := true, unsafe_cells := .Sized eCs,
                   freeze := pi.freeze, unpin := pi.unpin }
          | _, _ => none
        ensureNominalKeyConeDeps? T prog clientOracle cur elemNk elemPi? fuel' seenAdts behindPtr elemTy?
      | .array elemNk cnt =>
        let elemTy? := targetTy?.bind fun | .Array et _ => some et | _ => none
        let elemPi? := targetPi?.bind fun pi =>
          if cnt > 0 then
            match pi.layout with
            | .Sized totSz eAl =>
              if totSz.raw % cnt.toNat == 0 then
                let eSz : Size := ⟨totSz.raw / cnt.toNat⟩
                let eCs : UnsafeCellStrategy :=
                  if pi.freeze || eSz.raw == 0 then .Sized [] else .Sized [(Size.ZERO, eSz)]
                some { layout := .Sized eSz eAl, inhabited := pi.inhabited, unsafe_cells := eCs,
                       freeze := pi.freeze, unpin := pi.unpin }
              else none
            | _ => none
          else none
        ensureNominalKeyConeDeps? T prog clientOracle cur elemNk elemPi? fuel' seenAdts behindPtr elemTy?
      | .ref _ ptNk | .rawPtr _ ptNk | .nonNull ptNk | .dynMetadata ptNk | .ptrMetadata ptNk =>
        ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none fuel' seenAdts true none
      | .box ptNk allocNk? =>
        let cur1 ← ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none fuel' seenAdts true none
        match allocNk? with
        | some aNk => ensureNominalKeyConeDeps? T prog clientOracle cur1 aNk none fuel' seenAdts behindPtr none
        | none => return cur1
      | .adt dId subNoms subConsts =>
        let subAdt ← findAdtDecl? cur dId
        if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
          return cur
        let fieldTysOf (t? : Option Ty) : List Ty := match t? with
          | some (.Tuple tfs _ tu) => tfs.map Prod.snd ++ tu.toList
          | _ => []
        let subArgTyAt (sIdx : Nat) : Option Ty :=
          if subAdt.isTuple then (fieldTysOf targetTy?)[sIdx]?
          else if subAdt.isUnsafeCell || subAdt.isUnsafePinned then (fieldTysOf targetTy?)[0]?
          else match subAdt.kind with
          | .Struct fs =>
            let fTys := fieldTysOf targetTy?
            (fs.zip fTys).findSome? fun (fid, fty) =>
              match cur.polyTypes[fid]? with
              | some (.TypeVar 0 vid) => if vid == sIdx then some fty else none
              | _ => none
          | _ => none
        if subAdt.isBox then
          let mut b := cur
          for (snk, sIdx) in subNoms.zipIdx do
            b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none fuel' seenAdts (sIdx == 0 || behindPtr) none
          return b
        if subAdt.isUnsafeCell || subAdt.isUnsafePinned || subAdt.isTuple then
          let mut b := cur
          for (snk, sIdx) in subNoms.zipIdx do
            b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none fuel' seenAdts behindPtr (subArgTyAt sIdx)
          return b
        let mut b := cur
        for (snk, sIdx) in subNoms.zipIdx do
          let subByVal := adtUsesTypeVarByValue b subAdt sIdx (includeZeroArray := true)
          if subByVal || !behindPtr || !seenAdts.contains dId then
            b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none fuel' (dId :: seenAdts) (behindPtr && !subByVal) (subArgTyAt sIdx)
        let hasExisting := b.oracle.entries.any fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts
        if hasExisting || (behindPtr && seenAdts.contains dId) then
          return b
        let fromSample? : Option (List ResolvedTraitRef) :=
          if subAdt.numTraitClauses == 0 then some []
          else
            match subAdt.destructClauseMask with
            | some mask =>
              if mask.length == subAdt.numTraitClauses && mask.all id then
                some (List.replicate subAdt.numTraitClauses .UnknownDestruct)
              else none
            | none => none
        if fromSample?.isNone && subAdt.traitClauseSpecs.length == subAdt.numTraitClauses then
          for bnk in collectClauseBoundNks b subAdt.traitClauseSpecs subNoms subConsts 8 do
            b ← ensureNominalKeyConeDeps? T prog clientOracle b bnk none fuel' (dId :: seenAdts) true
        let rTraits? : Option (List ResolvedTraitRef) :=
          match fromSample? with
          | some rts => some rts
          | none =>
            if subAdt.traitClauseSpecs.length == subAdt.numTraitClauses then
              subAdt.traitClauseSpecs.zipIdx.mapM fun ((cTid, cTys, cConsts), ci) =>
                let isDestr := (subAdt.destructClauseMask.bind (·[ci]?)).getD false
                resolveClauseByNomKey? T b cTid cTys cConsts subNoms subConsts subAdt.traitClauseSpecs isDestr 8
            else none
        let some rTraits := rTraits?
          | return b
        let trKeys := traitArgKeysOfResolved b rTraits
        let mut synthSuccess? : Option PolyBundle := none
        for stubInhab in [true, false] do
          if synthSuccess?.isSome then break
          let mut seededB := b
          let mut rTysForSynth : List ResolvedTy := []
          let mut rTysForEntry : List ResolvedTy := []
          let mut argsOk := true
          for (snk, sIdx) in subNoms.zipIdx do
            let allowSubStub := !adtUsesTypeVarByValue b subAdt sIdx
            let argTy? := subArgTyAt sIdx
            let (_, rDirect?) := resolveNominalKeyConeTy? T b snk stubInhab 24 false argTy?
            let (nextB, rSub?) := resolveNominalKeyConeTy? T seededB snk stubInhab 24 allowSubStub argTy?
            seededB := nextB
            match rSub? with
            | none => argsOk := false
            | some r =>
              rTysForSynth := rTysForSynth ++ [r]
              let rEnt := if rDirect?.isSome then r else { r with isPointeeOnly := true }
              rTysForEntry := rTysForEntry ++ [rEnt]
          if argsOk then
            let fieldEnv : MonoEnv := { tyArgs := rTysForEntry, constArgs := subConsts, traitArgs := rTraits }
            let subFieldIds : List PolyTyId := match subAdt.kind with
              | .Struct fs | .Union fs => fs
              | .Enum vs => vs.flatMap (·.2.2)
              | _ => []
            for sfid in subFieldIds do
              seededB ← seedPtrAdtStubs? T seededB fieldEnv sfid stubInhab 24
            let rSynth? : Option (ResolvedTy × Option (List Nat)) :=
              match resolveMissingAdt? T prog clientOracle subAdt rTysForSynth subConsts rTraits
                  (fun e f =>
                    match resolvePoly? T seededB e f true with
                    | .ok r => .ok r
                    | .error err =>
                      match resolveFromCommittedFieldCone? T seededB e f 24 with
                      | some r => .ok r
                      | none => .error err)
                  seededB.cEnumMinBytes trKeys none
                  (findEmbeddedAdtTyInBundle? T seededB subAdt.id subNoms subConsts) with
              | .ok rPass1 => some (rPass1, poOffsetsFor subAdt rPass1.ty)
              | .error _ =>
                targetPi?.map fun tPi =>
                  let (ru?, ruu?) :=
                    (if tPi.unpin then (some true, some true) else (none, none))
                  ({ ty := placeholderTyForPointee tPi, pointee := tPi, rawUnpin? := ru?, rawUnsafeUnpin? := ruu? }, none)
            let cleanB := stripNewStubs b seededB
            let tryWithSeen (seenForCone : List Nat) : Except String (Option PolyBundle) := do
              let candB ← ensureAdtFieldConeDeps? T prog clientOracle cleanB subAdt fieldEnv fuel' seenForCone
              let mut refreshedRTys : List ResolvedTy := []
              for ((snk, rOld), sIdx) in (subNoms.zip rTysForEntry).zipIdx do
                let (_, rRef?) := resolveNominalKeyConeTy? T candB snk stubInhab 24 false (subArgTyAt sIdx)
                refreshedRTys := refreshedRTys ++ [rRef?.getD rOld]
              let refreshedFieldEnv : MonoEnv := { tyArgs := refreshedRTys, constArgs := subConsts, traitArgs := rTraits }
              let (candB, entryTrRefs) :=
                validEntryTraitRefs T candB refreshedRTys subConsts [] rTraits
              let mkEntry (r : ResolvedTy) (offs? : Option (List Nat)) : OracleEntry :=
                let (ptEx, fEx?, uEx?, uuEx?) :=
                  computeSynthesizedEntryExactness T candB subAdt refreshedFieldEnv r.isRawUnpin r.isRawUnsafeUnpin
                {
                  declId := subAdt.id
                  typeArgKeys := subNoms
                  constArgs := subConsts
                  traitArgKeys := trKeys
                  name := subAdt.name
                  traitRefs := entryTrRefs
                  monoTy := r.ty
                  pointeeInfo := some r.pointee
                  rawUnpin? := r.rawUnpin?
                  rawUnsafeUnpin? := r.rawUnsafeUnpin?
                  freezeExact? := fEx?
                  unpinExact? := uEx?
                  unsafeUnpinExact? := uuEx?
                  markerTraitsExact := ptEx
                  pointeeOnly := true
                  pointeeFieldOffsets? := offs?
                  isCycleStub := false
                  isCycleScratch := false
                }
              let tryTargetFirst? : Option PolyBundle := match targetPi?, rSynth? with
                | some tPi, some (rPass1, _) =>
                  if tPi != rPass1.pointee then
                    let cands : List (Bool × Bool) :=
                      if tPi.unpin then [(true, true)]
                      else [(rPass1.isRawUnpin, rPass1.isRawUnsafeUnpin), (false, true), (true, false), (false, false)]
                    cands.findSome? fun (ru, ruu) =>
                      let wit? := inferPointeeWitness? T prog candB subAdt refreshedFieldEnv tPi ru ruu
                      let rt : ResolvedTy := {
                        ty := wit?.map (·.ty) |>.getD (opaqueWitnessTy tPi), pointee := tPi,
                        rawUnpin? := some ru, rawUnsafeUnpin? := some ruu
                      }
                      let te := mkEntry rt (wit?.bind fun wr => poOffsetsFor subAdt wr.ty)
                      let cb := upsertOracleEntry candB te
                      match checkOracleEntryHasRepr T (traitsStubProgram cb) cb te with
                      | .ok () => some cb
                      | .error _ => none
                  else none
                | _, _ => none
              match tryTargetFirst? with
              | some cb => return some cb
              | none =>
                let (rEff, offsEff?) ←
                  match resolveMissingAdt? T prog clientOracle subAdt refreshedRTys subConsts rTraits
                      (fun e f =>
                        match resolvePoly? T candB e f true with
                        | .ok r => .ok r
                        | .error err =>
                          match resolveFromCommittedFieldCone? T candB e f 24 with
                          | some r => .ok r
                          | none => .error err) candB.cEnumMinBytes trKeys none
                      (findEmbeddedAdtTyInBundle? T candB subAdt.id subNoms subConsts) with
                  | .ok rC => pure (rC, poOffsetsFor subAdt rC.ty)
                  | .error _ =>
                    match rSynth? with
                    | some p => pure p
                    | none => return none
                let frontierEntry := mkEntry rEff offsEff?
                let tryNonPo? : Option PolyBundle :=
                  if !behindPtr && refreshedRTys.all (!·.isPointeeOnly) then
                    let nonPoEntry := { frontierEntry with pointeeOnly := false, pointeeFieldOffsets? := none }
                    let cb := upsertOracleEntry candB nonPoEntry
                    match checkOracleEntryHasRepr T (traitsStubProgram cb) cb nonPoEntry with
                    | .ok () => some cb
                    | .error _ => none
                  else none
                match tryNonPo? with
                | some cb => return some cb
                | none =>
                  let committedB := upsertOracleEntry candB frontierEntry
                  match checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB frontierEntry with
                  | .ok () => return some committedB
                  | .error _ => return none
            match ← tryWithSeen (dId :: seenAdts) with
            | some cb => synthSuccess? := some cb
            | none =>
              if targetPi?.isSome && seenAdts.isEmpty then
                if let some cb := ← tryWithSeen [] then
                  synthSuccess? := some cb
        return synthSuccess?.getD b
      | _ => return cur
  termination_by structural fuel
end

private def internNomKey? (T : Type) [Target T] (b : PolyBundle) (nk : NominalTyKey)
    (pts : Array PolyTyDef) (trs : Array PolyTraitRefDef)
    (tArgs : List ResolvedTraitRef)
    (fuelI : Nat := 24) :
    Option (PolyTyId × Array PolyTyDef × Array PolyTraitRefDef × List ResolvedTraitRef) := do
  match fuelI with
  | 0 => none
  | fuelI' + 1 =>
    let pushPt (d : PolyTyDef) (pts1 : Array PolyTyDef) := (pts1.size, pts1.push d)
    match nk with
    | .int it ps =>
      let (pid, pts1) := pushPt (.Int it ps) pts
      some (pid, pts1, trs, tArgs)
    | .bool =>
      let (pid, pts1) := pushPt .Bool pts
      some (pid, pts1, trs, tArgs)
    | .char =>
      let (pid, pts1) := pushPt .Char pts
      some (pid, pts1, trs, tArgs)
    | .rawByte =>
      let (pid, pts1) := pushPt .RawByte pts
      some (pid, pts1, trs, tArgs)
    | .never =>
      let (pid, pts1) := pushPt .Never pts
      some (pid, pts1, trs, tArgs)
    | .str =>
      let (pid, pts1) := pushPt .Str pts
      some (pid, pts1, trs, tArgs)
    | .vtablePtr tid =>
      let (pid, pts1) := pushPt (.VTablePtr tid) pts
      some (pid, pts1, trs, tArgs)
    | .fnDef fk =>
      match internFnDefKeyClosed? T b fk pts trs fuelI' with
      | some (callee, pts1, trs1) =>
        let (pid, pts2) := pushPt (.FnDef (some callee)) pts1
        some (pid, pts2, trs1, tArgs)
      | none =>
        let (pid, pts1) := pushPt (.FnDef none) pts
        some (pid, pts1, trs, tArgs)
    | .fnPtr abi ins out? br =>
      let mut ptsCur := pts
      let mut trsCur := trs
      let mut tArgsCur := tArgs
      let mut inIds : List PolyTyId := []
      for iNk in ins do
        let (iid, ptsN, trsN, tArgsN) ← internNomKey? T b iNk ptsCur trsCur tArgsCur fuelI'
        ptsCur := ptsN; trsCur := trsN; tArgsCur := tArgsN
        inIds := inIds ++ [iid]
      let (outId?, pts2, trs2, tArgs2) ← match out? with
        | none => pure (none, ptsCur, trsCur, tArgsCur)
        | some oNk =>
          let (oid, ptsN, trsN, tArgsN) ← internNomKey? T b oNk ptsCur trsCur tArgsCur fuelI'
          pure (some oid, ptsN, trsN, tArgsN)
      ptsCur := pts2; trsCur := trs2; tArgsCur := tArgs2
      let (pid, ptsF) := pushPt (.FnPtr abi inIds outId? br) ptsCur
      some (pid, ptsF, trsCur, tArgsCur)
    | .dynTrait tid isFreeze isUnpin rawUnpin rawUnsafeUnpin autoTraitIds assocs assocTraitArgs =>
      let mut ptsCur := pts
      let mut trsCur := trs
      let mut tArgsCur := tArgs
      let mut polyAssocs : List (Nat × Nat × List Nat × Option PolyTyId) := []
      for (trTid, aid, sp, nk?) in assocs do
        match nk? with
        | none => polyAssocs := polyAssocs ++ [(trTid, aid, sp, none)]
        | some ank =>
          let (aidId, ptsN, trsN, tArgsN) ← internNomKey? T b ank ptsCur trsCur tArgsCur fuelI'
          ptsCur := ptsN; trsCur := trsN; tArgsCur := tArgsN
          polyAssocs := polyAssocs ++ [(trTid, aid, sp, some aidId)]
      let mut polyTraitArgs : List (Option (List PolyTyId × List PolyConst)) := []
      for a? in assocTraitArgs do
        match a? with
        | none => polyTraitArgs := polyTraitArgs ++ [none]
        | some (aNks, aConsts) =>
          let mut aTyIds : List PolyTyId := []
          for ank in aNks do
            let (aidId, ptsN, trsN, tArgsN) ← internNomKey? T b ank ptsCur trsCur tArgsCur fuelI'
            ptsCur := ptsN; trsCur := trsN; tArgsCur := tArgsN
            aTyIds := aTyIds ++ [aidId]
          let aPolyConsts := aConsts.map (PolyConst.Int · ⟨.Signed, Target.ptrSize T⟩)
          polyTraitArgs := polyTraitArgs ++ [some (aTyIds, aPolyConsts)]
      let (pid, ptsF) := pushPt (.DynTrait tid polyAssocs isFreeze isUnpin polyTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds) ptsCur
      some (pid, ptsF, trsCur, tArgsCur)
    | .ref mutbl ptNk =>
      let (ptId, pts1, trs1, tArgs1) ← internNomKey? T b ptNk pts trs tArgs fuelI'
      let (pid, pts2) := pushPt (.Ref mutbl ptId) pts1
      some (pid, pts2, trs1, tArgs1)
    | .rawPtr mutbl ptNk =>
      let (ptId, pts1, trs1, tArgs1) ← internNomKey? T b ptNk pts trs tArgs fuelI'
      let (pid, pts2) := pushPt (.RawPtr mutbl ptId) pts1
      some (pid, pts2, trs1, tArgs1)
    | .box ptNk allocNk? =>
      let (ptId, pts1, trs1, tArgs1) ← internNomKey? T b ptNk pts trs tArgs fuelI'
      match allocNk? with
      | none =>
        let (pid, pts2) := pushPt (.Box ptId none) pts1
        some (pid, pts2, trs1, tArgs1)
      | some aNk =>
        let (aId, pts2, trs2, tArgs2) ← internNomKey? T b aNk pts1 trs1 tArgs1 fuelI'
        let (pid, pts3) := pushPt (.Box ptId (some aId)) pts2
        some (pid, pts3, trs2, tArgs2)
    | .nonNull ptNk =>
      let (ptId, pts1, trs1, tArgs1) ← internNomKey? T b ptNk pts trs tArgs fuelI'
      let (rawId, pts2) := pushPt (.RawPtr .Immutable ptId) pts1
      let (pid, pts3) := pushPt (.Pattern rawId (some .PatternedPtrNonNull)) pts2
      some (pid, pts3, trs1, tArgs1)
    | .dynMetadata ptNk =>
      let (ptId, pts1, trs1, tArgs1) ← internNomKey? T b ptNk pts trs tArgs fuelI'
      let (pid, pts2) := pushPt (.DynMetadata ptId) pts1
      some (pid, pts2, trs1, tArgs1)
    | .ptrMetadata ptNk =>
      let (ptId, pts1, trs1, tArgs1) ← internNomKey? T b ptNk pts trs tArgs fuelI'
      let (pid, pts2) := pushPt (.PtrMetadata ptId) pts1
      some (pid, pts2, trs1, tArgs1)
    | .array elemNk len =>
      let (eId, pts1, trs1, tArgs1) ← internNomKey? T b elemNk pts trs tArgs fuelI'
      let (pid, pts2) := pushPt (.Array eId (.Int len ⟨.Signed, Target.ptrSize T⟩)) pts1
      some (pid, pts2, trs1, tArgs1)
    | .slice elemNk =>
      let (eId, pts1, trs1, tArgs1) ← internNomKey? T b elemNk pts trs tArgs fuelI'
      let (pid, pts2) := pushPt (.Slice eId) pts1
      some (pid, pts2, trs1, tArgs1)
    | .pattern baseNk pat =>
      let (bId, pts1, trs1, tArgs1) ← internNomKey? T b baseNk pts trs tArgs fuelI'
      let (pid, pts2) := pushPt (.Pattern bId pat) pts1
      some (pid, pts2, trs1, tArgs1)
    | .adt dId subNoms subConsts =>
      let subAdt ← b.adts.find? (·.id == dId)
      let mut ptsCur := pts
      let mut trsCur := trs
      let mut tArgsCur := tArgs
      let mut subIds : List PolyTyId := []
      for snk in subNoms do
        let (sid, ptsN, trsN, tArgsN) ← internNomKey? T b snk ptsCur trsCur tArgsCur fuelI'
        ptsCur := ptsN; trsCur := trsN; tArgsCur := tArgsN
        subIds := subIds ++ [sid]
      let matchEntry? := b.oracle.entries.find? fun e =>
        !e.isCycleStub && !e.isCycleScratch &&
        e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts &&
        e.traitRefs.length == subAdt.numTraitClauses
      let rTrs ←
        if subAdt.numTraitClauses == 0 then some []
        else match matchEntry? with
          | some e =>
            (buildEntryEnv? T b e).toOption.map (·.traitArgs)
          | none =>
            let fromClauseSpecs? : Option (List ResolvedTraitRef) :=
              if subAdt.traitClauseSpecs.length == subAdt.numTraitClauses then
                subAdt.traitClauseSpecs.zipIdx.mapM fun ((cTid, cTys, cConsts), ci) =>
                  let isDestr := (subAdt.destructClauseMask.bind (·[ci]?)).getD false
                  resolveClauseByNomKey? T b cTid cTys cConsts subNoms subConsts subAdt.traitClauseSpecs isDestr 8
              else none
            let fromBuiltin? : Option (List ResolvedTraitRef) :=
              if subAdt.isTuple || subAdt.isBox || subAdt.isUnsafeCell || subAdt.isUnsafePinned ||
                  subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
                some (List.replicate subAdt.numTraitClauses .UnknownDestruct)
              else match subAdt.destructClauseMask with
                | some mask =>
                  if mask.length == subAdt.numTraitClauses && mask.all id then
                    some (List.replicate subAdt.numTraitClauses .UnknownDestruct)
                  else none
                | none => none
            fromClauseSpecs? <|> fromBuiltin?
      let mut trIds : List TraitRefId := []
      for rtr in rTrs do
        let clauseIdx := tArgsCur.length
        trsCur := trsCur.push (.Clause 0 clauseIdx 0)
        trIds := trIds ++ [trsCur.size - 1]
        tArgsCur := tArgsCur ++ [rtr]
      let cArgs := subConsts.map fun c => PolyConst.Int c ⟨.Signed, Target.ptrSize T⟩
      let (pid, ptsFinal) := pushPt (.Adt dId subIds cArgs trIds) ptsCur
      some (pid, ptsFinal, trsCur, tArgsCur)
    | _ => none
termination_by structural fuelI

mutual
  private def ensureGlobalClosureResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (declId : Nat) (fuel : Nat) (frontierDepth : Nat := 3) : Except String (PolyBundle × Bool) := do
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 =>
      let mut cur := b
      let mut cyc := false
      let mut seenG : List Nat := [declId]
      let mut queueG : List Nat := [declId]
      for _ in [0:cur.globals.size + 1] do
        match queueG with
        | [] => break
        | gid :: rest =>
          queueG := rest
          if let some g := cur.globals.find? (·.id == gid) then
            let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
            if g.bytes.isSome || g.ptrMetadata?.isSome then
              let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur
                emptyEnv g.ty fuel' frontierDepth
              cur := cur'; cyc := cyc || c1
            if let some pm := g.ptrMetadata? then
              let (cur', c2) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur
                emptyEnv pm fuel' frontierDepth
              cur := cur'; cyc := cyc || c2
            for r in g.relocations do
              if !seenG.contains r.globalId then
                seenG := r.globalId :: seenG
                queueG := r.globalId :: queueG
      return (cur, cyc)
  termination_by structural fuel

  private def ensureConstResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (c : PolyConst) (fuel : Nat) (frontierDepth : Nat := 3)
      (depthBias : List Nat := []) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 => do
      match c with
      | .SizeOf pty | .AlignOf pty | .TypeId pty | .OffsetOf pty _ _ =>
        let (b', _, cyc) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b env pty fuel' frontierDepth false depthBias
        return (b', cyc)
      | .FnPtr _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth false depthBias
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .TraitFnPtr tr _ tArgs cArgs trArgs selfTy? =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel' frontierDepth depthBias
        let mut cur := cur0
        let mut cyc := cyc0
        if let some sty := selfTy? then
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env sty fuel' frontierDepth false depthBias
          cur := cur'; cyc := cyc || c1
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth false depthBias
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for tr2 in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr2 fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .GlobalRef declId tArgs cArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth false depthBias
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        let (cur', c2) ← ensureGlobalClosureResolved? T prog clientOracle activeAll activeDirect cur declId fuel' frontierDepth
        return (cur', cyc || c2)
      | .TraitConst tr cid =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel' frontierDepth depthBias
        let mut cur := cur0
        let mut cyc := cyc0
        match ← resolveTraitRef? T cur env tr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          if let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid) then
            let gEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
            for t in gref.typeArgs do
              let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur gEnv t fuel' frontierDepth false depthBias
              cur := cur'; cyc := cyc || c1
            for ca in gref.constArgs do
              let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur gEnv ca fuel' frontierDepth depthBias
              cur := cur'; cyc := cyc || c1
            for gtr in gref.traitRefs do
              let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur gEnv gtr fuel' frontierDepth depthBias
              cur := cur'; cyc := cyc || c1
            if let some g := cur.globals.find? (·.id == gref.declId) then
              let hasInitBody := match g.initFun? with
                | some fid => cur.functions.any (·.id == fid)
                | none => false
              if !(g.bytes.isNone && !hasInitBody && !g.isLocal && g.name.startsWith "core::mem::SizedTypeProperties::") then
                let (cur', c2) ← ensureGlobalClosureResolved? T prog clientOracle activeAll activeDirect cur gref.declId fuel' frontierDepth
                cur := cur'; cyc := cyc || c2
        | _ => pure ()
        return (cur, cyc)
      | .VTablePtr _ _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth false depthBias
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .TraitVTablePtr tr _ =>
        ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel' frontierDepth depthBias
      | _ => return (b, false)
  termination_by structural fuel

  private def ensureTraitRefResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : TraitRefId) (fuel : Nat) (frontierDepth : Nat := 3)
      (depthBias : List Nat := []) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 => do
      match ← getTraitRef? b id with
      | .Clause d cid _ =>
        if d == 0 then
          let selfCyc := (env.traitArgs[cid]?.map resolvedTraitRefHasCycleStub).getD false
          return (b, selfCyc)
        else
          return (b, false)
      | .TraitImpl implId _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let isAlreadyPointeeOnly :=
            match resolvePoly? T cur env t true with
            | .ok r => r.isPointeeOnly
            | .error _ => false
          if isAlreadyPointeeOnly then
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
          else
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth (!activeAll.isEmpty) depthBias
            cur := cur'; cyc := cyc || c1 || r.isCycleStub
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        if let .ok timpl := findImpl? cur implId then
          if !timpl.types.isEmpty then
            let implEnvOpt : Option MonoEnv := (do
              let rTys ← tArgs.mapM (resolvePoly? T cur env · true)
              let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
              let rTrs ← trArgs.mapM (resolveTraitRef? T cur env)
              return ({ tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs } : MonoEnv)).toOption
            if let some implEnv := implEnvOpt then
              for implP in timpl.implTypeArgs do
                match ensurePointeeResolved? T prog clientOracle activeAll [] cur implEnv implP fuel' frontierDepth depthBias with
                | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
                | .error _ => pure ()
        return (cur, cyc)
      | .ParentClause base cid _ pTypeArgs pConstArgs =>
        let (cur0, c0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env base fuel' frontierDepth depthBias
        match ← resolveTraitRef? T cur0 env base with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur0 implId
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur0
              { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } parentId fuel' frontierDepth depthBias
            return (cur1, c0 || c1)
          | none => return (cur0, c0)
        | .Builtin _ _ _ =>
          let fromParents? ← match ← getTraitRef? cur0 base with
            | .BuiltinOrAuto _ _ parents _ _ _ => pure parents[cid]?
            | _ => pure none
          match fromParents? with
          | some parentId =>
            let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur0 env parentId fuel' frontierDepth depthBias
            return (cur1, c0 || c1)
          | none =>
            let mut cur := cur0
            let mut cyc := c0
            for t in pTypeArgs do
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
            for c in pConstArgs do
              match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
            return (cur, cyc)
        | .Dyn .. =>
          let mut cur := cur0
          let mut cyc := c0
          for t in pTypeArgs do
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          for c in pConstArgs do
            match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          return (cur, cyc)
        | _ => return (cur0, c0)
      | .ItemClause base assocId cid _ extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        let (cur0, c0) ← ensureTraitRefResolved? T prog clientOracle activeAll [] b env base fuel' frontierDepth depthBias
        let mut cur := cur0
        let mut cyc := c0
        let mut rExtra : List ResolvedTy := []
        for t in extraTys do
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
          let r ← resolvePoly? T cur env t true
          let r' := { r with isCycleStub := r.isCycleStub || c1 }
          cyc := cyc || r'.isCycleStub
          rExtra := rExtra ++ [r']
        let mut mExtraConsts : List Int := []
        for c in extraConsts do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
          mExtraConsts := mExtraConsts ++ [← resolveConstInt? T cur env c]
        let mut rExtraTrs : List ResolvedTraitRef := []
        for tr in extraTrs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
          let rtr ← resolveTraitRef? T cur env tr
          if resolvedTraitRefHasCycleStub rtr then cyc := true
          rExtraTrs := rExtraTrs ++ [rtr]
        match ← resolveTraitRef? T cur env base with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur
                { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts,
                  traitArgs := implTrs ++ rExtraTrs }
                clauseId fuel' frontierDepth depthBias
              return (cur1, cyc || c1)
            | none => return (cur, cyc)
          | none => return (cur, cyc)
        | .Dyn .. =>
          for t in traitTypeArgs do
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          for c in traitConstArgs do
            match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          return (cur, cyc)
        | _ => return (cur, cyc)
      | .BuiltinOrAuto tid isNoop parentRefs assocTypes pointeeSelfTy? _ =>
        if isNoop then
          return (b, false)
        let mut cur := b
        let mut cyc := false
        for pr in parentRefs do
          match ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env pr fuel' frontierDepth depthBias with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        for (_, pty) in assocTypes do
          match ensureTyResolved? T prog clientOracle activeAll activeDirect cur env pty fuel' frontierDepth (!activeAll.isEmpty) depthBias with
          | .ok (cur', _, c1) => cur := cur'; cyc := cyc || c1
          | .error _ =>
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env pty fuel' frontierDepth depthBias with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
        if let some sTy := pointeeSelfTy? then
          let isDiscKind :=
            ((cur.traits.find? (·.id == tid)).bind (·.langItem)) == some "DiscriminantKind"
          if isDiscKind && activeAll.isEmpty then
            match ensureTyResolved? T prog clientOracle [] [] cur env sTy fuel' frontierDepth false depthBias with
            | .ok (cur', _, c1) => cur := cur'; cyc := cyc || c1
            | .error _ =>
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env sTy fuel' frontierDepth depthBias with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
          else
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env sTy fuel' frontierDepth depthBias with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
        return (cur, cyc)
      | .Dyn _ tArgs cArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        for ca in cArgs do
          match ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        return (cur, cyc)
      | _ => return (b, false)
  termination_by structural fuel

  private def ensurePointeeResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : PolyTyId) (fuel : Nat) (frontierDepth : Nat := 3)
      (depthBias : List Nat := []) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => throw s!"layout resolution recursion limit hit while resolving pointee PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTyDef? b id with
      | .TypeVar d vid =>
        if d == 0 then
          return (b, (env.tyArgs[vid]?.map (·.isCycleStub)).getD false)
        else
          return (b, false)
      | .Slice elem | .Pattern elem _ =>
        ensurePointeeResolved? T prog clientOracle activeAll activeDirect b env elem fuel' frontierDepth depthBias
      | .Array elem count =>
        let (b1, c1) ← ensurePointeeResolved? T prog clientOracle activeAll activeDirect b env elem fuel' frontierDepth depthBias
        let (b2, c2) ← ensureConstResolved? T prog clientOracle activeAll activeDirect b1 env count fuel' frontierDepth depthBias
        return (b2, c1 || c2)
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdtDecl? b declId
        let mut cur := b
        let mut cyc := false
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          let needByValue := adtUsesTypeVarByValue cur adt idx &&
            match resolvePoly? T cur env t true with
            | .ok r => !r.isPointeeOnly
            | .error _ => true
          if needByValue then
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth true depthBias
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; cyc := cyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
          else
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
            let r ← resolvePoly? T cur' env t true
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; cyc := cyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        if trArgs.length != adt.numTraitClauses then
          throw s!"Adt {adt.name} (#{declId}) expects {adt.numTraitClauses} trait args, got {trArgs.length}"
        let rTraits ← trArgs.mapM (resolveTraitRef? T cur env)
        if rTraits.any resolvedTraitRefHasCycleStub then
          cyc := true
        match adt.kind with
        | .Alias inner =>
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll activeDirect cur
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel' frontierDepth depthBias
          return (cur', cyc || c1)
        | _ =>
          let mNomKeys := rTys.map (·.nominalKey)
          let mTrKeys := traitArgKeysOfResolved cur rTraits
          let key : AdtKey := (declId, mNomKeys, mConsts, mTrKeys)
          let sameDeclDepth := (activeAll.filter (fun k => k.1 == declId)).length + (depthBias.filter (· == declId)).length
          match cur.oracle.lookup? declId mNomKeys mConsts mTrKeys with
          | some entry => return (cur, cyc || entry.isCycleStub || entry.isCycleScratch)
          | none =>
            let clientPoHit? : Option PolyBundle :=
              if !activeAll.any (· == key) &&
                  (sameDeclDepth >= frontierDepth || (match adt.kind with | .Opaque => true | _ => false)) then
                match clientOracle.lookup? declId mNomKeys mConsts mTrKeys with
                | some ce =>
                  if ce.pointeeOnly && ce.pointeeInfo.isSome then
                    let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
                    let coneCur := match ensureAdtFieldConeDeps? T prog clientOracle cur adt fieldEnv with
                      | .ok b => b
                      | .error _ => cur
                    let candB := upsertOracleEntry coneCur ce
                    match checkOracleEntryHasRepr T (traitsStubProgram candB) candB ce with
                    | .ok () => some candB
                    | .error _ => none
                  else none
                | none => none
              else none
            if let some candB := clientPoHit? then
              return (candB, cyc)
            else
              let embeddedPis : List PointeeInfo :=
                if !activeAll.any (· == key) then
                  findEmbeddedPtrPointeesInBundle T cur adt.id mNomKeys mConsts
                else []
              let embHit? : Option PolyBundle :=
                if embeddedPis.isEmpty then none
                else
                  let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
                  let coneCur := match ensureAdtFieldConeDeps? T prog clientOracle cur adt fieldEnv with
                    | .ok b => b
                    | .error _ => cur
                  embeddedPis.findSome? fun embPi =>
                    let markerCands : List (Bool × Bool) :=
                      if embPi.unpin then [(true, true)]
                      else [(false, true), (true, false), (false, false)]
                    markerCands.findSome? fun (ru, ruu) =>
                      let (coneCur', embTrs) := validEntryTraitRefs T coneCur rTys mConsts trArgs rTraits
                      let (ptEx, fEx?, uEx?, uuEx?) :=
                        computeSynthesizedEntryExactness T coneCur' adt fieldEnv ru ruu
                      let wit? := inferPointeeWitness? T prog coneCur' adt fieldEnv embPi ru ruu
                      let poOffs? := wit?.bind fun wr => poOffsetsFor adt wr.ty
                      let embEntry : OracleEntry := {
                        declId := adt.id
                        typeArgKeys := mNomKeys
                        constArgs := mConsts
                        traitArgKeys := mTrKeys
                        name := adt.name
                        traitRefs := embTrs
                        monoTy := wit?.map (·.ty) |>.getD (opaqueWitnessTy embPi)
                        pointeeInfo := some embPi
                        rawUnpin? := some ru
                        rawUnsafeUnpin? := some ruu
                        freezeExact? := fEx?
                        unpinExact? := uEx?
                        unsafeUnpinExact? := uuEx?
                        markerTraitsExact := ptEx
                        pointeeOnly := true
                        pointeeFieldOffsets? := poOffs?
                        isCycleStub := false
                        isCycleScratch := false
                      }
                      let candB := upsertOracleEntry coneCur' embEntry
                      match checkOracleEntryHasRepr T (traitsStubProgram candB) candB embEntry with
                      | .ok () => some candB
                      | .error _ => none
              if let some candB := embHit? then
                return (candB, cyc)
              let hasPoByValArg : Bool := (rTys.zipIdx).any fun (r, idx) =>
                adtUsesTypeVarByValue cur adt idx && r.isPointeeOnly && !r.isCycleStub
              let hasCycleStubByValArg : Bool := (rTys.zipIdx).any fun (r, idx) =>
                adtUsesTypeVarByValue cur adt idx && r.isCycleStub
              let hasAnyCycleStubArg : Bool := rTys.any (·.isCycleStub)
              if activeAll.any (· == key) || sameDeclDepth >= frontierDepth + 1 || hasCycleStubByValArg ||
                  (sameDeclDepth >= frontierDepth && hasAnyCycleStubArg) then
                let mk ← resolveMetaKind? T cur env id
                let (basePi, stubTy) := placeholderPointeeForMeta mk
                let stubNk : NominalTyKey := .adt adt.id mNomKeys mConsts
                let (frz, ru, ruu) := stubMarkersForKey cur stubNk
                let inh := stubInhabForKey cur stubNk true
                let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
                let stubEntry : OracleEntry := {
                  declId := adt.id
                  typeArgKeys := mNomKeys
                  constArgs := mConsts
                  traitArgKeys := mTrKeys
                  name := adt.name
                  traitRefs := []
                  monoTy := stubTy
                  pointeeInfo := some stubPi
                  rawUnpin? := some ru
                  rawUnsafeUnpin? := some ruu
                  markerTraitsExact := false
                  pointeeOnly := true
                  isCycleStub := true
                  isCycleScratch := true
                }
                return (upsertOracleEntry cur stubEntry, true)
              else if (sameDeclDepth == frontierDepth || (hasPoByValArg && !activeAll.any (· == key))) &&
                  !adt.isBox &&
                  (adt.isUnsafeCell || adt.isUnsafePinned ||
                    (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)) then
                let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
                let activeAll' := key :: activeAll
                let (pass1B, fieldCyc) ← ensureAdtFieldsResolved? T prog clientOracle activeAll' [] cur adt fieldEnv fuel' none frontierDepth depthBias true
                let passOracle : LayoutOracle := if fieldCyc then { entries := [] } else clientOracle
                let rPass1 ← resolveMissingAdt? T prog passOracle adt rTys mConsts rTraits
                  (fun e fid => resolvePoly? T pass1B e fid true) pass1B.cEnumMinBytes mTrKeys none
                  (findEmbeddedAdtTyInBundle? T pass1B adt.id mNomKeys mConsts)
                let (cleanB, frontierTrs) := validEntryTraitRefs T (stripNewStubs cur pass1B) rTys mConsts trArgs rTraits
                let mkFrontierEntry (baseB : PolyBundle) (r : ResolvedTy) (withOffsets : Bool) : OracleEntry :=
                  let (ptEx, fEx?, uEx?, uuEx?) :=
                    computeSynthesizedEntryExactness T baseB adt fieldEnv r.isRawUnpin r.isRawUnsafeUnpin
                  let poOffsets? := if withOffsets then poOffsetsFor adt r.ty else none
                  {
                    declId := adt.id
                    typeArgKeys := mNomKeys
                    constArgs := mConsts
                    traitArgKeys := mTrKeys
                    name := adt.name
                    traitRefs := frontierTrs
                    monoTy := r.ty
                    pointeeInfo := some r.pointee
                    rawUnpin? := r.rawUnpin?
                    rawUnsafeUnpin? := r.rawUnsafeUnpin?
                    freezeExact? := fEx?
                    unpinExact? := uEx?
                    unsafeUnpinExact? := uuEx?
                    markerTraitsExact := ptEx
                    pointeeOnly := true
                    pointeeFieldOffsets? := poOffsets?
                    isCycleStub := false
                    isCycleScratch := false
                  }
                let buildFrontierCone (candEntry : OracleEntry) : Except String PolyBundle := do
                  let mut coneB := upsertOracleEntry cleanB candEntry
                  for ((nk, rArg), idx) in (candEntry.typeArgKeys.zip rTys).zipIdx do
                    let usedByVal := adtUsesTypeVarByValue coneB adt idx (includeZeroArray := true)
                    if usedByVal || !rArg.isPointeeOnly || !isDirectMissingAdtNk coneB nk then
                      coneB ← ensureNominalKeyConeDeps? T prog clientOracle coneB nk (some rArg.pointee) 32 [] false (some rArg.ty)
                  coneB ← ensureAdtFieldConeDeps? T prog clientOracle coneB adt fieldEnv
                  return coneB
                let tryCommitFrontier (candEntry : OracleEntry) : Except String PolyBundle := do
                  let committedB ← buildFrontierCone candEntry
                  match checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB candEntry with
                  | .ok () => return committedB
                  | .error firstErr =>
                    match resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                        (fun e fid =>
                          match resolvePoly? T committedB e fid true with
                          | .ok r => .ok r
                          | .error err =>
                            match resolveFromCommittedFieldCone? T committedB e fid 24 with
                            | some r => .ok r
                            | none => .error err) committedB.cEnumMinBytes mTrKeys none
                        (findEmbeddedAdtTyInBundle? T committedB adt.id mNomKeys mConsts) with
                    | .ok rRef =>
                      let refEntry := { candEntry with
                        monoTy := rRef.ty
                        pointeeInfo := some rRef.pointee
                        pointeeFieldOffsets? := poOffsetsFor adt rRef.ty
                      }
                      let refB := upsertOracleEntry committedB refEntry
                      checkOracleEntryHasRepr T (traitsStubProgram refB) refB refEntry
                      return refB
                    | .error _ => throw firstErr
                let clientCandB? : Option PolyBundle :=
                  if fieldCyc then
                    match clientOracle.lookup? adt.id mNomKeys mConsts mTrKeys with
                    | some ce =>
                      match ce.pointeeInfo with
                      | some cpi =>
                        let cRes : ResolvedTy := {
                          ty := ce.monoTy, pointee := cpi,
                          rawUnpin? := ce.rawUnpin?.orElse (fun _ => rPass1.rawUnpin?),
                          rawUnsafeUnpin? := ce.rawUnsafeUnpin?.orElse (fun _ => rPass1.rawUnsafeUnpin?)
                        }
                        let cEntry := mkFrontierEntry cleanB cRes true
                        let cEntry := match ce.pointeeFieldOffsets? with
                          | some _ => { cEntry with pointeeFieldOffsets? := ce.pointeeFieldOffsets? }
                          | none => cEntry
                        (tryCommitFrontier cEntry).toOption
                      | none => none
                    | none => none
                  else none
                if let some candB := clientCandB? then
                  return (candB, cyc)
                let frontierEntry := mkFrontierEntry cleanB rPass1 true
                match buildFrontierCone frontierEntry with
                | .error err => throw err
                | .ok coneB =>
                  match checkOracleEntryHasRepr T (traitsStubProgram coneB) coneB frontierEntry with
                  | .ok () =>
                    return (coneB, cyc)
                  | .error err =>
                    if !fieldCyc then throw err
                    match resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                        (fun e fid =>
                          match resolvePoly? T coneB e fid true with
                          | .ok r => .ok r
                          | .error err2 =>
                            match resolveFromCommittedFieldCone? T coneB e fid 24 with
                            | some r => .ok r
                            | none => .error err2) coneB.cEnumMinBytes mTrKeys none
                        (findEmbeddedAdtTyInBundle? T coneB adt.id mNomKeys mConsts) with
                    | .error _ => throw err
                    | .ok rCone =>
                      let coneEntry := mkFrontierEntry coneB rCone true
                      let committedB := upsertOracleEntry coneB coneEntry
                      checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB coneEntry
                      return (committedB, cyc)
              else
                let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env id fuel' frontierDepth false depthBias
                return (cur', cyc || c1 || r.isCycleStub)
      | _ =>
        let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] b env id fuel' frontierDepth true depthBias
        return (cur', c1 || r.isCycleStub)
  termination_by structural fuel

  private def ensureAdtFieldsResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (actAll actDirect : List AdtKey) (startB : PolyBundle)
      (adt : PolyAdtDecl) (fieldEnv : MonoEnv) (fuel : Nat)
      (prioTy? : Option Ty := none) (frontierDepth : Nat := 3)
      (depthBias : List Nat := []) (allowFrontierCut : Bool := false) :
      Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => throw s!"layout resolution recursion limit hit while resolving fields of `{adt.name}` (#{adt.id})"
    | fuel' + 1 => do
      let mut sb := startB
      let mut fCyc := false
      match adt.kind with
      | .Struct fields =>
        let _ := prioTy?
        for f in fields do
          let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel' frontierDepth allowFrontierCut depthBias
          sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Union fields =>
        for f in fields do
          let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel' frontierDepth allowFrontierCut depthBias
          sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Enum variants =>
        for (_, _, fs) in variants do
          for f in fs do
            let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel' frontierDepth allowFrontierCut depthBias
            sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Opaque | .Alias _ => pure ()
      return (sb, fCyc)
  termination_by structural fuel

  private def ensureTyResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : PolyTyId) (fuel : Nat := 64) (frontierDepth : Nat := 3)
      (allowFrontierCut : Bool := false) (depthBias : List Nat := []) :
      Except String (PolyBundle × ResolvedTy × Bool) :=
    match fuel with
    | 0 => throw s!"layout resolution recursion limit hit on PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTyDef? b id with
      | .Ref _ pt =>
        let (cur, cyc) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env pt fuel' frontierDepth depthBias
        let r ← resolvePoly? T cur env id
        return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .Box pt alloc? =>
        let mut cur := b
        let mut cyc := false
        if let some allocId := alloc? then
          let (cur', rAlloc, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env allocId fuel' frontierDepth false depthBias
          cur := cur'; cyc := cyc || c1 || rAlloc.isCycleStub
        let (cur', c2) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env pt fuel' frontierDepth depthBias
        let allCyc := cyc || c2
        let r ← resolvePoly? T cur' env id (allCyc && !activeAll.isEmpty)
        return (cur', { r with isCycleStub := r.isCycleStub || allCyc }, allCyc || r.isCycleStub)
      | .RawPtr _ pt | .PtrMetadata pt | .DynMetadata pt =>
        match resolvePoly? T b env id with
        | .ok r => return (b, r, r.isCycleStub)
        | .error _ =>
          let (cur, cyc) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env pt fuel' frontierDepth depthBias
          let r ← resolvePoly? T cur env id
          return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .FnDef (some (.Fun fref)) =>
        let mut cur := b
        let mut cyc := false
        for t in fref.typeArgs do
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for c in fref.constArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env c fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for tr in fref.traitRefs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
        return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .FnDef (some (.Trait trId _ tArgs cArgs trArgs selfTy?)) =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env trId fuel' frontierDepth depthBias
        let mut cur := cur0
        let mut cyc := cyc0
        if let some sp := selfTy? then
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env sp fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for t in tArgs do
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for c in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env c fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
        return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .FnPtr _ inputs output? _ =>
        let mut cur := b
        let mut cyc := false
        for t in inputs do
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        if let some o := output? then
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env o fuel' frontierDepth depthBias
          cur := cur'; cyc := cyc || c1
        let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
        return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .Array elem count =>
        let (b1, c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect b env count fuel' frontierDepth
        let mCount ← resolveConstInt? T b1 env count
        if mCount == 0 then
          let (b2, c2) ← ensurePointeeResolved? T prog clientOracle activeAll [] b1 env elem fuel' frontierDepth depthBias
          let r ← resolvePoly? T b2 env id (c2 && !activeAll.isEmpty)
          let allCyc := c1 || c2 || r.isCycleStub
          return (b2, { r with isCycleStub := allCyc }, allCyc)
        else
          let (b2, rElem, c2) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b1 env elem fuel' frontierDepth false depthBias
          let r ← resolvePoly? T b2 env id ((c2 || rElem.isCycleStub) && !activeAll.isEmpty)
          let allCyc := c1 || c2 || rElem.isCycleStub || r.isCycleStub
          return (b2, { r with isCycleStub := allCyc }, allCyc)
      | .Slice elem | .Pattern elem _ =>
        let (b1, rElem, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b env elem fuel' frontierDepth false depthBias
        let c := c1 || rElem.isCycleStub
        let r ← resolvePoly? T b1 env id (c && !activeAll.isEmpty)
        let allCyc := c || r.isCycleStub
        return (b1, { r with isCycleStub := allCyc }, allCyc)
      | .DynTrait _ assocs _ _ assocTraitArgs _ _ _ =>
        let mut cur := b
        let mut cyc := false
        for (_, _, _, pty?) in assocs do
          if let some pty := pty? then
            match ensureTyResolved? T prog clientOracle activeAll activeDirect cur env pty fuel' frontierDepth allowFrontierCut depthBias with
            | .ok (cur', rAssoc, c1) => cur := cur'; cyc := cyc || c1 || rAssoc.isCycleStub
            | .error _ =>
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env pty fuel' frontierDepth depthBias with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
        for aarg? in assocTraitArgs do
          if let some (ts, cs) := aarg? then
            for t in ts do
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
            for c in cs do
              match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
        let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
        let allCyc := cyc || r.isCycleStub
        return (cur, { r with isCycleStub := allCyc }, allCyc)
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll [] b env trId fuel' frontierDepth depthBias
        let mut cur := cur0
        let mut cyc := cyc0
        let rTr ← resolveTraitRef? T cur env trId
        if resolvedTraitRefHasCycleStub rTr then cyc := true
        match rTr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
          let mut rExtra : List ResolvedTy := []
          for (t, idx) in extraTys.zipIdx do
            let byVal := tyUsesTypeVarByValue cur (implTys.length + idx) assocPolyTy
            if byVal then
              let directByVal := tyUsesTypeVarDirectlyByValue cur (implTys.length + idx) assocPolyTy
              let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll (if directByVal then activeDirect else []) cur env t fuel' frontierDepth allowFrontierCut depthBias
              let r' := { r with isCycleStub := r.isCycleStub || c1 }
              cur := cur'; cyc := cyc || c1 || r'.isCycleStub
              rExtra := rExtra ++ [r']
            else
              let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
              let r ← resolvePoly? T cur' env t true
              let r' := { r with isCycleStub := r.isCycleStub || c1 }
              cur := cur'; cyc := cyc || c1 || r'.isCycleStub
              rExtra := rExtra ++ [r']
          let mut mExtraConsts : List Int := []
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
            mExtraConsts := mExtraConsts ++ [← resolveConstInt? T cur env c]
          let mut rExtraTrs : List ResolvedTraitRef := []
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
            let rtr ← resolveTraitRef? T cur env tr
            if resolvedTraitRefHasCycleStub rtr then cyc := true
            rExtraTrs := rExtraTrs ++ [rtr]
          let subEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts ++ mExtraConsts
            traitArgs := implTrs ++ rExtraTrs
          }
          let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur subEnv assocPolyTy fuel' frontierDepth allowFrontierCut depthBias
          let allCyc := cyc || c1 || r.isCycleStub
          return (cur', { r with isCycleStub := allCyc }, allCyc)
        | .Builtin _ assocTypes _ =>
          for t in extraTys do
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) =>
            let allCyc := cyc || r.isCycleStub
            return (cur, { r with isCycleStub := allCyc }, allCyc)
          | none =>
            match ← getTraitRef? cur trId with
            | .BuiltinOrAuto _ false _ polyAssocs _ _ =>
              match polyAssocs.find? (fun p => p.1 == assocId) with
              | some (_, assocPolyTy) =>
                let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env assocPolyTy fuel' frontierDepth allowFrontierCut depthBias
                let allCyc := cyc || c1 || r.isCycleStub
                return (cur', { r with isCycleStub := allCyc }, allCyc)
              | none =>
                let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
                let allCyc := cyc || r.isCycleStub
                return (cur, { r with isCycleStub := allCyc }, allCyc)
            | _ =>
              let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
              let allCyc := cyc || r.isCycleStub
              return (cur, { r with isCycleStub := allCyc }, allCyc)
        | _ =>
          for t in extraTys do
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth depthBias
            cur := cur'; cyc := cyc || c1
          let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
          let allCyc := cyc || r.isCycleStub
          return (cur, { r with isCycleStub := allCyc }, allCyc)
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdtDecl? b declId
        let sameDeclDepth := (activeAll.filter (fun k => k.1 == declId)).length + (depthBias.filter (· == declId)).length
        if allowFrontierCut && sameDeclDepth >= frontierDepth && !activeDirect.any (·.1 == declId) &&
            !adt.isBox &&
            (adt.isUnsafeCell || adt.isUnsafePinned ||
              (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)) then
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env id fuel' frontierDepth depthBias
          let r ← resolvePoly? T cur' env id true
          let allCyc := c1 || r.isCycleStub
          return (cur', { r with isCycleStub := allCyc }, allCyc)
        let mut cur := b
        let mut argCyc := false
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          if adtUsesTypeVarByValue cur adt idx then
            let directByVal := adtUsesTypeVarDirectlyByValue cur adt idx
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll (if directByVal then activeDirect else []) cur env t fuel' frontierDepth allowFrontierCut depthBias
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; argCyc := argCyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
          else
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
            let r ← resolvePoly? T cur' env t true
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; argCyc := argCyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth depthBias
          cur := cur'; argCyc := argCyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth depthBias
          cur := cur'; argCyc := argCyc || c1
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        if trArgs.length != adt.numTraitClauses then
          throw s!"Adt {adt.name} (#{declId}) expects {adt.numTraitClauses} trait args, got {trArgs.length}"
        let rTraits ← trArgs.mapM (resolveTraitRef? T cur env)
        if rTraits.any resolvedTraitRefHasCycleStub then
          argCyc := true
        match adt.kind with
        | .Alias inner =>
          let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel' frontierDepth allowFrontierCut depthBias
          let allCyc := argCyc || c1 || r.isCycleStub
          return (cur', { r with isCycleStub := allCyc }, allCyc)
        | _ =>
          let mNomKeys := rTys.map (·.nominalKey)
          let mTrKeys := traitArgKeysOfResolved cur rTraits
          let key : AdtKey := (declId, mNomKeys, mConsts, mTrKeys)
          if activeDirect.any (· == key) then
            throw s!"by-value cyclic ADT `{adt.name}` (#{declId}) has infinite size"
          let hasPoByValArg : Bool := (rTys.zipIdx).any fun (r, idx) =>
            adtUsesTypeVarByValue cur adt idx && r.isPointeeOnly && !r.isCycleStub
          if allowFrontierCut && hasPoByValArg && !activeAll.isEmpty && !adt.isBox &&
              (adt.isUnsafeCell || adt.isUnsafePinned ||
                (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)) then
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env id fuel' frontierDepth depthBias
            let r ← resolvePoly? T cur' env id true
            let allCyc := argCyc || c1 || r.isCycleStub
            return (cur', { r with isCycleStub := allCyc }, allCyc)
          let existingEntry? := cur.oracle.lookup? declId mNomKeys mConsts mTrKeys
          let needUpgradePo : Bool := match existingEntry? with
            | some entry =>
              entry.pointeeOnly && !entry.isCycleStub && !activeAll.any (· == key) &&
              (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)
            | none => false
          if let some entry := existingEntry? then
            if !needUpgradePo then
              let isCycleStub := entry.isCycleStub || (entry.pointeeOnly && activeAll.any (· == key))
              let r ← resolvePoly? T cur env id isCycleStub
              let cyc := argCyc || isCycleStub || entry.isCycleScratch
              return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc)
          let rustcPoEntry? : Option OracleEntry :=
            if activeAll.any (· == key) || mNomKeys.any (nominalKeyHasUnknown · 48) then none
            else
              let matchesRustcKey (e : OracleEntry) : Bool :=
                !e.isCycleStub && !e.isCycleScratch &&
                e.matchesKey adt.id mNomKeys mConsts mTrKeys
              (cur.rustcOracleEntries.find? fun e => !e.pointeeOnly && matchesRustcKey e) <|>
              (cur.rustcOracleEntries.find? fun e => e.pointeeOnly && matchesRustcKey e)
          let prevFrontierPi? : Option PointeeInfo :=
            if needUpgradePo then existingEntry?.bind (·.pointeeInfo)
            else rustcPoEntry?.bind (·.pointeeInfo)
          let embeddedPiEntry? : Option OracleEntry :=
            if needUpgradePo || activeAll.any (· == key) then none
            else
              (findEmbeddedPtrPointeeInBundle? T cur adt.id mNomKeys mConsts).map fun epi => {
                declId := adt.id, typeArgKeys := mNomKeys, constArgs := mConsts, traitArgKeys := mTrKeys,
                name := adt.name, monoTy := placeholderTyForPointee epi, pointeeInfo := some epi,
                markerTraitsExact := false, pointeeOnly := true
              }
          let embeddedAdtTy? : Option Ty :=
            if activeAll.any (· == key) then none
            else findEmbeddedAdtTyInBundle? T cur adt.id mNomKeys mConsts
          let preservedPoEntry? : Option OracleEntry :=
            if activeAll.any (· == key) || mNomKeys.any (nominalKeyHasUnknown · 48) then none
            else (cur.oracle.entries.find? fun e =>
              e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
              e.pointeeFieldOffsets?.isSome &&
              e.matchesKey adt.id mNomKeys mConsts mTrKeys)
              <|> rustcPoEntry?
          let targetPoEntry? : Option OracleEntry :=
            if needUpgradePo then existingEntry?
            else match clientOracle.lookup? adt.id mNomKeys mConsts mTrKeys with
              | some ce => if ce.pointeeOnly then some ce else (preservedPoEntry? <|> embeddedPiEntry?)
              | none => preservedPoEntry? <|> embeddedPiEntry?
          if activeAll.any (· == key) then
            let mk ← resolveMetaKind? T cur env id
            let (basePi, stubTy) := placeholderPointeeForMeta mk
            let stubNk : NominalTyKey := .adt adt.id mNomKeys mConsts
            let (frz, ru, ruu) := stubMarkersForKey cur stubNk
            let inh := stubInhabForKey cur stubNk true
            let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
            let stubEntry : OracleEntry := {
              declId := adt.id
              typeArgKeys := mNomKeys
              constArgs := mConsts
              traitArgKeys := mTrKeys
              name := adt.name
              traitRefs := []
              monoTy := stubTy
              pointeeInfo := some stubPi
              rawUnpin? := some ru
              rawUnsafeUnpin? := some ruu
              markerTraitsExact := false
              pointeeOnly := true
              isCycleStub := true
              isCycleScratch := true
            }
            return (upsertOracleEntry cur stubEntry,
              { ty := stubTy, pointee := stubPi, isPointeeOnly := true, isCycleStub := true,
                nominalKey := .adt adt.id mNomKeys mConsts,
                rawUnpin? := some ru, rawUnsafeUnpin? := some ruu }, true)
          let baseBundle := cur
          let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
          let activeAll' := key :: activeAll
          let activeDirect' := key :: activeDirect
          let (pass1B, fieldCyc) ←
            ensureAdtFieldsResolved? T prog clientOracle activeAll' activeDirect' baseBundle adt fieldEnv fuel' none frontierDepth depthBias
          let (rPass1, usedClientCe) ←
            if fieldCyc then
              let allowPo := true
              match clientOracle.lookup? adt.id mNomKeys mConsts mTrKeys with
              | some ce =>
                match ce.pointeeOnly, ce.pointeeInfo with
                | false, some pi =>
                  pure ({ ty := ce.monoTy, pointee := pi, rawUnpin? := ce.rawUnpin?, rawUnsafeUnpin? := ce.rawUnsafeUnpin? }, true)
                | _, _ =>
                  pure (← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T pass1B e fid allowPo) pass1B.cEnumMinBytes mTrKeys targetPoEntry?, false)
              | none =>
                pure (← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                  (fun e fid => resolvePoly? T pass1B e fid allowPo) pass1B.cEnumMinBytes mTrKeys targetPoEntry?, false)
            else
              pure (← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
                (fun e fid => resolvePoly? T pass1B e fid) pass1B.cEnumMinBytes mTrKeys targetPoEntry? embeddedAdtTy?, false)
          let sameStubKey (a b : OracleEntry) : Bool :=
            a.matchesKey b.declId b.typeArgKeys b.constArgs b.traitArgKeys
          let baseStubs := baseBundle.oracle.entries.filter (fun se => se.isCycleStub)
          let hasSelfStub : Bool :=
            pass1B.oracle.entries.any fun se =>
              se.isCycleStub && se.matchesKey key.1 key.2.1 key.2.2.1 key.2.2.2
          let hitOuterStub : Bool :=
            pass1B.oracle.entries.any fun se =>
              se.isCycleStub &&
              activeAll.any (fun ak => se.matchesKey ak.1 ak.2.1 ak.2.2.1 ak.2.2.2) &&
              !(baseStubs.any (sameStubKey · se))
          let isOuterCycleDep : Bool :=
            argCyc || !hasSelfStub || hitOuterStub
          if !fieldCyc then
            let (ptEx, fEx?, uEx?, uuEx?) :=
              computeSynthesizedEntryExactness T pass1B adt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
            let (pass1B', entryTrs) := validEntryTraitRefs T pass1B rTys mConsts trArgs rTraits
            let newEntry : OracleEntry := {
              declId := adt.id
              typeArgKeys := mNomKeys
              constArgs := mConsts
              traitArgKeys := mTrKeys
              name := adt.name
              traitRefs := entryTrs
              monoTy := rPass1.ty
              pointeeInfo := some rPass1.pointee
              rawUnpin? := rPass1.rawUnpin?
              rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
              freezeExact? := fEx?
              unpinExact? := uEx?
              unsafeUnpinExact? := uuEx?
              markerTraitsExact := ptEx
              pointeeOnly := false
              isCycleScratch := argCyc
            }
            if let some oldPi := prevFrontierPi? then
              if newEntry.pointeeInfo != some oldPi then
                throw s!"by-value upgrade of pointeeOnly ADT `{adt.name}` (#{adt.id}) changed PointeeInfo"
            let committedB := upsertOracleEntry pass1B' newEntry
            let rResolved ← resolvePoly? T committedB env id (argCyc && !activeAll.isEmpty)
            return (committedB, { rResolved with isCycleStub := rResolved.isCycleStub || argCyc }, argCyc)
          else if !activeAll.isEmpty && isOuterCycleDep then
            let (ptEx, fEx?, uEx?, uuEx?) :=
              computeSynthesizedEntryExactness T pass1B adt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
            let tempEntry : OracleEntry := {
              declId := adt.id
              typeArgKeys := mNomKeys
              constArgs := mConsts
              traitArgKeys := mTrKeys
              name := adt.name
              traitRefs := []
              monoTy := rPass1.ty
              pointeeInfo := some rPass1.pointee
              rawUnpin? := rPass1.rawUnpin?
              rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
              freezeExact? := fEx?
              unpinExact? := uEx?
              unsafeUnpinExact? := uuEx?
              markerTraitsExact := ptEx
              pointeeOnly := false
              isCycleScratch := true
            }
            return (upsertOracleEntry pass1B tempEntry,
              { rPass1 with isCycleStub := true, nominalKey := .adt adt.id mNomKeys mConsts }, true)
          else
            let cleanBaseB := withOracleEntries pass1B
              (pass1B.oracle.entries.filter (fun e => !e.isCycleScratch && !e.isCycleStub))
            let (seedPtEx, seedFEx?, seedUEx?, seedUuEx?) :=
              computeSynthesizedEntryExactness T cleanBaseB adt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
            let seededEntry : OracleEntry := {
              declId := adt.id
              typeArgKeys := mNomKeys
              constArgs := mConsts
              traitArgKeys := mTrKeys
              name := adt.name
              traitRefs := []
              monoTy := rPass1.ty
              pointeeInfo := some rPass1.pointee
              rawUnpin? := rPass1.rawUnpin?
              rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
              freezeExact? := seedFEx?
              unpinExact? := seedUEx?
              unsafeUnpinExact? := seedUuEx?
              markerTraitsExact := seedPtEx
              pointeeOnly := false
            }
            let seededB := upsertOracleEntry cleanBaseB seededEntry
            let subDepthBias := key.1 :: activeAll.map (·.1) ++ depthBias
            let (pass2B, _) ←
              ensureAdtFieldsResolved? T prog clientOracle [] [] seededB adt fieldEnv fuel' (some rPass1.ty) frontierDepth subDepthBias
            let rFinal ← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
              (fun e fid => resolvePoly? T pass2B e fid) pass2B.cEnumMinBytes mTrKeys targetPoEntry? embeddedAdtTy?
            let (rFinal, pass2B, pass3ClientOracle, pass3EmbeddedTy?) ←
              if rFinal.pointee != rPass1.pointee ||
                  rFinal.isRawUnpin != rPass1.isRawUnpin ||
                  rFinal.isRawUnsafeUnpin != rPass1.isRawUnsafeUnpin then
                if !usedClientCe then
                  let (rePtEx, reFEx?, reUEx?, reUuEx?) :=
                    computeSynthesizedEntryExactness T cleanBaseB adt fieldEnv rFinal.isRawUnpin rFinal.isRawUnsafeUnpin
                  let reSeededEntry : OracleEntry := {
                    seededEntry with
                    monoTy := rFinal.ty
                    pointeeInfo := some rFinal.pointee
                    rawUnpin? := rFinal.rawUnpin?
                    rawUnsafeUnpin? := rFinal.rawUnsafeUnpin?
                    freezeExact? := reFEx?
                    unpinExact? := reUEx?
                    unsafeUnpinExact? := reUuEx?
                    markerTraitsExact := rePtEx
                  }
                  let reSeededB := upsertOracleEntry cleanBaseB reSeededEntry
                  let (rePass2B, _) ←
                    ensureAdtFieldsResolved? T prog clientOracle [] [] reSeededB adt fieldEnv fuel' (some rFinal.ty) frontierDepth subDepthBias
                  let rFinal2 ← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T rePass2B e fid) rePass2B.cEnumMinBytes mTrKeys targetPoEntry? embeddedAdtTy?
                  if rFinal2.pointee != rFinal.pointee ||
                      rFinal2.isRawUnpin != rFinal.isRawUnpin ||
                      rFinal2.isRawUnsafeUnpin != rFinal.isRawUnsafeUnpin then
                    throw s!"cyclic ADT `{adt.name}` (#{adt.id}) PointeeInfo did not reach a fixed point"
                  pure (rFinal2, rePass2B, clientOracle, embeddedAdtTy?)
                else
                  let rPass1Fb ← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T pass1B e fid true) pass1B.cEnumMinBytes mTrKeys targetPoEntry?
                  let (fbPtEx, fbFEx?, fbUEx?, fbUuEx?) :=
                    computeSynthesizedEntryExactness T cleanBaseB adt fieldEnv rPass1Fb.isRawUnpin rPass1Fb.isRawUnsafeUnpin
                  let fbSeededEntry : OracleEntry := {
                    seededEntry with
                    monoTy := rPass1Fb.ty
                    pointeeInfo := some rPass1Fb.pointee
                    rawUnpin? := rPass1Fb.rawUnpin?
                    rawUnsafeUnpin? := rPass1Fb.rawUnsafeUnpin?
                    freezeExact? := fbFEx?
                    unpinExact? := fbUEx?
                    unsafeUnpinExact? := fbUuEx?
                    markerTraitsExact := fbPtEx
                  }
                  let fbSeededB := upsertOracleEntry cleanBaseB fbSeededEntry
                  let (fbPass2B, _) ←
                    ensureAdtFieldsResolved? T prog clientOracle [] [] fbSeededB adt fieldEnv fuel' (some rPass1Fb.ty) frontierDepth subDepthBias
                  let rFinalFb ← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T fbPass2B e fid) fbPass2B.cEnumMinBytes mTrKeys targetPoEntry?
                  if rFinalFb.pointee != rPass1Fb.pointee ||
                      rFinalFb.isRawUnpin != rPass1Fb.isRawUnpin ||
                      rFinalFb.isRawUnsafeUnpin != rPass1Fb.isRawUnsafeUnpin then
                    throw s!"cyclic ADT `{adt.name}` (#{adt.id}) PointeeInfo did not reach a fixed point"
                  pure (rFinalFb, fbPass2B, ({ entries := [] } : LayoutOracle), none)
              else
                pure (rFinal, pass2B, clientOracle, embeddedAdtTy?)
            let (finalPtEx, finalFEx?, finalUEx?, finalUuEx?) :=
              computeSynthesizedEntryExactness T pass2B adt fieldEnv rFinal.isRawUnpin rFinal.isRawUnsafeUnpin
            let (pass2B', finalTrs) := validEntryTraitRefs T pass2B rTys mConsts trArgs rTraits
            let finalEntry : OracleEntry := {
              declId := adt.id
              typeArgKeys := mNomKeys
              constArgs := mConsts
              traitArgKeys := mTrKeys
              name := adt.name
              traitRefs := finalTrs
              monoTy := rFinal.ty
              pointeeInfo := some rFinal.pointee
              rawUnpin? := rFinal.rawUnpin?
              rawUnsafeUnpin? := rFinal.rawUnsafeUnpin?
              freezeExact? := finalFEx?
              unpinExact? := finalUEx?
              unsafeUnpinExact? := finalUuEx?
              markerTraitsExact := finalPtEx
              pointeeOnly := false
            }
            if let some oldPi := prevFrontierPi? then
              if finalEntry.pointeeInfo != some oldPi then
                throw s!"by-value upgrade of pointeeOnly ADT `{adt.name}` (#{adt.id}) changed PointeeInfo"
            let committedB :=
              let cleanBaseB' := { cleanBaseB with polyTypes := pass2B'.polyTypes, traitRefs := pass2B'.traitRefs }
              upsertOracleEntry cleanBaseB' finalEntry
            let (pass3B, _) ←
              ensureAdtFieldsResolved? T prog clientOracle [] [] committedB adt fieldEnv fuel' (some rFinal.ty) frontierDepth subDepthBias
            let rCheck ← resolveMissingAdt? T prog pass3ClientOracle adt rTys mConsts rTraits
              (fun e fid => resolvePoly? T pass3B e fid) pass3B.cEnumMinBytes mTrKeys targetPoEntry? pass3EmbeddedTy?
            if rCheck != rFinal then
              throw s!"cyclic ADT `{adt.name}` (#{adt.id}) final layout did not match Pass 2"
            let rFinalResolved ← resolvePoly? T pass3B env id
            let mergedPass3B : PolyBundle :=
              if activeAll.isEmpty then pass3B
              else
                let preservedScratch := baseBundle.oracle.entries.filter fun se =>
                  (se.isCycleStub || se.isCycleScratch) &&
                  !(pass3B.oracle.entries.any (sameStubKey · se))
                withOracleEntries pass3B (pass3B.oracle.entries ++ preservedScratch)
            return (mergedPass3B, { rFinalResolved with isCycleStub := rFinalResolved.isCycleStub || argCyc }, argCyc)
      | .TypeVar 0 vid =>
        if !allowFrontierCut && activeAll.isEmpty then
          if let some rArg := env.tyArgs[vid]? then
            if rArg.isPointeeOnly && !rArg.isCycleStub then
              if let some (rootId, ptsNew, trsNew, tArgsNew) :=
                  internNomKey? T b rArg.nominalKey b.polyTypes b.traitRefs [] 48 then
                let tmpB : PolyBundle := { b with polyTypes := ptsNew, traitRefs := trsNew }
                let tmpEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := tArgsNew }
                let (tmpBOut, rUp, cUp) ← ensureTyResolved? T prog clientOracle [] [] tmpB tmpEnv rootId fuel' frontierDepth false
                let outB : PolyBundle := { b with oracle := tmpBOut.oracle, hasPointeeOnly := tmpBOut.hasPointeeOnly, polyTypes := tmpBOut.polyTypes, traitRefs := tmpBOut.traitRefs }
                return (outB, rUp, cUp)
        let r ← resolvePoly? T b env id (!activeAll.isEmpty)
        return (b, r, r.isCycleStub)
      | _ =>
        let r ← resolvePoly? T b env id (!activeAll.isEmpty)
        return (b, r, r.isCycleStub)
  termination_by structural fuel
end

private def frontierTyFuel (frontierDepth : Nat) : Nat :=
  max 192 (frontierDepth * 32 + 64)

mutual
  private def ensurePlaceResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (frontierDepth : Nat := 3) : Except String PolyBundle :=
    match p with
    | .Local _ => return b
    | .Global declId tArgs cArgs => do
      let mut cur := b
      for t in tArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t (frontierTyFuel frontierDepth) frontierDepth).1
      for c in cArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c (frontierTyFuel frontierDepth) frontierDepth).1
      let mut seenG : List Nat := [declId]
      let mut queueG : List Nat := [declId]
      for _ in [0:cur.globals.size + 1] do
        match queueG with
        | [] => break
        | gid :: rest =>
          queueG := rest
          if let some g := cur.globals.find? (·.id == gid) then
            let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
            if g.bytes.isSome || g.ptrMetadata?.isSome then
              cur := (← ensureTyResolved? T prog clientOracle [] [] cur
                emptyEnv g.ty (frontierTyFuel frontierDepth) frontierDepth).1
            if let some pm := g.ptrMetadata? then
              cur := (← ensureConstResolved? T prog clientOracle [] [] cur
                emptyEnv pm (frontierTyFuel frontierDepth) frontierDepth).1
            for r in g.relocations do
              if !seenG.contains r.globalId then
                seenG := r.globalId :: seenG
                queueG := r.globalId :: queueG
      return cur
    | .Deref op ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env op frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Field root _ | .Downcast root _ _ =>
      ensurePlaceResolved? T prog clientOracle b env root frontierDepth
    | .Index root idx => do
      let b1 ← ensurePlaceResolved? T prog clientOracle b env root frontierDepth
      ensureValueResolved? T prog clientOracle b1 env idx frontierDepth
  termination_by structural p

  private def ensureValueListResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (frontierDepth : Nat := 3) : Except String PolyBundle :=
    match vs with
    | [] => return b
    | v :: rest => do
      let b1 ← ensureValueResolved? T prog clientOracle b env v frontierDepth
      ensureValueListResolved? T prog clientOracle b1 env rest frontierDepth
  termination_by structural vs

  private def ensureValueResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (frontierDepth : Nat := 3) : Except String PolyBundle :=
    match v with
    | .Constant c ty => do
      let b1 := (← ensureConstResolved? T prog clientOracle [] [] b env c (frontierTyFuel frontierDepth) frontierDepth).1
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Tuple elems ty => do
      let cur ← ensureValueListResolved? T prog clientOracle b env elems frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] cur env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Repeat val count ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env val frontierDepth
      let b2 := (← ensureConstResolved? T prog clientOracle [] [] b1 env count (frontierTyFuel frontierDepth) frontierDepth).1
      return (← ensureTyResolved? T prog clientOracle [] [] b2 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Union _ expr ty | .Variant _ _ expr ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env expr frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .GetDiscriminant p _ | .Load p =>
      ensurePlaceResolved? T prog clientOracle b env p frontierDepth
    | .AddrOf p ptrTy => do
      let b1 ← ensurePlaceResolved? T prog clientOracle b env p frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ptrTy (frontierTyFuel frontierDepth) frontierDepth).1
    | .UnOp op operand => do
      let b1 ← ensureValueResolved? T prog clientOracle b env operand frontierDepth
      match op with
      | .Cast (.Transmute ty) | .Cast (.RawPtrCast _ ty) | .GetUserMetadata ty | .ComputeSize ty | .ComputeAlign ty =>
        return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
      | _ => return b1
    | .BinOp op l r => do
      let b1 ← ensureValueResolved? T prog clientOracle b env l frontierDepth
      let b2 ← ensureValueResolved? T prog clientOracle b1 env r frontierDepth
      match op with
      | .ConstructWidePointer ty _ =>
        return (← ensureTyResolved? T prog clientOracle [] [] b2 env ty (frontierTyFuel frontierDepth) frontierDepth).1
      | _ => return b2
    | .SizeOf ty | .AlignOf ty => do
      return (← ensureTyResolved? T prog clientOracle [] [] b env ty (frontierTyFuel frontierDepth) frontierDepth).1
  termination_by structural v
end

private def resolveCalleeKey? (T : Type) [Target T] (b : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) : Except String (Option (Nat × MonoEnv)) := do
  return (← resolveCalleeTarget? T b env callee).map fun k => (k.funId, k.env)

mutual
  private def collectConstCallees (c : PolyConst) : List PolyCallee :=
    match c with
    | .FnPtr funId tArgs cArgs trArgs =>
      .Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs } ::
        collectConstListCallees cArgs
    | .TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
      .Trait tr mid tArgs cArgs trArgs selfTy? :: collectConstListCallees cArgs
    | .GlobalRef _ _ cArgs | .VTablePtr _ _ _ cArgs _ => collectConstListCallees cArgs
    | _ => []
  termination_by structural c

  private def collectConstListCallees (cs : List PolyConst) : List PolyCallee :=
    match cs with
    | [] => []
    | c :: rest => collectConstCallees c ++ collectConstListCallees rest
  termination_by structural cs
end

mutual
  private def collectConstVTables (c : PolyConst) : List PolyConst :=
    match c with
    | .VTablePtr _ _ _ cArgs _ => c :: collectConstListVTables cArgs
    | .TraitVTablePtr _ _ => [c]
    | .FnPtr _ _ cArgs _ | .TraitFnPtr _ _ _ cArgs _ _ | .GlobalRef _ _ cArgs =>
      collectConstListVTables cArgs
    | _ => []
  termination_by structural c

  private def collectConstListVTables (cs : List PolyConst) : List PolyConst :=
    match cs with
    | [] => []
    | c :: rest => collectConstVTables c ++ collectConstListVTables rest
  termination_by structural cs
end

mutual
  private def collectPlaceVTables (p : PolyPlaceExpr) : List PolyConst :=
    match p with
    | .Local _ => []
    | .Global _ _ cArgs => collectConstListVTables cArgs
    | .Deref op _ => collectValueVTables op
    | .Field root _ | .Downcast root _ _ => collectPlaceVTables root
    | .Index root idx => collectPlaceVTables root ++ collectValueVTables idx
  termination_by structural p

  private def collectValueListVTables (vs : List PolyValueExpr) : List PolyConst :=
    match vs with
    | [] => []
    | v :: rest => collectValueVTables v ++ collectValueListVTables rest
  termination_by structural vs

  private def collectValueVTables (v : PolyValueExpr) : List PolyConst :=
    match v with
    | .Constant c _ => collectConstVTables c
    | .Tuple elems _ => collectValueListVTables elems
    | .Repeat val count _ => collectValueVTables val ++ collectConstVTables count
    | .Union _ expr _ | .Variant _ _ expr _ => collectValueVTables expr
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => collectPlaceVTables p
    | .UnOp _ operand => collectValueVTables operand
    | .BinOp _ l r => collectValueVTables l ++ collectValueVTables r
    | .SizeOf _ | .AlignOf _ => []
  termination_by structural v
end

private def collectBlockVTables (blk : PolyBasicBlock) : List PolyConst :=
  let fromStmts := blk.statements.foldl (fun acc s =>
    match s with
    | .Assign d src => acc ++ collectPlaceVTables d ++ collectValueVTables src
    | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
      acc ++ collectPlaceVTables p
    | .StorageLive _ | .StorageDead _ => acc) []
  let fromArg (a : PolyArgumentExpr) : List PolyConst :=
    match a with
    | .ByValue v => collectValueVTables v
    | .InPlace p => collectPlaceVTables p
  let fromTerm := match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ => collectValueVTables val
    | .Intrinsic _ args ret _ =>
      args.foldl (fun acc a => acc ++ collectValueVTables a) [] ++ collectPlaceVTables ret
    | .Call _ _ args ret _ _ | .CallIndirect _ _ args ret _ _ =>
      args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceVTables ret
    | .Drop p _ _ _ _ _ packedSub? _ =>
      collectPlaceVTables p ++ (match packedSub? with | some (b, _, _) => collectPlaceVTables b | none => [])
    | _ => []
  fromStmts ++ fromTerm

private def ensureCalleeResolved? (T : Type) [Target T] (prog : Program)
    (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (frontierDepth : Nat := 3) : Except String PolyBundle := do
  let mut cur := b
  match callee with
  | .Fun fr =>
    for t in fr.typeArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t (frontierTyFuel frontierDepth) frontierDepth).1
    for c in fr.constArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c (frontierTyFuel frontierDepth) frontierDepth).1
    for tr in fr.traitRefs do cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env tr (frontierTyFuel frontierDepth) frontierDepth).1
  | .Trait trId methodId tArgs cArgs trArgs selfTy? =>
    cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env trId (frontierTyFuel frontierDepth) frontierDepth).1
    if let some sp := selfTy? then
      cur := (← ensureTyResolved? T prog clientOracle [] [] cur env sp (frontierTyFuel frontierDepth) frontierDepth).1
    for t in tArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t (frontierTyFuel frontierDepth) frontierDepth).1
    for c in cArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c (frontierTyFuel frontierDepth) frontierDepth).1
    for tr in trArgs do cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env tr (frontierTyFuel frontierDepth) frontierDepth).1
    match ← resolveTraitRef? T cur env trId with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findImpl? cur implId
      if let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId) then
        let rCallTys ← tArgs.mapM (resolvePoly? T cur env · true)
        let mCallConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let mCallTrs ← trArgs.mapM (resolveTraitRef? T cur env)
        let combinedEnv : MonoEnv := {
          tyArgs := implTys ++ rCallTys
          constArgs := implConsts ++ mCallConsts
          traitArgs := implTrs ++ mCallTrs
        }
        for t in methodFun.typeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur combinedEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        for c in methodFun.constArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur combinedEnv c (frontierTyFuel frontierDepth) frontierDepth).1
        for tr in methodFun.traitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur combinedEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
    | .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynNonSelfKey? =>
      let td ← findTraitDecl? cur tid
      if let some (some msig) := td.methodSigs[methodId]? then
        let rCallTys ← tArgs.mapM (resolvePoly? T cur env · true)
        let mCallConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let mCallTrs ← trArgs.mapM (resolveTraitRef? T cur env)
        let dynSelfTys :=
          if dynTys.isEmpty then
            let tn : TraitName := ⟨mkName tid⟩
            [{
              ty := .TraitObject tn
              pointee := {
                layout := .TraitObject tn
                inhabited := true
                unsafe_cells := .TraitObject
                freeze := td.impliedFreeze
                unpin := td.impliedUnpin
              }
              dynAssocs := dynAssocs
              dynAssocDestructs := dynAssocDestructs
              dynAssocTraitArgs := dynArgKeys
              nominalKey := .dynTrait tid td.impliedFreeze td.impliedUnpin td.impliedUnpin td.impliedUnpin [] dynAssocs dynArgKeys
            }]
          else dynTys
        let dynSelfTr := .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynNonSelfKey?
        let dynEnv : MonoEnv := {
          tyArgs := dynSelfTys ++ rCallTys
          constArgs := dynConsts ++ mCallConsts
          traitArgs := mCallTrs
          selfTraitRef? := some dynSelfTr
        }
        for t in msig.inputs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur dynEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        cur := (← ensureTyResolved? T prog clientOracle [] [] cur dynEnv msig.output (frontierTyFuel frontierDepth) frontierDepth).1
        if td.langItem != some "Destruct" || methodId != 0 then
          if let (some dyn0, some msigRecvId) := (dynSelfTys[0]?, msig.inputs[0]?) then
            if let .TraitObject tn := dyn0.pointee.layout then
              if tn != ⟨mkName tid⟩ || !dynSuperPath.isEmpty then
                if let some vtd := cur.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) then
                  let cidPath? :=
                    if !dynSuperPath.isEmpty then
                      (resolveSuperTraitSlotPathByCids? cur vtd.id dynSuperPath tid).map fun _ => dynSuperPath
                    else
                      (findSuperTraitPaths? cur vtd.id tid).map Prod.snd
                  if let some cidPath := cidPath? then
                    let superDynEnv := buildSuperDynEnvForMethod? tid cidPath td dynSelfTys dynConsts
                      dynAssocs dynAssocDestructs dynArgKeys dynNonSelfKey?
                      rCallTys mCallConsts mCallTrs
                    cur := (← ensureTyResolved? T prog clientOracle [] [] cur superDynEnv msigRecvId (frontierTyFuel frontierDepth) frontierDepth).1
    | _ => pure ()
  | .TraitConstInit trId cid =>
    cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env trId (frontierTyFuel frontierDepth) frontierDepth).1
    match ← resolveTraitRef? T cur env trId with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findImpl? cur implId
      if let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid) then
        let implEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
        for t in gref.typeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur implEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        for c in gref.constArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur implEnv c (frontierTyFuel frontierDepth) frontierDepth).1
        for tr in gref.traitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur implEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
        if let some g := cur.globals.find? (·.id == gref.declId) then
          if g.initFun?.isSome then
            let gTys ← gref.typeArgs.mapM (resolvePoly? T cur implEnv · true)
            let gConsts ← gref.constArgs.mapM (resolveConstInt? T cur implEnv)
            let gTrs ← gref.traitRefs.mapM (resolveTraitRef? T cur implEnv)
            let gEnv : MonoEnv := { tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs }
            for t in g.initTypeArgs do
              cur := (← ensureTyResolved? T prog clientOracle [] [] cur gEnv t (frontierTyFuel frontierDepth) frontierDepth).1
            for c in g.initConstArgs do
              cur := (← ensureConstResolved? T prog clientOracle [] [] cur gEnv c (frontierTyFuel frontierDepth) frontierDepth).1
            for tr in g.initTraitRefs do
              cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur gEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
          else if g.bytes.isSome then
            cur := (← ensureGlobalClosureResolved? T prog clientOracle [] [] cur g.id (frontierTyFuel frontierDepth) frontierDepth).1
    | _ => pure ()
  | .StaticInitAddr gid =>
    if let some g := cur.globals.find? (·.id == gid) then
      let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
      cur := (← ensureTyResolved? T prog clientOracle [] [] cur emptyEnv g.ty (frontierTyFuel frontierDepth) frontierDepth).1
      if g.initFun?.isSome then
        for t in g.initTypeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur emptyEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        for c in g.initConstArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur emptyEnv c (frontierTyFuel frontierDepth) frontierDepth).1
        for tr in g.initTraitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur emptyEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
  return cur

mutual
  private def collectPlaceCallees (p : PolyPlaceExpr) : List PolyCallee :=
    match p with
    | .Local _ => []
    | .Global _ _ cArgs => collectConstListCallees cArgs
    | .Deref op _ => collectValueCallees op
    | .Field root _ | .Downcast root _ _ => collectPlaceCallees root
    | .Index root idx => collectPlaceCallees root ++ collectValueCallees idx
  termination_by structural p

  private def collectValueListCallees (vs : List PolyValueExpr) : List PolyCallee :=
    match vs with
    | [] => []
    | v :: rest => collectValueCallees v ++ collectValueListCallees rest
  termination_by structural vs

  private def collectValueCallees (v : PolyValueExpr) : List PolyCallee :=
    match v with
    | .Constant c _ => collectConstCallees c
    | .Tuple elems _ => collectValueListCallees elems
    | .Repeat val count _ => collectValueCallees val ++ collectConstCallees count
    | .Union _ expr _ | .Variant _ _ expr _ => collectValueCallees expr
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => collectPlaceCallees p
    | .UnOp _ operand => collectValueCallees operand
    | .BinOp _ l r => collectValueCallees l ++ collectValueCallees r
    | .SizeOf _ | .AlignOf _ => []
  termination_by structural v
end

private def collectBlockCallees (blk : PolyBasicBlock) : List PolyCallee :=
  let fromStmts := blk.statements.foldl (fun acc s =>
    match s with
    | .Assign d src => acc ++ collectPlaceCallees d ++ collectValueCallees src
    | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
      acc ++ collectPlaceCallees p
    | .StorageLive _ | .StorageDead _ => acc) []
  let fromArg (a : PolyArgumentExpr) : List PolyCallee :=
    match a with
    | .ByValue v => collectValueCallees v
    | .InPlace p => collectPlaceCallees p
  let fromTerm := match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ => collectValueCallees val
    | .Intrinsic _ args ret _ =>
      args.foldl (fun acc a => acc ++ collectValueCallees a) [] ++ collectPlaceCallees ret
    | .Call callee _ args ret _ _ =>
      callee :: (args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceCallees ret)
    | .CallIndirect fnVal _ args ret _ _ =>
      collectValueCallees fnVal ++
        args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceCallees ret
    | .Drop p _ callee _ _ _ packedSub? _ =>
      callee :: (collectPlaceCallees p ++ (match packedSub? with | some (b, _, _) => collectPlaceCallees b | none => []))
    | _ => []
  fromStmts ++ fromTerm

mutual
  private def collectConstGlobals (c : PolyConst) : List Nat :=
    match c with
    | .GlobalRef declId _ cArgs => declId :: collectConstListGlobals cArgs
    | .FnPtr _ _ cArgs _ | .TraitFnPtr _ _ _ cArgs _ _ | .VTablePtr _ _ _ cArgs _ =>
      collectConstListGlobals cArgs
    | _ => []
  termination_by structural c

  private def collectConstListGlobals (cs : List PolyConst) : List Nat :=
    match cs with
    | [] => []
    | c :: rest => collectConstGlobals c ++ collectConstListGlobals rest
  termination_by structural cs
end

mutual
  private def collectPlaceGlobals (p : PolyPlaceExpr) : List Nat :=
    match p with
    | .Local _ => []
    | .Global declId _ cArgs => declId :: collectConstListGlobals cArgs
    | .Deref op _ => collectValueGlobals op
    | .Field root _ | .Downcast root _ _ => collectPlaceGlobals root
    | .Index root idx => collectPlaceGlobals root ++ collectValueGlobals idx
  termination_by structural p

  private def collectValueListGlobals (vs : List PolyValueExpr) : List Nat :=
    match vs with
    | [] => []
    | v :: rest => collectValueGlobals v ++ collectValueListGlobals rest
  termination_by structural vs

  private def collectValueGlobals (v : PolyValueExpr) : List Nat :=
    match v with
    | .Constant c _ => collectConstGlobals c
    | .SizeOf _ | .AlignOf _ => []
    | .Tuple elems _ => collectValueListGlobals elems
    | .Repeat val count _ => collectValueGlobals val ++ collectConstGlobals count
    | .Union _ val _ | .Variant _ _ val _ | .UnOp _ val => collectValueGlobals val
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => collectPlaceGlobals p
    | .BinOp _ l r => collectValueGlobals l ++ collectValueGlobals r
  termination_by structural v
end

private def collectBlockGlobals (blk : PolyBasicBlock) : List Nat :=
  let fromStmts := blk.statements.foldl (fun acc s =>
    match s with
    | .Assign d src => acc ++ collectPlaceGlobals d ++ collectValueGlobals src
    | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
      acc ++ collectPlaceGlobals p
    | .StorageLive _ | .StorageDead _ => acc) []
  let fromArg (a : PolyArgumentExpr) : List Nat :=
    match a with
    | .ByValue v => collectValueGlobals v
    | .InPlace p => collectPlaceGlobals p
  let fromTerm := match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ => collectValueGlobals val
    | .Intrinsic _ args ret _ =>
      args.foldl (fun acc a => acc ++ collectValueGlobals a) [] ++ collectPlaceGlobals ret
    | .Call _ _ args ret _ _ =>
      args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceGlobals ret
    | .CallIndirect fnVal _ args ret _ _ =>
      collectValueGlobals fnVal ++ args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceGlobals ret
    | .Drop p _ _ _ _ _ packedSub? _ =>
      collectPlaceGlobals p ++ (match packedSub? with | some (b, _, _) => collectPlaceGlobals b | none => [])
    | _ => []
  fromStmts ++ fromTerm

private def ensureNonPoArgNominalConeDeps? (T : Type) [Target T] (prog : Program)
    (clientOracle : LayoutOracle) (cur : PolyBundle) (nk : NominalTyKey) (ty? : Option Ty)
    (fuel : Nat := 32) (frontierDepth : Nat := 12) : Except String PolyBundle := do
  match fuel with
  | 0 => return cur
  | fuel' + 1 =>
    match nk, ty? with
    | .ref _ ptNk, some (.Ptr (.Ref _ ipi)) =>
      ensureNominalKeyConeDeps? T prog clientOracle cur ptNk (some ipi)
    | .ref _ ptNk, _ =>
      ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none
    | .box ptNk allocNk?, some (.Ptr (.Box ipi)) =>
      let cur1 ← ensureNominalKeyConeDeps? T prog clientOracle cur ptNk (some ipi)
      match allocNk? with
      | some aNk => ensureNominalKeyConeDeps? T prog clientOracle cur1 aNk none
      | none => return cur1
    | .box ptNk allocNk?, _ =>
      let cur1 ← ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none
      match allocNk? with
      | some aNk => ensureNominalKeyConeDeps? T prog clientOracle cur1 aNk none
      | none => return cur1
    | .rawPtr _ ptNk, _ | .nonNull ptNk, _ | .dynMetadata ptNk, _ | .ptrMetadata ptNk, _ =>
      ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none
    | .pattern baseNk _, some (.PatternedPrim bt _) =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur baseNk (some bt) fuel' frontierDepth
    | .pattern baseNk none, _ =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur baseNk ty? fuel' frontierDepth
    | .array elemNk _, some (.Array ety _) =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk (some ety) fuel' frontierDepth
    | .array elemNk _, _ =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk none fuel' frontierDepth
    | .slice elemNk, some (.Slice ety) =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk (some ety) fuel' frontierDepth
    | .slice elemNk, _ =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk none fuel' frontierDepth
    | .adt dId subNoms subConsts, tyOpt =>
      match cur.adts.find? (·.id == dId) with
      | some subAdt =>
        if subAdt.isTuple then
          match tyOpt with
          | some (.Tuple sfs _ u?) =>
            let fTys := sfs.map Prod.snd ++ u?.toList
            let mut b := cur
            for (snk, fty) in subNoms.zip fTys do
              b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk (some fty) fuel' frontierDepth
            return b
          | _ =>
            let mut b := cur
            for snk in subNoms do
              b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk none fuel' frontierDepth
            return b
        else if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
          return cur
        else if subAdt.isBox || subAdt.isUnsafeCell || subAdt.isUnsafePinned then
          let mut b := cur
          for snk in subNoms do
            b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk none fuel' frontierDepth
          return b
        else
          let mut b := cur
          for (snk, sIdx) in subNoms.zipIdx do
            if !adtUsesTypeVarByValue b subAdt sIdx then
              b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none
            else
              b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk none fuel' frontierDepth
          let hasNonPo := b.oracle.entries.any fun e =>
            !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
            e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts
          if !hasNonPo then
            if tyOpt.isSome then
              b ← ensureNominalKeyConeDeps? T prog clientOracle b nk none 32 [] false tyOpt
            let hasNonPo' := b.oracle.entries.any fun e =>
              !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
              e.declId == dId && e.typeArgKeys == subNoms && e.constArgs == subConsts
            if !hasNonPo' then
              if let some (rootId, ptsNew, trsNew, tArgsNew) :=
                  internNomKey? T b nk b.polyTypes b.traitRefs [] 48 then
                let tmpB : PolyBundle := { b with polyTypes := ptsNew, traitRefs := trsNew }
                let tmpEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := tArgsNew }
                let (tmpBOut, _, _) ← ensureTyResolved? T prog clientOracle [] [] tmpB tmpEnv rootId 256 frontierDepth false
                return { b with oracle := tmpBOut.oracle, hasPointeeOnly := tmpBOut.hasPointeeOnly, polyTypes := tmpBOut.polyTypes, traitRefs := tmpBOut.traitRefs }
          return b
      | none => return cur
    | _, _ => return cur

/-- Synthesize missing ADT dependency entries needed to check `entry`'s fields
    (Tier 2 deterministic repr + Tier 3 canonical `HasRepr`-valid `repr(Rust)`).
    Never overwrites existing `rustc` entries; every synthesized entry is verified by
    `checkAdtHasRepr`. Returns `(updatedBundle, numSynthesized)`. -/
@[nospecialize] def completeMissingDepsForEntry? (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (entry : OracleEntry)
    (clientOracle : LayoutOracle := { entries := [] })
    (frontierDepth : Nat := 3) :
    Except String (PolyBundle × Nat) := do
  let adt ← findAdtDecl? bundle entry.declId
  if adt.isBox then
    return (bundle, 0)
  let mut preB := bundle
  if let .ok initEnv := buildEntryEnv? T preB entry then
    for rtr in initEnv.traitArgs do
      match rtr with
      | .Impl implId iTys iConsts iTrs =>
        if let .ok timpl := findImpl? preB implId then
          let implEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
          for implP in timpl.implTypeArgs do
            match ensurePointeeResolved? T prog clientOracle [] [] preB implEnv implP 64 frontierDepth with
            | .ok (b', _) => preB := b'
            | .error _ => pure ()
      | _ => pure ()
  let beforeLen := bundle.oracle.entries.length
  if entry.pointeeOnly then
    let mut cur' := preB
    for (nk, idx) in entry.typeArgKeys.zipIdx do
      let usedByVal := adtUsesTypeVarByValue cur' adt idx (includeZeroArray := true)
      if usedByVal then
        match nk with
        | .ref _ _ | .box _ _ =>
          cur' ← ensureNonPoArgNominalConeDeps? T prog clientOracle cur' nk none 32 frontierDepth
        | _ =>
          cur' ← ensureNominalKeyConeDeps? T prog clientOracle cur' nk none 32 [] false none
    let env ← buildEntryEnv? T cur' entry
    cur' ← ensureAdtFieldConeDeps? T prog clientOracle cur' adt env
    return (cur', cur'.oracle.entries.length - beforeLen)
  let mut cur' := preB
  for (nk, idx) in entry.typeArgKeys.zipIdx do
    if !adtUsesTypeVarByValue cur' adt idx then
      cur' ← ensureNominalKeyConeDeps? T prog clientOracle cur' nk none 32 [] false none
    else
      cur' ← ensureNonPoArgNominalConeDeps? T prog clientOracle cur' nk none 32 frontierDepth
  let env ← buildEntryEnv? T cur' entry
  let entryKey : AdtKey := (entry.declId, entry.typeArgKeys, entry.constArgs, entry.traitArgKeys)
  let (cur'', _) ← ensureAdtFieldsResolved? T prog clientOracle [] [entryKey] cur' adt env 256 none frontierDepth
  return (cur'', cur''.oracle.entries.length - beforeLen)

def oracleEntryEq (a b : OracleEntry) : Bool :=
  a.declId == b.declId &&
  a.typeArgKeys == b.typeArgKeys &&
  a.constArgs == b.constArgs &&
  normTraitArgKeys a.traitArgKeys == normTraitArgKeys b.traitArgKeys &&
  a.monoTy == b.monoTy &&
  a.pointeeInfo == b.pointeeInfo &&
  a.pointeeOnly == b.pointeeOnly &&
  a.pointeeFieldOffsets? == b.pointeeFieldOffsets? &&
  a.rawUnpin? == b.rawUnpin? &&
  a.rawUnsafeUnpin? == b.rawUnsafeUnpin? &&
  a.freezeExact? == b.freezeExact? &&
  a.unpinExact? == b.unpinExact? &&
  a.unsafeUnpinExact? == b.unsafeUnpinExact? &&
  a.markerTraitsExact == b.markerTraitsExact &&
  a.isCycleStub == b.isCycleStub &&
  a.isCycleScratch == b.isCycleScratch

def oracleEntriesEq (xs ys : List OracleEntry) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun (a, b) => oracleEntryEq a b)

private def isMissingDepOracleErr (msg : String) : Bool :=
  msg.startsWith "LayoutOracle missing entry for Adt " ||
  (msg.splitOn "missing expected").length > 1 ||
  (msg.splitOn "missing matching witness").length > 1 ||
  (msg.splitOn "not in expected []").length > 1

@[nospecialize] def completeOracleEntries? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) :
    Except String PolyBundle := do
  if bundle.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeOracleEntries?: input bundle contains temporary cycle stub or scratch oracle entry"
  checkNoConflictingOracleEntries bundle.oracle.entries
  let rec checkNoExactDups : List OracleEntry → Except String Unit
    | [] => .ok ()
    | e :: rest => do
      if rest.any (fun other =>
          e.matchesKey other.declId other.typeArgKeys other.constArgs other.traitArgKeys) then
        throw s!"duplicate oracle entry for `{e.name}` (#{e.declId})"
      checkNoExactDups rest
  checkNoExactDups bundle.oracle.entries
  let stubProg := traitsStubProgram bundle
  let mut cur := { bundle with hasPointeeOnly := bundle.oracle.entries.any (·.pointeeOnly) }
  for _pass in [0:2] do
    let mut progressed := false
    let snap := cur.oracle.entries
    for e in snap do
      match checkOracleEntryHasRepr T stubProg cur e with
      | .ok () => pure ()
      | .error msg =>
        if isMissingDepOracleErr msg then
          let prevEntries := cur.oracle.entries
          let (cur', _) ← completeMissingDepsForEntry? T stubProg cur e clientOracle
          cur := cur'
          if !oracleEntriesEq cur.oracle.entries prevEntries then
            progressed := true
        else
          pure ()
    if !progressed then break
  if cur.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeOracleEntries? internal error: leaked cycle stub/scratch oracle entry"
  cur := { cur with hasPointeeOnly := cur.oracle.entries.any (·.pointeeOnly) }
  verifyFixedOracle T cur
  return cur

private def tryEnsureBundle (b : PolyBundle) (act : Except String PolyBundle) : PolyBundle :=
  match act with
  | .ok b' => b'
  | .error _ => b

private def tryEnsureBundle1 {α : Type} (b : PolyBundle) (act : Except String (PolyBundle × α × Bool)) : PolyBundle :=
  match act with
  | .ok (b', _, _) => b'
  | .error _ => b

private def tryEnsureBundle2 (b : PolyBundle) (act : Except String (PolyBundle × Bool)) : PolyBundle :=
  match act with
  | .ok (b', _) => b'
  | .error _ => b

private abbrev SynthFrontierKey := Nat × List NominalTyKey × List Int × List (Option TraitArgKey)

private def collectNewSynthFrontiers (cur : PolyBundle) (initKeys acc : List SynthFrontierKey) :
    List SynthFrontierKey :=
  cur.oracle.entries.foldl (fun a e =>
    if e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch then
      let k : SynthFrontierKey := (e.declId, e.typeArgKeys, e.constArgs, normTraitArgKeys e.traitArgKeys)
      if !initKeys.contains k && !a.contains k then k :: a else a
    else a) acc

private def ensureSpecialOpResolved? (T : Type) [Target T] (traitsProg : Program)
    (clientOracle : LayoutOracle) (bundle : PolyBundle) (pfun : PolyFunction)
    (env : MonoEnv) (frontierDepth : Nat := 3) :
    PolyBundle × List (Nat × MonoEnv) := Id.run do
  let some sop := pfun.specialOp?
    | return (bundle, [])
  let mut cur := bundle
  let mut outKeys : List (Nat × MonoEnv) := []
  if sop.startsWith "std::thread::spawn:" then
    let fnOnceIdx? := ((sop.drop "std::thread::spawn:".length).toString.splitOn ":")[0]?.bind String.toNat?
    if let some fnOnceIdx := fnOnceIdx? then
      if let some (.Impl implId implTys implConsts implTrs) := env.traitArgs[fnOnceIdx]? then
        if let .ok timpl := findImpl? cur implId then
          if let some (_, methodFun) := timpl.methods.find? (·.1 == 0) then
            let combinedEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
            for t in methodFun.typeArgs do
              cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur combinedEnv t (frontierTyFuel frontierDepth) frontierDepth)
            for c in methodFun.constArgs do
              cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur combinedEnv c (frontierTyFuel frontierDepth) frontierDepth)
            for tr in methodFun.traitRefs do
              cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur combinedEnv tr (frontierTyFuel frontierDepth) frontierDepth)
            if let .ok fTys := methodFun.typeArgs.mapM (resolvePoly? T cur combinedEnv · true) then
              if let .ok fConsts := methodFun.constArgs.mapM (resolveConstInt? T cur combinedEnv) then
                if let .ok fTrs := methodFun.traitRefs.mapM (resolveTraitRef? T cur combinedEnv) then
                  let callOnceEnv : MonoEnv := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs }
                  outKeys := (methodFun.funId, callOnceEnv) :: outKeys
  else if sop.startsWith "needs_drop:" then
    let dIdx? := (sop.drop "needs_drop:".length).toString.toNat?
    if let some dIdx := dIdx? then
      if let some (.Impl implId implTys implConsts implTrs) := env.traitArgs[dIdx]? then
        let mut dQueue : Array (Nat × List ResolvedTy × List Int × List ResolvedTraitRef) :=
          #[(implId, implTys, implConsts, implTrs)]
        let mut dHead : Nat := 0
        let mut seenImpls : List (Nat × MonoEnv) := []
        for _ in [0:32] do
          if hq : dHead < dQueue.size then
            let (curImplId, curTys, curConsts, curTrs) := dQueue[dHead]
            dHead := dHead + 1
            let implEnv : MonoEnv := { tyArgs := curTys, constArgs := curConsts, traitArgs := curTrs }
            if seenImpls.any (· == (curImplId, implEnv)) then
              continue
            seenImpls := (curImplId, implEnv) :: seenImpls
            if let .ok timpl := findImpl? cur curImplId then
              for p in timpl.implTypeArgs do
                cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur implEnv p (frontierTyFuel frontierDepth) frontierDepth)
              let mut visitedBody := false
              if let some (_, methodFun) := timpl.methods.head? then
                if (findFun? cur methodFun.funId).toOption.map (·.specialOp?.isNone) == some true then
                  visitedBody := true
                  for t in methodFun.typeArgs do
                    cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur implEnv t (frontierTyFuel frontierDepth) frontierDepth)
                  for c in methodFun.constArgs do
                    cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur implEnv c (frontierTyFuel frontierDepth) frontierDepth)
                  for tr in methodFun.traitRefs do
                    cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur implEnv tr (frontierTyFuel frontierDepth) frontierDepth)
                  if let .ok fTys := methodFun.typeArgs.mapM (resolvePoly? T cur implEnv · true) then
                    if let .ok fConsts := methodFun.constArgs.mapM (resolveConstInt? T cur implEnv) then
                      if let .ok fTrs := methodFun.traitRefs.mapM (resolveTraitRef? T cur implEnv) then
                        let fEnv : MonoEnv := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs }
                        outKeys := (methodFun.funId, fEnv) :: outKeys
              let isArrOrSlice := match timpl.implTypeArgs[0]? with
                | some p0 => match cur.polyTypes[p0]? with
                  | some (.Array _ countPoly) =>
                    (resolveConstInt? T cur implEnv countPoly).toOption != some 0
                  | some (.Slice _) => true
                  | _ => false
                | none => false
              if !visitedBody || isArrOrSlice then
                for subTr in curTrs do
                  if let .Impl subId subTys subConsts subTrs := subTr then
                    dQueue := dQueue.push (subId, subTys, subConsts, subTrs)
          else
            break
  return (cur, outKeys)

private def ensureSingleFunOracleWithFrontiers? (T : Type) [Target T] (traitsProg : Program)
    (clientOracle : LayoutOracle) (bundle : PolyBundle) (pfun : PolyFunction)
    (env : MonoEnv) (initFronts accFronts : List SynthFrontierKey := [])
    (frontierDepth : Nat := 3) : PolyBundle × List SynthFrontierKey := Id.run do
  let mut cur := bundle
  let mut fronts := collectNewSynthFrontiers cur initFronts accFronts
  let (curSop, _) := ensureSpecialOpResolved? T traitsProg clientOracle cur pfun env frontierDepth
  cur := curSop
  fronts := collectNewSynthFrontiers cur initFronts fronts
  for (_, pty) in pfun.locals do
    cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur env pty (frontierTyFuel frontierDepth) frontierDepth)
    fronts := collectNewSynthFrontiers cur initFronts fronts
  for (_, blk) in pfun.blocks do
    for s in blk.statements do
      match s with
      | .Assign d src =>
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env d frontierDepth)
        cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env src frontierDepth)
      | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      | .StorageLive _ | .StorageDead _ => pure ()
      fronts := collectNewSynthFrontiers cur initFronts fronts
    match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ =>
      cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env val frontierDepth)
    | .Intrinsic _ args ret _ =>
      for a in args do cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env a frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret frontierDepth)
    | .Call callee _ args ret _ _ =>
      cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee frontierDepth)
      for a in args do
        match a with
        | .ByValue v => cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env v frontierDepth)
        | .InPlace p => cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret frontierDepth)
    | .CallIndirect fnVal _ args ret _ _ =>
      cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env fnVal frontierDepth)
      for a in args do
        match a with
        | .ByValue v => cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env v frontierDepth)
        | .InPlace p => cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret frontierDepth)
    | .Drop p ty callee _ _ _ packedSub? _ =>
      cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur env ty (frontierTyFuel frontierDepth) frontierDepth)
      cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      if let some (b, _, _) := packedSub? then
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env b frontierDepth)
    | _ => pure ()
    for vtConst in collectBlockVTables blk do
      cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur env vtConst (frontierTyFuel frontierDepth) frontierDepth)
    fronts := collectNewSynthFrontiers cur initFronts fronts
  return (cur, fronts)

private def ensureSingleFunOracle? (T : Type) [Target T] (traitsProg : Program)
    (clientOracle : LayoutOracle) (bundle : PolyBundle) (pfun : PolyFunction)
    (env : MonoEnv) (frontierDepth : Nat := 3) : PolyBundle :=
  (ensureSingleFunOracleWithFrontiers? T traitsProg clientOracle bundle pfun env [] [] frontierDepth).1

/-- On-demand layout synthesis for a single polymorphic function + concrete `MonoEnv` (`MonoKey`). -/
def completeFunKeyOracle? (T : Type) [Target T] (bundle : PolyBundle) (key : MonoKey)
    (clientOracle : LayoutOracle := { entries := [] }) : PolyBundle :=
  match bundle.functions.find? (·.id == key.funId) with
  | some pfun =>
    let traitsProg := traitsStubProgram bundle
    let cur' := ensureSingleFunOracle? T traitsProg clientOracle bundle pfun key.env
    if cur'.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
      bundle
    else
      { cur' with hasPointeeOnly := cur'.oracle.entries.any (·.pointeeOnly) }
  | none => bundle

private def sameFrontierInstKey (a b : OracleEntry) : Bool :=
  a.matchesKey b.declId b.typeArgKeys b.constArgs b.traitArgKeys

private def runCompleteBundlePass? (T : Type) [Target T] (bundle : PolyBundle)
    (traitsProg : Program) (clientOracle : LayoutOracle) (fuel : Nat)
    (bestEffort : Bool) (frontierDepth : Nat) :
    Except String (PolyBundle × Bool) := do
  let some mainId := bundle.startFn
    | return (bundle, false)
  let funMap : Std.HashMap Nat PolyFunction :=
    bundle.functions.foldl (fun m f => m.insert f.id f) {}
  let vtMap : Std.HashMap Nat PolyVTableDecl :=
    bundle.vtables.foldl (fun m vt => m.insert vt.id vt) {}
  let globalMap : Std.HashMap Nat PolyGlobalDecl :=
    bundle.globals.foldl (fun m g => m.insert g.id g) {}
  let initFrontierEntries : List OracleEntry := bundle.oracle.entries.filter fun e =>
    e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
    !bundle.oracle.entries.any (fun c =>
      !c.pointeeOnly && !c.isCycleStub && !c.isCycleScratch &&
      sameFrontierInstKey c e)
  let initFrontierKeys : List SynthFrontierKey := initFrontierEntries.map fun e =>
    (e.declId, e.typeArgKeys, e.constArgs, normTraitArgKeys e.traitArgKeys)
  let mut seenSynthFrontiers : List SynthFrontierKey := []
  let initEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let mut worklist : Array (Nat × MonoEnv) := #[(mainId, initEnv)]
  let mut head : Nat := 0
  let mut visitedByFun : Std.HashMap Nat (List MonoEnv) := ({} : Std.HashMap Nat (List MonoEnv)).insert mainId [initEnv]
  let mut visitedVTables : Std.HashMap Nat (List MonoEnv) := {}
  let mut visitedSynthVTables : Std.HashMap Nat (List MonoEnv) := {}
  let mut visitedGlobals : Std.HashMap Nat Unit := {}
  let mut cur := bundle
  for _ in [0:fuel] do
    if h : head < worklist.size then
      let (fid, env) := worklist[head]
      head := head + 1
      let some pfun := funMap.get? fid
        | continue
      let (curF, frontsF) :=
        ensureSingleFunOracleWithFrontiers? T traitsProg clientOracle cur pfun env initFrontierKeys seenSynthFrontiers frontierDepth
      cur := curF
      seenSynthFrontiers := frontsF
      let (curSop, sopCallees) := ensureSpecialOpResolved? T traitsProg clientOracle cur pfun env frontierDepth
      cur := curSop
      seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
      for nextKey in sopCallees do
        let seen := visitedByFun.getD nextKey.1 []
        if !seen.any (· == nextKey.2) then
          visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
          worklist := worklist.push nextKey
      for (_, blk) in pfun.blocks do
        let mut ptrMetaCallees : List PolyCallee := []
        let mut ptrMetaVTables : List PolyConst := []
        let mut gQueue : List Nat := []
        for gid in collectBlockGlobals blk do
          if !visitedGlobals.contains gid then
            visitedGlobals := visitedGlobals.insert gid ()
            gQueue := gid :: gQueue
        for _ in [0:cur.globals.size + gQueue.length + 1] do
          match gQueue with
          | [] => break
          | gid :: rest =>
            gQueue := rest
            if let some g := globalMap.get? gid then
              if let some pm := g.ptrMetadata? then
                cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur initEnv pm (frontierTyFuel frontierDepth) frontierDepth)
                seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                ptrMetaCallees := ptrMetaCallees ++ collectConstCallees pm
                ptrMetaVTables := ptrMetaVTables ++ collectConstVTables pm
              for r in g.relocations do
                if !visitedGlobals.contains r.globalId then
                  visitedGlobals := visitedGlobals.insert r.globalId ()
                  gQueue := r.globalId :: gQueue
        let calleePairs : List (MonoEnv × PolyCallee) :=
          (collectBlockCallees blk).map (env, ·) ++ ptrMetaCallees.map (initEnv, ·)
        for (cEnv, callee) in calleePairs do
          cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur cEnv callee frontierDepth)
          seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
          if let .ok (some nextKey) := resolveCalleeKey? T cur cEnv callee then
            let seen := visitedByFun.getD nextKey.1 []
            if !seen.any (· == nextKey.2) then
              visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
              worklist := worklist.push nextKey
        let vtPairs : List (MonoEnv × PolyConst) :=
          (collectBlockVTables blk).map (env, ·) ++ ptrMetaVTables.map (initEnv, ·)
        for (vtSrcEnv, vtConst) in vtPairs do
          cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur vtSrcEnv vtConst (frontierTyFuel frontierDepth) frontierDepth)
          seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
          let mut vtQueue : Array (Nat × MonoEnv) := #[]
          let mut vtHead : Nat := 0
          let mut synthVtQueue : Array (Nat × MonoEnv) := #[]
          let mut synthVtHead : Nat := 0
          let vtTarget? : Option (Nat × MonoEnv) := match vtConst with
            | .VTablePtr globalId _ tArgs cArgs trArgs =>
              match tArgs.mapM (resolvePoly? T cur vtSrcEnv · true), cArgs.mapM (resolveConstInt? T cur vtSrcEnv),
                  trArgs.mapM (resolveTraitRef? T cur vtSrcEnv) with
              | .ok rTys, .ok mConsts, .ok rTrs =>
                some (globalId, { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs })
              | _, _, _ => none
            | .TraitVTablePtr trId _ =>
              match resolveTraitRef? T cur vtSrcEnv trId with
              | .ok (.Impl implId implTys implConsts implTrs) =>
                match findImpl? cur implId with
                | .ok timpl =>
                  let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  match timpl.vtableGlobalId with
                  | some vtGid => some (vtGid, vtEnv)
                  | none => none
                | .error _ => none
              | _ => none
            | _ => none
          if let .TraitVTablePtr trId _ := vtConst then
            if let .ok (.Impl implId implTys implConsts implTrs) := resolveTraitRef? T cur vtSrcEnv trId then
              if let .ok timpl := findImpl? cur implId then
                if timpl.vtableGlobalId.isNone then
                  let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  let seenSynth := visitedSynthVTables.getD implId []
                  if !seenSynth.any (· == vtEnv) then
                    visitedSynthVTables := visitedSynthVTables.insert implId (vtEnv :: seenSynth)
                    synthVtQueue := synthVtQueue.push (implId, vtEnv)
          if let some vtKey := vtTarget? then
            let seenVt := visitedVTables.getD vtKey.1 []
            if !seenVt.any (· == vtKey.2) then
              visitedVTables := visitedVTables.insert vtKey.1 (vtKey.2 :: seenVt)
              vtQueue := vtQueue.push vtKey
          for _ in [0:128] do
            if vtHead >= vtQueue.size && synthVtHead >= synthVtQueue.size then
              break
            if hvt : vtHead < vtQueue.size then
              let (vtGid, vtEnv) := vtQueue[vtHead]
              vtHead := vtHead + 1
              if let some vt := vtMap.get? vtGid then
                cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv vt.selfTy (frontierTyFuel frontierDepth) frontierDepth)
                seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                for (_, mFun) in vt.methods do
                  cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur vtEnv (.Fun mFun) frontierDepth)
                  seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                  if let .ok (some nextKey) := resolveCalleeKey? T cur vtEnv (.Fun mFun) then
                    let seen := visitedByFun.getD nextKey.1 []
                    if !seen.any (· == nextKey.2) then
                      visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                      worklist := worklist.push nextKey
                let vtTimpl? := cur.traitImpls.find? fun ti =>
                  ti.vtableGlobalId == some vtGid &&
                  ti.numTypeVars == vt.numTypeVars &&
                  ti.numConstVars == vt.numConstVars &&
                  ti.numTraitClauses == vt.numTraitClauses
                if let some vtTimpl := vtTimpl? then
                  if let some td := cur.traits.find? (·.id == vt.traitId) then
                    if let some dIdx := td.selfDestructClauseIdx? then
                      if let some dTrId := vtTimpl.impliedTraitRefs[dIdx]? then
                        cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv dTrId (frontierTyFuel frontierDepth) frontierDepth)
                        seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                        if let .ok (.Impl dImplId dTys dConsts dTrs) := resolveTraitRef? T cur vtEnv dTrId then
                          if let .ok dImpl := findImpl? cur dImplId then
                            if let some (_, dropFun) := dImpl.methods.find? (·.1 == 0) then
                              let dEnv : MonoEnv := { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }
                              cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur dEnv (.Fun dropFun) frontierDepth)
                              seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                              if let .ok (some nextKey) := resolveCalleeKey? T cur dEnv (.Fun dropFun) then
                                let seen := visitedByFun.getD nextKey.1 []
                                if !seen.any (· == nextKey.2) then
                                  visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                                  worklist := worklist.push nextKey
                for ss in vt.superSlots do
                  match ss.target with
                  | .Global superGid tArgs cArgs trArgs =>
                    for t in tArgs do cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv t (frontierTyFuel frontierDepth) frontierDepth)
                    for c in cArgs do cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur vtEnv c (frontierTyFuel frontierDepth) frontierDepth)
                    for tr in trArgs do cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv tr (frontierTyFuel frontierDepth) frontierDepth)
                    seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                    match tArgs.mapM (resolvePoly? T cur vtEnv · true), cArgs.mapM (resolveConstInt? T cur vtEnv),
                        trArgs.mapM (resolveTraitRef? T cur vtEnv) with
                    | .ok rTys, .ok mConsts, .ok rTrs =>
                      let superEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }
                      let seenVt := visitedVTables.getD superGid []
                      if !seenVt.any (· == superEnv) then
                        visitedVTables := visitedVTables.insert superGid (superEnv :: seenVt)
                        vtQueue := vtQueue.push (superGid, superEnv)
                    | _, _, _ => pure ()
                  | .TraitRef trId =>
                    cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv trId (frontierTyFuel frontierDepth) frontierDepth)
                    seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                    if let .ok (.Impl implId implTys implConsts implTrs) := resolveTraitRef? T cur vtEnv trId then
                      if let .ok timpl := findImpl? cur implId then
                        let superEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                        match timpl.vtableGlobalId with
                        | some superGid =>
                          let seenVt := visitedVTables.getD superGid []
                          if !seenVt.any (· == superEnv) then
                            visitedVTables := visitedVTables.insert superGid (superEnv :: seenVt)
                            vtQueue := vtQueue.push (superGid, superEnv)
                        | none =>
                          let seenSynth := visitedSynthVTables.getD implId []
                          if !seenSynth.any (· == superEnv) then
                            visitedSynthVTables := visitedSynthVTables.insert implId (superEnv :: seenSynth)
                            synthVtQueue := synthVtQueue.push (implId, superEnv)
            else if hsvt : synthVtHead < synthVtQueue.size then
              let (implId, vtEnv) := synthVtQueue[synthVtHead]
              synthVtHead := synthVtHead + 1
              if let .ok timpl := findImpl? cur implId then
                let td? := cur.traits.find? (·.id == timpl.traitId)
                if let some selfPoly := timpl.implTypeArgs[0]? then
                  cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv selfPoly (frontierTyFuel frontierDepth) frontierDepth)
                  seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                for (_, mFun) in timpl.methods do
                  cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur vtEnv (.Fun mFun) frontierDepth)
                  seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                  if let .ok (some nextKey) := resolveCalleeKey? T cur vtEnv (.Fun mFun) then
                    let seen := visitedByFun.getD nextKey.1 []
                    if !seen.any (· == nextKey.2) then
                      visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                      worklist := worklist.push nextKey
                if let some td := td? then
                  if let some dIdx := td.selfDestructClauseIdx? then
                    if let some dTrId := timpl.impliedTraitRefs[dIdx]? then
                      cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv dTrId (frontierTyFuel frontierDepth) frontierDepth)
                      seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                      if let .ok (.Impl dImplId dTys dConsts dTrs) := resolveTraitRef? T cur vtEnv dTrId then
                        if let .ok dImpl := findImpl? cur dImplId then
                          if let some (_, dropFun) := dImpl.methods.find? (·.1 == 0) then
                            let dEnv : MonoEnv := { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }
                            cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur dEnv (.Fun dropFun) frontierDepth)
                            seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                            if let .ok (some nextKey) := resolveCalleeKey? T cur dEnv (.Fun dropFun) then
                              let seen := visitedByFun.getD nextKey.1 []
                              if !seen.any (· == nextKey.2) then
                                visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                                worklist := worklist.push nextKey
                  for (_, impIdx, _) in td.superTraitSlots do
                    if let some superTrId := timpl.impliedTraitRefs[impIdx]? then
                      cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv superTrId (frontierTyFuel frontierDepth) frontierDepth)
                      seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                      if let .ok (.Impl sImplId sTys sConsts sTrs) := resolveTraitRef? T cur vtEnv superTrId then
                        if let .ok sTimpl := findImpl? cur sImplId then
                          let sEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs }
                          match sTimpl.vtableGlobalId with
                          | some sVtGid =>
                            let seenVt := visitedVTables.getD sVtGid []
                            if !seenVt.any (· == sEnv) then
                              visitedVTables := visitedVTables.insert sVtGid (sEnv :: seenVt)
                              vtQueue := vtQueue.push (sVtGid, sEnv)
                          | none =>
                            let seenSynth := visitedSynthVTables.getD sImplId []
                            if !seenSynth.any (· == sEnv) then
                              visitedSynthVTables := visitedSynthVTables.insert sImplId (sEnv :: seenSynth)
                              synthVtQueue := synthVtQueue.push (sImplId, sEnv)
            else
              break
    else
      break
  if !bestEffort && head < worklist.size then
    throw s!"completeBundleOracle? exceeded fuel {fuel}"
  if !bestEffort then
    let depSnap := cur.oracle.entries
    for e in depSnap do
      if !e.isCycleStub && !e.isCycleScratch then
        match checkOracleEntryHasRepr T traitsProg cur e with
        | .ok () => pure ()
        | .error msg =>
          if msg.startsWith "LayoutOracle missing entry for Adt " then
            if let .ok (cur', _) := completeMissingDepsForEntry? T traitsProg cur e clientOracle frontierDepth then
              cur := cur'
  if !bestEffort then
    let repairSnap := cur.oracle.entries
    for e in repairSnap do
      if !e.isCycleStub && !e.isCycleScratch then
        match checkOracleEntryHasRepr T traitsProg cur e with
        | .ok () => pure ()
        | .error msg =>
          if msg.startsWith "LayoutOracle missing" || isMissingDepOracleErr msg then
            if let .ok (cur', _) := completeMissingDepsForEntry? T traitsProg cur e clientOracle frontierDepth then
              cur := cur'
            if e.pointeeOnly then
              match checkOracleEntryHasRepr T traitsProg cur e with
              | .ok () => pure ()
              | .error _ =>
                if let some adt := cur.adts.find? (·.id == e.declId) then
                  if let .ok fieldEnv := buildEntryEnv? T cur e then
                    if let .ok curCone := ensureAdtFieldConeDeps? T traitsProg clientOracle cur adt fieldEnv then
                      cur := curCone
                    match checkOracleEntryHasRepr T traitsProg cur e with
                    | .ok () => pure ()
                    | .error _ =>
                      if let .ok rRef := resolveMissingAdt? T traitsProg { entries := [] } adt
                          fieldEnv.tyArgs fieldEnv.constArgs fieldEnv.traitArgs
                          (fun env fid =>
                            match resolvePoly? T cur env fid true with
                            | .ok r => .ok r
                            | .error err2 =>
                              match resolveFromCommittedFieldCone? T cur env fid 24 with
                              | some r => .ok r
                              | none => .error err2) cur.cEnumMinBytes e.traitArgKeys then
                        let eRef := { e with
                          monoTy := rRef.ty
                          pointeeInfo := some rRef.pointee
                          pointeeFieldOffsets? := poOffsetsFor adt rRef.ty
                        }
                        let candCur := upsertOracleEntry cur eRef
                        if (checkOracleEntryHasRepr T traitsProg candCur eRef).isOk then
                          cur := candCur
  let anyUpgraded := cur.oracle.entries.any (fun e =>
    !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
    (initFrontierEntries.any (sameFrontierInstKey e ·) ||
     seenSynthFrontiers.contains (e.declId, e.typeArgKeys, e.constArgs, normTraitArgKeys e.traitArgKeys)))
  let staleAfterPass := !bestEffort &&
    !oracleEntriesEq cur.oracle.entries bundle.oracle.entries &&
    !(verifyFixedOracle T cur).isOk
  if anyUpgraded || staleAfterPass then
    return ({ cur with hasPointeeOnly := cur.oracle.entries.any (·.pointeeOnly) }, true)
  let entriesSnap := cur.oracle.entries
  for e in entriesSnap do
    if !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch then
      if let some adt := cur.adts.find? (·.id == e.declId) then
        if !adt.isBox && !adt.isUnsafeCell && !adt.isUnsafePinned &&
            !adt.isPhantomData && !adt.isPhantomPinned && !adt.isGlobalAlloc && !adt.isTuple then
          if let .ok fieldEnv := buildEntryEnv? T cur e then
            if let .ok (cur', _) := ensureAdtFieldsResolved? T traitsProg clientOracle [] [] cur adt fieldEnv 64 none frontierDepth then
              cur := cur'
  for idx in [0:head] do
    if h : idx < worklist.size then
      let (fid, env) := worklist[idx]
      if let some pfun := funMap.get? fid then
        cur := ensureSingleFunOracle? T traitsProg clientOracle cur pfun env frontierDepth
  if cur.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeBundleOracle? internal error: leaked cycle stub/scratch oracle entry"
  return ({ cur with hasPointeeOnly := cur.oracle.entries.any (·.pointeeOnly) }, false)

private def collectNominalKeyAdtKeys (nk : NominalTyKey) (fuel : Nat := 32) :
    List (Nat × List NominalTyKey × List Int) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match nk with
    | .ref _ ptNk | .rawPtr _ ptNk | .nonNull ptNk | .dynMetadata ptNk | .ptrMetadata ptNk
    | .array ptNk _ | .slice ptNk | .pattern ptNk _ => collectNominalKeyAdtKeys ptNk fuel'
    | .box ptNk allocNk? =>
      collectNominalKeyAdtKeys ptNk fuel' ++
        (match allocNk? with | some a => collectNominalKeyAdtKeys a fuel' | none => [])
    | .fnDef (.fun _ ts _) | .fnDef (.builtin _ ts _) =>
      ts.foldl (fun acc t => acc ++ collectNominalKeyAdtKeys t fuel') []
    | .fnDef (.trait _ _ sk? ts _) =>
      (match sk? with | some sk => collectNominalKeyAdtKeys sk fuel' | none => []) ++
      ts.foldl (fun acc t => acc ++ collectNominalKeyAdtKeys t fuel') []
    | .fnPtr _ ins out? _ =>
      ins.foldl (fun acc t => acc ++ collectNominalKeyAdtKeys t fuel') [] ++
      (match out? with | some o => collectNominalKeyAdtKeys o fuel' | none => [])
    | .dynTrait _ _ _ _ _ _ assocs ata =>
      (assocs.foldl (fun acc (_, _, _, nk?) =>
        match nk? with | some nk => acc ++ collectNominalKeyAdtKeys nk fuel' | none => acc) []) ++
      (ata.foldl (fun acc a? =>
        match a? with | some (ts, _) => acc ++ ts.foldl (fun a t => a ++ collectNominalKeyAdtKeys t fuel') [] | none => acc) [])
    | .adt dId subNoms subConsts =>
      (dId, subNoms, subConsts) :: subNoms.foldl (fun acc t => acc ++ collectNominalKeyAdtKeys t fuel') []
    | _ => []
termination_by structural fuel

private def collectNominalKeyAdtKeysList (xs : List NominalTyKey) :
    List (Nat × List NominalTyKey × List Int) :=
  xs.foldl (fun acc nk => acc ++ collectNominalKeyAdtKeys nk) []

/-- Complete `bundle.oracle` across all reachable functions using the 3-tier policy:
    1. Keep every `rustc`-fixed layout in `bundle.oracle` (verified at import time first!).
    2. For missing ADTs with deterministic `#[repr(...)]`, compute the exact layout.
    3. For missing `repr(Rust)` ADTs, use `clientOracle` (checked with `HasRepr`) or synthesize
       a canonical `HasRepr`-valid layout. -/
@[nospecialize] def completeBundleOracle? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) (fuel : Nat := 1000)
    (skipInitialVerify : Bool := false) (bestEffort : Bool := false) :
    Except String PolyBundle := do
  let origRustcOracleEntries := bundle.rustcOracleEntries
  let bundle :=
    let b0 := { bundle with hasPointeeOnly := bundle.oracle.entries.any (·.pointeeOnly) }
    if origRustcOracleEntries.isEmpty then
      { b0 with rustcOracleEntries := b0.oracle.entries.filter (fun re => !re.isCycleStub && !re.isCycleScratch) }
    else
      b0
  -- Tier 1 gate: reject any invalid rustc-fixed layout immediately.
  if !skipInitialVerify then
    verifyFixedOracle T bundle
  let traitsProg := traitsStubProgram bundle
  let repairMissingEntryDeps (b : PolyBundle) (fd : Nat := 3) : PolyBundle := Id.run do
    let mut cur := { b with hasPointeeOnly := b.oracle.entries.any (·.pointeeOnly) }
    for _ in [0:16] do
      let mut progressed := false
      let snap := cur.oracle.entries
      for e in snap do
        if !e.isCycleStub && !e.isCycleScratch then
          if !(checkOracleEntryHasRepr T traitsProg cur e).isOk then
            if let .ok (cur', added) := completeMissingDepsForEntry? T traitsProg cur e clientOracle fd then
              if added > 0 || !oracleEntriesEq cur'.oracle.entries cur.oracle.entries then
                cur := cur'
                progressed := true
      cur := { cur with hasPointeeOnly := cur.oracle.entries.any (·.pointeeOnly) }
      if !progressed then
        break
    return cur
  let replayDepths : List Nat := [3, 5, 8, 12]
  let mut replayBase := bundle
  let mut finalCur := bundle
  let mut bestVerified? : Option PolyBundle := none
  let mut stillNeedsReplay := false
  for fd in replayDepths do
    let (candCur, needReplay) ←
      runCompleteBundlePass? T replayBase traitsProg clientOracle fuel bestEffort fd
    finalCur := candCur
    stillNeedsReplay := needReplay
    if !bestEffort then
      let repairedCand := repairMissingEntryDeps candCur 3
      if !repairedCand.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) &&
          (verifyFixedOracle T repairedCand).isOk then
        bestVerified? := some repairedCand
        if !needReplay then
          return { repairedCand with
            rustcOracleEntries := origRustcOracleEntries
            hasPointeeOnly := repairedCand.oracle.entries.any (·.pointeeOnly) }
    else if !needReplay then
      return { finalCur with
        rustcOracleEntries := origRustcOracleEntries
        hasPointeeOnly := finalCur.oracle.entries.any (·.pointeeOnly) }
    let baseInitFrontEntries : List OracleEntry := replayBase.oracle.entries.filter fun e =>
      e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
      !replayBase.oracle.entries.any (fun c =>
        !c.pointeeOnly && !c.isCycleStub && !c.isCycleScratch &&
        sameFrontierInstKey c e)
    let upgradedInit := candCur.oracle.entries.filter fun e =>
      !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
      baseInitFrontEntries.any (sameFrontierInstKey e ·)
    let upgradedDepKeys :=
      (upgradedInit.flatMap fun e => collectNominalKeyAdtKeysList e.typeArgKeys).filter
        (fun (_, nks, _) => !nks.any (nominalKeyHasUnknown · 48))
    let upgradedWithDeps := candCur.oracle.entries.filter fun e =>
      !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
      (baseInitFrontEntries.any (sameFrontierInstKey e ·) ||
       upgradedDepKeys.contains (e.declId, e.typeArgKeys, e.constArgs))
    let keptBaseEntries := replayBase.oracle.entries.filter fun e =>
      !(e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
        upgradedWithDeps.any (fun u =>
          !u.pointeeOnly && !u.isCycleStub && !u.isCycleScratch &&
          sameFrontierInstKey u e))
    let replaySeed := withOracleEntries { replayBase with
      polyTypes := candCur.polyTypes
      traitRefs := candCur.traitRefs
    } keptBaseEntries
    replayBase := upgradedWithDeps.foldl upsertOracleEntry replaySeed
  if stillNeedsReplay then
    let (candCur, _) ←
      runCompleteBundlePass? T replayBase traitsProg clientOracle fuel bestEffort 12
    finalCur := candCur
  if !bestEffort then
    finalCur := repairMissingEntryDeps finalCur 3
    match verifyFixedOracle T finalCur with
    | .ok () => pure ()
    | .error err =>
      if let some bv := bestVerified? then
        finalCur := bv
      else
        throw err
  if finalCur.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeBundleOracle? internal error: leaked cycle stub/scratch oracle entry"
  return { finalCur with
    rustcOracleEntries := origRustcOracleEntries
    hasPointeeOnly := finalCur.oracle.entries.any (·.pointeeOnly) }

/-- End-to-end 3-tier monomorphization: verifies `rustc`'s fixed oracle, fills any missing
    instantiations deterministically (`repr(C)`/`repr(transparent)`/`repr(prim)`) or via
    `clientOracle` / canonical `repr(Rust)` synthesis, verifies the completed oracle (`R24-H4`),
    and monomorphizes into `Program`, returning `(effectiveBundle, prog, warnings)`. -/
@[nospecialize] def monomorphize3TierWithWarnings? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) (fuel : Nat := 8000) :
    Except String (PolyBundle × Program × List String) := do
  let effectiveBundle ← completeBundleOracle? T bundle clientOracle fuel
  verifyFixedOracle T effectiveBundle
  let (prog, warnings) ← monomorphizeWithWarnings? T effectiveBundle fuel
  return (effectiveBundle, prog, warnings)

/-- End-to-end 3-tier monomorphization: verifies `rustc`'s fixed oracle, fills any missing
    instantiations deterministically (`repr(C)`/`repr(transparent)`/`repr(prim)`) or via
    `clientOracle` / canonical `repr(Rust)` synthesis, verifies the completed oracle (`R24-H4`),
    and monomorphizes into `Program`. -/
@[nospecialize] def monomorphize3Tier? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) (fuel : Nat := 1000) :
    Except String (PolyBundle × Program) := do
  let effectiveBundle ← completeBundleOracle? T bundle clientOracle fuel
  verifyFixedOracle T effectiveBundle
  let prog ← monomorphize? T effectiveBundle fuel
  return (effectiveBundle, prog)

end MiniRust.Poly

namespace MiniRust.LLBC

open MiniRust (Target)
open MiniRust.Poly (PolyBundle LayoutOracle)

/-- Import a Charon `LLBC.Crate` into a `PolyBundle` and immediately verify that every
    `rustc`-fixed layout in its oracle satisfies its `ReprOptions` / `HasRepr` rules. -/
@[nospecialize] def importLlbc? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) : Except String PolyBundle := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? none allowHarnessIntrinsics (normalizeOmittedStubs := false)
  match MiniRust.Poly.completeOracleEntries? T bundle with
  | .ok completed => return completed
  | .error msg => throw s!"import layout verification failed: {msg}"

/-- Verify every `rustc`-fixed layout in a Charon `LLBC.Crate` without lowering function bodies
    (useful for auditing layouts on library crates or crates containing unsupported statements). -/
@[nospecialize] def verifyCrateLayoutsOnly? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) : Except String PolyBundle := do
  let bodyless : Crate := { krate with funDecls := #[], entryPoint? := none }
  importLlbc? T bodyless targetTriple? allowHarnessIntrinsics

/-- Lower and monomorphize a Charon `LLBC.Crate` using the 3-tier policy:
    1. Keep `rustc`-fixed layouts (verified at import time; preserved on the returned first bundle).
    2. Compute exact layouts for missing deterministic `#[repr(...)]` types.
    3. Use `clientOracle` (checked with `HasRepr`) or canonical `HasRepr`-valid synthesis for
       missing `repr(Rust)` types. -/
@[nospecialize] def monomorphizeLlbc? (T : Type) [Target T] (krate : Crate)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program) := do
  let rustcBundle ← importLlbc? T krate targetTriple? allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3Tier? T rustcBundle clientOracle

/-- Lower and monomorphize a Charon `LLBC.Crate` with an explicit oracle replacing `rustc`'s
    recorded layouts (still verified with `verifyFixedOracle` and completed via Tiers 2 & 3),
    returning `(bundle, prog, warnings)`. -/
@[nospecialize] def monomorphizeLlbcWithOracleWarnings? (T : Type) [Target T] (krate : Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program × List String) := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? (some oracle) allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3TierWithWarnings? T bundle clientOracle

/-- Lower and monomorphize a Charon `LLBC.Crate` with an explicit oracle replacing `rustc`'s
    recorded layouts (still verified with `verifyFixedOracle` and completed via Tiers 2 & 3). -/
@[nospecialize] def monomorphizeLlbcWithOracle? (T : Type) [Target T] (krate : Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program) := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? (some oracle) allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3Tier? T bundle clientOracle


end MiniRust.LLBC
