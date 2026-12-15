import PolyMiniRust.Syntax
import PolyMiniRust.Resolve

/-!
# Declarative Relational Monomorphization Specification (`MiniRust.Poly.MonoInst`)

Pure, stateless, `Std.HashMap`-free and `MonoState`-free relational specification
characterizing when a concrete `MiniRust.Program` is a valid monomorphization of
a polymorphic `MiniRust.Poly.PolyBundle` under target `T`.

Used by:
- `Proofs/PolyMiniRust/MonoCert.lean` (`checkMonoInst_sound`) for kernel-checked
  verification of untrusted `Tools/Monomorphize.lean` outputs via `decide +kernel`.
- `Proofs/LLBC/Poly/` semantic-adequacy proofs.
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Section 1: List Relations, `DynTrampKey`, and `MonoTables` -/

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

structure DynTrampKey where
  vtableTraitId  : Nat
  tid            : Nat
  slotIdx        : Nat
  superSlotPath  : List (Nat × Nat)
  effArgTys      : List Ty
  retTy          : Ty
  superTargetTy? : Option Ty
  abi            : CallingConvention
  deriving BEq, Repr

/-- Abstract lookup tables witnessing all interned functions, globals, vtables,
    shorthands, and lazy-init artifacts in a monomorphized `Program`. -/
structure MonoTables where
  fnOfKey          : MonoKey → Option FnName
  globalOfId       : Nat → Option GlobalName
  vtOfKey          : VTableMonoKey → Option VTableName
  synthVtOf        : Nat → MonoEnv → Option VTableName
  builtinVtOf      : Nat → Ty → PointeeInfo → Option ResolvedTraitRef → Option VTableName
  dynTrampoline    : DynTrampKey → Option FnName
  builtinCopyClone : Bool → ResolvedTy → Option FnName
  dropShim         : Nat → Ty → ResolvedTraitRef → Option FnName
  vtableMethodShim : Nat → FnName → Ty → CallingConvention → Bool → Option FnName
  superGetter      : VTableName → Nat → Option FnName
  staticGetter     : Nat → Ty → Option FnName
  staticInitAddr   : Nat → Bool → Option FnName
  staticInitLock   : Option GlobalName
  constInitCache   : Nat → MonoEnv → Option (GlobalName × GlobalName)
  staticInitData   : Nat → Option (GlobalName × GlobalName)

/-! ## Section 2: Pure Synthesized Function & Init-Chain Builders -/

structure StaticInitEntry where
  gid        : Nat
  bufName    : GlobalName
  flagName   : GlobalName
  initFnName : FnName
  initCc     : CallingConvention
  gTy        : Ty

private def appendStaticInitChainAux (entries : List StaticInitEntry) (flagTmpLoc : LocalName)
    (curBbId : Nat) (afterBb : BbName) : List (BbName × BasicBlock) × Nat :=
  match entries with
  | [] => ([], curBbId)
  | e :: rest =>
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let chkBb : BbName := ⟨mkName curBbId⟩
    let swBb : BbName := ⟨mkName (curBbId + 1)⟩
    let callBb : BbName := ⟨mkName (curBbId + 2)⟩
    let nextId := curBbId + 3
    let contBb : BbName := match rest with | [] => afterBb | _ => ⟨mkName nextId⟩
    let flagPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := e.flagName, offset := Size.ZERO }) rawPtrTy
    let bufPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := e.bufName, offset := Size.ZERO }) rawPtrTy
    let blks : List (BbName × BasicBlock) := [
      (chkBb, {
        statements := []
        terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some swBb)
        kind := .Regular
      }),
      (swBb, {
        statements := []
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 0 callBb).2) contBb
        kind := .Regular
      }),
      (callBb, {
        statements := []
        terminator := .Call (.Constant (.FnPointer e.initFnName) (.Ptr .FnPtr))
          e.initCc [] (.Deref bufPtrExpr e.gTy) (some contBb) none
        kind := .Regular
      })
    ]
    let (restBlks, finalId) := appendStaticInitChainAux rest flagTmpLoc nextId afterBb
    (blks ++ restBlks, finalId)

/-- Emit basic blocks that initialize each entry in `entries` (skipping entries whose `flag != 0`)
    starting at the returned `firstBb` and branching to `afterBb`. -/
def appendStaticInitChain (entries : List StaticInitEntry) (flagTmpLoc : LocalName)
    (nextBbId : Nat) (afterBb : BbName) :
    (BbName × List (BbName × BasicBlock) × Nat) :=
  match entries with
  | [] => (afterBb, [], nextBbId)
  | _ =>
    let (blks, finalId) := appendStaticInitChainAux entries flagTmpLoc nextBbId afterBb
    (⟨mkName nextBbId⟩, blks, finalId)

private def appendPublishFlagsAux (flagsToPublish : List GlobalName) (lockName : GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (curBbId : Nat) (afterUnlockBb : BbName)
    (first : Bool) : List (BbName × BasicBlock) × Nat :=
  let rawPtrTy : Ty := .Ptr (.Raw .None)
  let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
  let stmts : List Statement := if first then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
  match flagsToPublish with
  | [] =>
    let lockPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
    let unlockBb : BbName := ⟨mkName curBbId⟩
    ([(unlockBb, {
      statements := stmts
      terminator := .Intrinsic .AtomicStore [lockPtrExpr, constU8 0] (.Local unitTmpLoc) (some afterUnlockBb)
      kind := .Regular
    })], curBbId + 1)
  | fName :: rest =>
    let bb : BbName := ⟨mkName curBbId⟩
    let nxt : BbName := ⟨mkName (curBbId + 1)⟩
    let fPtr : ValueExpr :=
      .Constant (.GlobalPointer { name := fName, offset := Size.ZERO }) rawPtrTy
    let (restBlks, finalId) := appendPublishFlagsAux rest lockName flagTmpLoc unitTmpLoc (curBbId + 1) afterUnlockBb false
    ((bb, {
      statements := stmts
      terminator := .Intrinsic .AtomicStore [fPtr, constU8 2] (.Local unitTmpLoc) (some nxt)
      kind := .Regular
    }) :: restBlks, finalId)

/-- Emit basic blocks that release `flagTmpLoc`, allocate `unitTmpLoc`, store `2` to every flag in
    `flagsToPublish`, store `0` to `lockName`, and jump to `afterUnlockBb`. -/
def appendPublishAndUnlock (flagsToPublish : List GlobalName) (lockName : GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (nextBbId : Nat) (afterUnlockBb : BbName) :
    (BbName × List (BbName × BasicBlock) × Nat) :=
  let (blks, finalId) := appendPublishFlagsAux flagsToPublish lockName flagTmpLoc unitTmpLoc nextBbId afterUnlockBb true
  (⟨mkName nextBbId⟩, blks, finalId)

def buildDynTrampolineSpec? (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocTraitArgs : List (Option DynTraitArgKey))
    (dynNonSelfArgKey? : Option DynTraitArgKey) :
    Except String (DynTrampKey × Option PtrType × Function) := do
  let td ← findTraitDecl? bundle tid
  let (vtableTraitId, slotIdx, superSlotPath, superCidPath) ←
    if td.langItem == some "Destruct" && methodId == 0 then
      let some dyn0 := dynTys[0]?
        | throw s!"dyn dispatch on `{td.name}` missing dyn self type"
      match dyn0.pointee.layout with
      | .TraitObject tn =>
        let some vtd := bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn)
          | throw s!"dyn Destruct dispatch missing TraitDecl for {repr tn}"
        let some dSlot := vtd.dropSlot?
          | throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) missing dropSlot? for dyn Destruct"
        match vtd.vtableMethodSlots with
        | some slots =>
          if !slots.contains dSlot then
            throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) vtableMethodSlots missing drop slot {dSlot}"
        | none =>
          if !(List.range vtd.methods.length).contains dSlot then
            throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) missing vtable layout for dyn Destruct slot {dSlot}"
        pure (vtd.id, dSlot, ([] : List (Nat × Nat)), ([] : List Nat))
      | other => throw s!"dyn Destruct dispatch expected TraitObject pointee layout, got {repr other}"
    else
      let some (_, slotIdx) := td.vtableMethodMap.find? (fun p => p.1 == methodId)
        | throw s!"TraitDecl `{td.name}` (#{tid}) missing vtable slot for method {methodId}"
      match dynTys[0]? with
      | some dyn0 =>
        match dyn0.pointee.layout with
        | .TraitObject tn =>
          if tn == ⟨mkName tid⟩ && dynSuperPath.isEmpty then
            pure (tid, slotIdx, [], [])
          else
            let some vtd := bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn)
              | throw s!"dyn dispatch on `{td.name}` missing TraitDecl for {repr tn}"
            let pathPairOpt :=
              if !dynSuperPath.isEmpty then
                (resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid).map (·, dynSuperPath)
              else
                findSuperTraitPaths? bundle vtd.id tid
            let some (spath, cpath) := pathPairOpt
              | throw s!"dyn dispatch receiver on `{td.name}` method {methodId} has wrong supertrait path"
            pure (vtd.id, slotIdx, spath, cpath)
        | _ => pure (tid, slotIdx, [], [])
      | none => pure (tid, slotIdx, [], [])
  let some (some msig) := td.methodSigs[methodId]?
    | throw s!"TraitDecl `{td.name}` (#{tid}) missing signature for method {methodId}"
  let dynSelfTys : List ResolvedTy :=
    if dynTys.isEmpty then
      let tn : TraitName := ⟨mkName tid⟩
      let normArgs := normDynAssocArgKeys dynAssocTraitArgs
      [{
        ty := .TraitObject tn
        pointee := {
          layout := .TraitObject tn, inhabited := true, unsafe_cells := .TraitObject
          freeze := td.impliedFreeze, unpin := td.impliedUnpin
        }
        dynAssocs := dynAssocs
        dynAssocDestructs := dynAssocDestructs
        dynAssocTraitArgs := normArgs
        nominalKey := .dynTrait tid td.impliedFreeze td.impliedUnpin td.impliedUnpin td.impliedUnpin [] dynAssocs normArgs
      }]
    else dynTys
  let dynSelfTr : ResolvedTraitRef :=
    .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?
  let dynEnv : MonoEnv := {
    tyArgs := dynSelfTys ++ mCallTys
    constArgs := dynConsts ++ mCallConsts
    traitArgs := mCallTrs
    selfTraitRef? := some dynSelfTr
  }
  let argTys ← msig.inputs.mapM (resolvePolyTy? T bundle dynEnv)
  let retTy ← resolvePolyTy? T bundle dynEnv msig.output
  let some rawRecvTy := argTys[0]?
    | throw s!"dyn dispatch on `{td.name}` method {methodId} has no receiver argument"
  let expectedMk := PointerMetaKind.VTablePointer ⟨mkName vtableTraitId⟩
  let (byValRawRecvTy?, effArgTys, recvTy, leafPath, leafTy) ←
    match rawRecvTy with
    | .TraitObject _ =>
      let rawPt : PtrType := .Raw expectedMk
      let ptrRecvTy : Ty := .Ptr rawPt
      pure (some rawPt, ptrRecvTy :: argTys.drop 1, ptrRecvTy, ([] : List Nat), ptrRecvTy)
    | _ =>
      let some (lp, lt) := findMonoDynLeafPath? expectedMk rawRecvTy
        | throw s!"dyn dispatch receiver missing unique wide pointer with metadata {repr expectedMk}"
      pure (none, argTys, rawRecvTy, lp, lt)
  let superInfo? : Option (Ty × Ty) ←
    if superSlotPath.isEmpty then pure none
    else
      let some upcastLeafTy := upcastLeafDynTy? ⟨mkName tid⟩ leafTy
        | throw s!"dyn supertrait dispatch cannot upcast receiver leaf"
      let superTargetTy : Ty ← match leafPath with
        | [] => pure upcastLeafTy
        | _ =>
          let some msigRecvId := msig.inputs[0]?
            | throw s!"dyn dispatch missing receiver argument"
          let superDynEnv := buildSuperDynEnvForMethod? tid superCidPath td dynSelfTys dynConsts
            dynAssocs dynAssocDestructs dynAssocTraitArgs dynNonSelfArgKey? mCallTys mCallConsts mCallTrs
          resolvePolyTy? T bundle superDynEnv msigRecvId
      pure (some (upcastLeafTy, superTargetTy))
  let cacheKey : DynTrampKey := {
    vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy,
    superTargetTy? := superInfo?.map Prod.snd, abi := msig.abi
  }
  let locals0 := (SpecMap.empty.insert ⟨mkName 0⟩ retTy).2
  let (localsMap, argLocs) := effArgTys.zipIdx.foldl (fun (lm, locs) (aty, idx) =>
    let loc : LocalName := ⟨mkName (idx + 1)⟩
    ((lm.insert loc aty).2, locs ++ [loc])) (locals0, [])
  let leafPlace : PlaceExpr :=
    leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (PlaceExpr.Local ⟨mkName 1⟩)
  let leafLoad : ValueExpr := .Load leafPlace
  let leafPtrVal : ValueExpr := match leafTy with
    | .PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) leafLoad
    | _ => leafLoad
  let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
  let (localsMap, blocksMap, curVtExpr, vtTempLocs) :=
    superSlotPath.zipIdx.foldl (fun (lm, bm, curVt, tmps) ((stepSlot, nextTraitId), i) =>
      let vtLoc : LocalName := ⟨mkName (effArgTys.length + 1 + i)⟩
      let vtLocTy : Ty := .Ptr (.VTablePtr ⟨mkName nextTraitId⟩)
      let stepStmts : List Statement :=
        (if i == 0 then argLocs.map fun l => .Validate (.Local l) true else []) ++ [.StorageLive vtLoc]
      let stepBb : BasicBlock := {
        statements := stepStmts
        terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName stepSlot⟩) curVt) .Rust []
          (.Local vtLoc) (some ⟨mkName (i + 1)⟩) none
        kind := .Regular
      }
      ((lm.insert vtLoc vtLocTy).2, (bm.insert ⟨mkName i⟩ stepBb).2, .Load (.Local vtLoc), tmps ++ [vtLoc]))
      (localsMap, SpecMap.empty, recvMeta, [])
  let callArgs ← match superInfo? with
    | none => pure (argLocs.map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
    | some (upcastLeafTy, superTargetTy) =>
      let upcastLeafExpr : ValueExpr ← match upcastLeafTy with
        | .Ptr upt => pure (.BinOp (.ConstructWidePointer upt) (.UnOp .GetThinPointer leafPtrVal) curVtExpr)
        | .PatternedPrim (.Ptr upt) _ =>
          pure (.UnOp (.Cast (.Transmute upcastLeafTy))
            (.BinOp (.ConstructWidePointer (.Raw upt.metaKind)) (.UnOp .GetThinPointer leafPtrVal) curVtExpr))
        | _ => throw s!"dyn supertrait dispatch unexpected upcast leaf"
      let (upcastRecvExpr, _) ←
        rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩) recvTy superTargetTy leafPath upcastLeafExpr upcastLeafTy
      pure (ArgumentExpr.ByValue upcastRecvExpr :: (argLocs.drop 1).map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
  let callBbIdx := superSlotPath.length
  let retBbIdx := callBbIdx + 1
  let callBb : BasicBlock := {
    statements := if superSlotPath.isEmpty then argLocs.map fun l => .Validate (.Local l) true else []
    terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) curVtExpr)
      msig.abi callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName retBbIdx⟩) none
    kind := .Regular
  }
  let retBb : BasicBlock := {
    statements := vtTempLocs.map fun l => .StorageDead l
    terminator := .Return
    kind := .Regular
  }
  let blocksMap := ((blocksMap.insert ⟨mkName callBbIdx⟩ callBb).2.insert ⟨mkName retBbIdx⟩ retBb).2
  return (cacheKey, byValRawRecvTy?, {
    locals := localsMap, args := argLocs, ret := ⟨mkName 0⟩,
    calling_convention := msig.abi, blocks := blocksMap, start := ⟨mkName 0⟩, implicit_writes := false
  })

def buildBuiltinCopyCloneFn (isCloneFrom : Bool) (rSelf : ResolvedTy) : Function :=
  let loc0 : LocalName := ⟨mkName 0⟩
  let loc1 : LocalName := ⟨mkName 1⟩
  let loc2 : LocalName := ⟨mkName 2⟩
  let bb0 : BbName := ⟨mkName 0⟩
  let refImmTy : Ty := .Ptr (.Ref .Immutable rSelf.pointee)
  if isCloneFrom then
    let loc3 : LocalName := ⟨mkName 3⟩
    let refMutTy : Ty := .Ptr (.Ref .Mutable rSelf.pointee)
    let localsMap := ((((SpecMap.empty.insert loc0 unitTy).2.insert loc1 refMutTy).2.insert loc2 refImmTy).2.insert loc3 rSelf.ty).2
    let b0 : BasicBlock := {
      statements := [
        .Validate (.Local loc1) true,
        .Validate (.Local loc2) true,
        .StorageLive loc3,
        .Assign (.Local loc3) (.Load (.Deref (.Load (.Local loc2)) rSelf.ty)),
        .Validate (.Local loc3) false,
        .Assign (.Deref (.Load (.Local loc1)) rSelf.ty) (.Load (.Local loc3)),
        .StorageDead loc3,
        .Assign (.Local loc0) (.Tuple [] unitTy)
      ]
      terminator := .Return
      kind := .Regular
    }
    { locals := localsMap, args := [loc1, loc2], ret := loc0,
      calling_convention := .Rust, blocks := (SpecMap.empty.insert bb0 b0).2,
      start := bb0, implicit_writes := true }
  else
    let localsMap := ((SpecMap.empty.insert loc0 rSelf.ty).2.insert loc1 refImmTy).2
    let b0 : BasicBlock := {
      statements := [
        .Validate (.Local loc1) true,
        .Assign (.Local loc0) (.Load (.Deref (.Load (.Local loc1)) rSelf.ty)),
        .Validate (.Local loc0) false
      ]
      terminator := .Return
      kind := .Regular
    }
    { locals := localsMap, args := [loc1], ret := loc0,
      calling_convention := .Rust, blocks := (SpecMap.empty.insert bb0 b0).2,
      start := bb0, implicit_writes := true }

def buildStaticGlobalGetterFn (gid : Nat) (ty : Ty) : Function :=
  let ptrExpr : ValueExpr :=
    .Constant (.GlobalPointer { name := ⟨mkName gid⟩, offset := Size.ZERO }) (.Ptr (.Raw ty.metaKind))
  {
    locals := (SpecMap.empty.insert ⟨mkName 0⟩ ty).2
    args := []
    ret := ⟨mkName 0⟩
    calling_convention := .Rust
    blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
      statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref ptrExpr ty))]
      terminator := .Return
      kind := .Regular
    }).2
    start := ⟨mkName 0⟩
    implicit_writes := true
  }

def buildSuperVTableGetterFn (superVtName : VTableName) (superTraitId : Nat) : Function :=
  let retTy : Ty := .Ptr (.VTablePtr ⟨mkName superTraitId⟩)
  let loc0 : LocalName := ⟨mkName 0⟩
  {
    locals := (SpecMap.empty.insert loc0 retTy).2
    args := []
    ret := loc0
    calling_convention := .Rust
    blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
      statements := [.Assign (.Local loc0) (.Constant (.VTablePointer superVtName) retTy)]
      terminator := .Return
      kind := .Regular
    }).2
    start := ⟨mkName 0⟩
    implicit_writes := true
  }

def buildOuterStaticInitAddrFn (lockName : GlobalName) (targetEntry : StaticInitEntry)
    (entries : List StaticInitEntry) : Function :=
  let rawPtrTy : Ty := .Ptr (.Raw .None)
  let retLoc : LocalName := ⟨mkName 0⟩
  let flagTmpLoc : LocalName := ⟨mkName 1⟩
  let unitTmpLoc : LocalName := ⟨mkName 2⟩
  let localsMap : SpecMap LocalName Ty :=
    (((SpecMap.empty.insert retLoc rawPtrTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
  let bufPtrExpr : ValueExpr :=
    .Constant (.GlobalPointer { name := targetEntry.bufName, offset := Size.ZERO }) rawPtrTy
  let flagPtrExpr : ValueExpr :=
    .Constant (.GlobalPointer { name := targetEntry.flagName, offset := Size.ZERO }) rawPtrTy
  let lockPtrExpr : ValueExpr :=
    .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
  let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
  let fastRetBb : BbName := ⟨mkName 4⟩
  let slowRetBb : BbName := ⟨mkName 5⟩
  let (pubStartBb, pubBlks, nextId1) :=
    appendPublishAndUnlock (entries.map (·.flagName)) lockName flagTmpLoc unitTmpLoc 6 slowRetBb
  let (initStartBb, initBlks, _) :=
    appendStaticInitChain entries flagTmpLoc nextId1 pubStartBb
  let headerBlks : List (BbName × BasicBlock) := [
    (⟨mkName 0⟩, {
      statements := [.StorageLive flagTmpLoc]
      terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some ⟨mkName 1⟩)
      kind := .Regular
    }),
    (⟨mkName 1⟩, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 2 fastRetBb).2) ⟨mkName 2⟩
      kind := .Regular
    }),
    (⟨mkName 2⟩, {
      statements := []
      terminator := .Intrinsic .AtomicCompareExchange [lockPtrExpr, constU8 0, constU8 1] (.Local flagTmpLoc) (some ⟨mkName 3⟩)
      kind := .Regular
    }),
    (⟨mkName 3⟩, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 initStartBb).2) ⟨mkName 2⟩
      kind := .Regular
    }),
    (fastRetBb, {
      statements := [.StorageDead flagTmpLoc, .Assign (.Local retLoc) bufPtrExpr]
      terminator := .Return
      kind := .Regular
    }),
    (slowRetBb, {
      statements := [.StorageDead unitTmpLoc, .Assign (.Local retLoc) bufPtrExpr]
      terminator := .Return
      kind := .Regular
    })
  ]
  let blocksMap := (headerBlks ++ initBlks ++ pubBlks).foldl (fun acc (k, v) => (acc.insert k v).2) SpecMap.empty
  { locals := localsMap, args := [], ret := retLoc, calling_convention := .Rust,
    blocks := blocksMap, start := ⟨mkName 0⟩, implicit_writes := true }

def buildConstOuterWrapperFn (pf : PolyFunction) (retTy : Ty)
    (retBufName flagName lockName : GlobalName) (innerFnName : FnName)
    (preEntries postEntries : List StaticInitEntry) : Function :=
  let rawPtrTy : Ty := .Ptr (.Raw .None)
  let retLocal : LocalName := ⟨mkName pf.ret⟩
  let flagTmpLoc : LocalName := ⟨mkName (pf.ret + 1)⟩
  let unitTmpLoc : LocalName := ⟨mkName (pf.ret + 2)⟩
  let wrapLocals : SpecMap LocalName Ty :=
    (((SpecMap.empty.insert retLocal retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
  let retBufPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
  let flagPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
  let lockPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
  let retBufLoad : ValueExpr := .Load (.Deref retBufPtrExpr retTy)
  let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
  let fastRetBb : BbName := ⟨mkName 4⟩
  let slowRetBb : BbName := ⟨mkName 5⟩
  let constChkBb : BbName := ⟨mkName 6⟩
  let constSwBb : BbName := ⟨mkName 7⟩
  let constCallBb : BbName := ⟨mkName 8⟩
  let allFlags := (preEntries ++ postEntries).map (·.flagName) ++ [flagName]
  let (pubStartBb, pubBlks, nextId1) :=
    appendPublishAndUnlock allFlags lockName flagTmpLoc unitTmpLoc 9 slowRetBb
  let (postStartBb, postBlks, nextId2) :=
    appendStaticInitChain postEntries flagTmpLoc nextId1 pubStartBb
  let (preStartBb, preBlks, _) :=
    appendStaticInitChain preEntries flagTmpLoc nextId2 constChkBb
  let headerBlks : List (BbName × BasicBlock) := [
    (⟨mkName 0⟩, {
      statements := [.StorageLive flagTmpLoc]
      terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some ⟨mkName 1⟩)
      kind := .Regular
    }),
    (⟨mkName 1⟩, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 2 fastRetBb).2) ⟨mkName 2⟩
      kind := .Regular
    }),
    (⟨mkName 2⟩, {
      statements := []
      terminator := .Intrinsic .AtomicCompareExchange [lockPtrExpr, constU8 0, constU8 1] (.Local flagTmpLoc) (some ⟨mkName 3⟩)
      kind := .Regular
    }),
    (⟨mkName 3⟩, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 preStartBb).2) ⟨mkName 2⟩
      kind := .Regular
    }),
    (fastRetBb, {
      statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) retBufLoad]
      terminator := .Return
      kind := .Regular
    }),
    (slowRetBb, {
      statements := [.StorageDead unitTmpLoc, .Assign (.Local retLocal) retBufLoad]
      terminator := .Return
      kind := .Regular
    }),
    (constChkBb, {
      statements := []
      terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some constSwBb)
      kind := .Regular
    }),
    (constSwBb, {
      statements := []
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 constCallBb).2) postStartBb
      kind := .Regular
    }),
    (constCallBb, {
      statements := []
      terminator := .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr))
        pf.callingConvention [] (.Local retLocal) (some postStartBb) none
      kind := .Regular
    })
  ]
  let wrapBlocks := (headerBlks ++ preBlks ++ postBlks ++ pubBlks).foldl
    (fun acc (k, v) => (acc.insert k v).2) SpecMap.empty
  { locals := wrapLocals, args := [], ret := retLocal, calling_convention := pf.callingConvention,
    blocks := wrapBlocks, start := ⟨mkName 0⟩, implicit_writes := pf.implicitWrites }

/-! ## Section 3: Relational Judgments -/

def StaticInitEntryOk (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (e : StaticInitEntry) (cyclicGids : List Nat) : Prop :=
  ∃ (g : PolyGlobalDecl) (sz : Size) (al : Align) (initFid : Nat) (initPf : PolyFunction) (initEnv : MonoEnv),
    bundle.globals.find? (·.id == e.gid) = some g ∧
    g.isStatic = true ∧
    g.isThreadLocal = false ∧
    g.initFun? = some initFid ∧
    resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok e.gTy ∧
    e.gTy.layout? T = some (.Sized sz al) ∧
    findFun? bundle initFid = .ok initPf ∧
    initPf.args = [] ∧
    (∃ iTys iConsts iTrs,
      g.initTypeArgs.mapM (resolvePoly? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } · true) = .ok iTys ∧
      g.initConstArgs.mapM (resolveConstInt? T bundle { tyArgs := [], constArgs := [], traitArgs := [] }) = .ok iConsts ∧
      g.initTraitRefs.mapM (resolveTraitRef? T bundle { tyArgs := [], constArgs := [], traitArgs := [] }) = .ok iTrs ∧
      initEnv = { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }) ∧
    (∃ initRetPoly initRetTy,
      initPf.locals.find? (·.1 == initPf.ret) = some (initPf.ret, initRetPoly) ∧
      resolvePolyTy? T bundle initEnv initRetPoly = .ok initRetTy ∧
      initRetTy = e.gTy) ∧
    e.initCc = initPf.callingConvention ∧
    tbl.staticInitData e.gid = some (e.bufName, e.flagName) ∧
    (let bufAlign := if g.align.bytes > al.bytes then g.align else al
     Target.validSize T ⟨bufAlign.bytes.toNat⟩ ∧
     prog.globals.get e.bufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign } ∧
     prog.globals.get e.flagName = some { bytes := [some 0], relocations := [], align := Align.ONE }) ∧
    tbl.fnOfKey { funId := initFid, env := initEnv, inStaticInit := true, cyclicGids := cyclicGids } = some e.initFnName

inductive StaticInitAddrInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (gid : Nat) : Bool → Function → Prop where
  | inner (e : StaticInitEntry) (cyclicGids : List Nat) :
      e.gid = gid →
      StaticInitEntryOk T bundle prog tbl e cyclicGids →
      StaticInitAddrInst T bundle prog tbl gid true (let rawPtrTy : Ty := .Ptr (.Raw .None); {
        locals := (SpecMap.empty.insert ⟨mkName 0⟩ rawPtrTy).2
        args := []
        ret := ⟨mkName 0⟩
        calling_convention := .Rust
        blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := [.Assign (.Local ⟨mkName 0⟩) (.Constant (.GlobalPointer { name := e.bufName, offset := Size.ZERO }) rawPtrTy)]
          terminator := .Return
          kind := .Regular
        }).2
        start := ⟨mkName 0⟩
        implicit_writes := true
      })
  | outer (lockName : GlobalName) (targetEntry : StaticInitEntry)
      (entries : List StaticInitEntry) (cyclicGidsList : List (List Nat)) :
      tbl.staticInitLock = some lockName →
      prog.globals.get lockName = some { bytes := [some 0], relocations := [], align := Align.ONE } →
      entries.length = cyclicGidsList.length →
      (∀ p ∈ entries.zip cyclicGidsList, StaticInitEntryOk T bundle prog tbl p.1 p.2) →
      targetEntry ∈ entries →
      targetEntry.gid = gid →
      StaticInitAddrInst T bundle prog tbl gid false (buildOuterStaticInitAddrFn lockName targetEntry entries)

def IntConstExprOk (val : Int) (expectedTy : Ty) (e : ValueExpr) : Prop :=
  (∃ it, expectedTy = .Int it ∧ it.canRepresent val = true ∧ e = .Constant (.Int val) (.Int it)) ∨
  (∃ it pat, expectedTy = .PatternedPrim (.Int it) pat ∧ it.canRepresent val = true ∧
    e = .UnOp (.Cast (.Transmute expectedTy)) (.Constant (.Int val) (.Int it)))

def FnPtrExprOk (fnName : FnName) (expectedTy : Ty) (e : ValueExpr) : Prop :=
  (expectedTy = .Ptr .FnPtr ∧ e = .Constant (.FnPointer fnName) expectedTy) ∨
  (∃ pat, expectedTy = .PatternedPrim (.Ptr .FnPtr) pat ∧
    e = .UnOp (.Cast (.Transmute expectedTy)) (.Constant (.FnPointer fnName) (.Ptr .FnPtr)))

def PtrNoProvExprOk (T : Type) [Target T] (addr : Int) (expectedTy : Ty) (e : ValueExpr) : Prop :=
  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
  ((∃ pt, expectedTy = .Ptr pt ∧ pt.metaKind = .None ∧ e = .Constant (.PointerWithoutProvenance addr) expectedTy) ∨
   (∃ pt pat, expectedTy = .PatternedPrim (.Ptr pt) pat ∧ pt.metaKind = .None ∧
     e = .UnOp (.Cast (.Transmute expectedTy)) (.Constant (.PointerWithoutProvenance addr) (.Ptr pt))))

/-- Relational judgment for resolved callees (`resolveCalleeFull?` + interning). -/
inductive CalleeInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (inStaticInit : Bool) : PolyCallee → Option FnName → Prop where
  | noopDestruct (callee : PolyCallee) :
      resolveCalleeFull? T bundle env callee = .ok .noopDestruct →
      CalleeInst T bundle prog tbl env inStaticInit callee none
  | mono (callee : PolyCallee) (baseKey effKey : MonoKey) (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee = .ok (.mono baseKey) →
      effKey.funId = baseKey.funId →
      effKey.env = baseKey.env →
      (inStaticInit = false → effKey = baseKey) →
      tbl.fnOfKey effKey = some fnName →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName)
  | dynDispatch (callee : PolyCallee) (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
      (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
      (mCallTrs : List ResolvedTraitRef)
      (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
      (dynSuperPath : List Nat) (dynAssocTraitArgs : List (Option DynTraitArgKey))
      (dynNonSelfArgKey? : Option DynTraitArgKey)
      (cacheKey : DynTrampKey) (fnName : FnName) (trampFn : Function) :
      resolveCalleeFull? T bundle env callee =
        .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?) →
      buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocTraitArgs dynNonSelfArgKey? = .ok (cacheKey, none, trampFn) →
      tbl.dynTrampoline cacheKey = some fnName →
      prog.functions.get fnName = some trampFn →
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName)
  | builtinCopyClone (callee : PolyCallee) (isCloneFrom : Bool) (rSelf : ResolvedTy) (fnName : FnName) :
      resolveCalleeFull? T bundle env callee = .ok (.builtinCopyClone isCloneFrom rSelf) →
      tbl.builtinCopyClone isCloneFrom rSelf = some fnName →
      prog.functions.get fnName = some (buildBuiltinCopyCloneFn isCloneFrom rSelf) →
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName)
  | staticGlobalGetter (callee : PolyCallee) (gid : Nat) (gTy : Ty) (fnName : FnName) (gName : GlobalName) :
      resolveCalleeFull? T bundle env callee = .ok (.staticGlobalGetter gid gTy) →
      tbl.staticGetter gid gTy = some fnName →
      tbl.globalOfId gid = some gName →
      gName = ⟨mkName gid⟩ →
      prog.functions.get fnName = some (buildStaticGlobalGetterFn gid gTy) →
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName)
  | staticInitAddr (callee : PolyCallee) (gid : Nat) (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee = .ok (.staticInitAddr gid) →
      tbl.staticInitAddr gid inStaticInit = some fnName →
      prog.functions.get fnName = some fn →
      StaticInitAddrInst T bundle prog tbl gid inStaticInit fn →
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName)

/-- Relational judgment for lowered `PolyConst` (`lowerConst?`). -/
inductive ConstInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) : PolyConst → Ty → ValueExpr → Prop where
  | bool (b : Bool) (ty : Ty) :
      ConstInst T bundle prog tbl env (.Bool b) ty (.Constant (.Bool b) .Bool)
  | int (v : Int) (it : IntType) (ty : Ty) (e : ValueExpr) :
      IntConstExprOk v ty e →
      ConstInst T bundle prog tbl env (.Int v it) ty e
  | varBool (vid : Nat) (n : Int) :
      env.constArgs[vid]? = some n →
      ConstInst T bundle prog tbl env (.Var 0 vid) .Bool (.Constant (.Bool (n != 0)) .Bool)
  | varNonBool (vid : Nat) (n : Int) (ty : Ty) (e : ValueExpr) :
      ty ≠ .Bool →
      env.constArgs[vid]? = some n →
      IntConstExprOk n ty e →
      ConstInst T bundle prog tbl env (.Var 0 vid) ty e
  | sizeOf (pty : PolyTyId) (sz : Int) (ty : Ty) (e : ValueExpr) :
      resolveConstInt? T bundle env (.SizeOf pty) = .ok sz →
      IntConstExprOk sz ty e →
      ConstInst T bundle prog tbl env (.SizeOf pty) ty e
  | alignOf (pty : PolyTyId) (al : Int) (ty : Ty) (e : ValueExpr) :
      resolveConstInt? T bundle env (.AlignOf pty) = .ok al →
      IntConstExprOk al ty e →
      ConstInst T bundle prog tbl env (.AlignOf pty) ty e
  | offsetOf (adtTy : PolyTyId) (vIdx? : Option Nat) (fIdx : Nat) (off : Int) (ty : Ty) (e : ValueExpr) :
      resolveConstInt? T bundle env (.OffsetOf adtTy vIdx? fIdx) = .ok off →
      IntConstExprOk off ty e →
      ConstInst T bundle prog tbl env (.OffsetOf adtTy vIdx? fIdx) ty e
  | fnPtr (funId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (ty : Ty) (fnName : FnName) (e : ValueExpr) :
      CalleeInst T bundle prog tbl env false
        (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName) →
      FnPtrExprOk fnName ty e →
      ConstInst T bundle prog tbl env (.FnPtr funId tArgs cArgs trArgs) ty e
  | traitFnPtr (tr mid : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (selfTy? : Option PolyTyId) (ty : Ty) (fnName : FnName) (e : ValueExpr) :
      CalleeInst T bundle prog tbl env false (.Trait tr mid tArgs cArgs trArgs selfTy?) (some fnName) →
      FnPtrExprOk fnName ty e →
      ConstInst T bundle prog tbl env (.TraitFnPtr tr mid tArgs cArgs trArgs selfTy?) ty e
  | ptrNoProv (addr : Int) (ty : Ty) (e : ValueExpr) :
      PtrNoProvExprOk T addr ty e →
      ConstInst T bundle prog tbl env (.PtrNoProvenance addr) ty e
  | globalRef (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (ty : Ty) (gName : GlobalName) :
      (match bundle.globals.find? (·.id == declId) with | some g => g.isThreadLocal = false | none => true) →
      ty.metaKind = .None →
      tbl.globalOfId declId = some gName →
      gName = ⟨mkName declId⟩ →
      ConstInst T bundle prog tbl env (.GlobalRef declId tArgs cArgs) ty
        (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None))) ty))
  | vtablePtr (globalId tid : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (vtEnv : MonoEnv) (ty : Ty) (vtName : VTableName) (vt : VTable) :
      (∃ rTys mConsts rTrs,
        tArgs.mapM (resolvePoly? T bundle env · true) = .ok rTys ∧
        cArgs.mapM (resolveConstInt? T bundle env) = .ok mConsts ∧
        trArgs.mapM (resolveTraitRef? T bundle env) = .ok rTrs ∧
        vtEnv = { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }) →
      tbl.vtOfKey { globalId, env := vtEnv } = some vtName →
      prog.vtables.get vtName = some vt →
      ConstInst T bundle prog tbl env (.VTablePtr globalId tid tArgs cArgs trArgs) ty
        (.Constant (.VTablePointer vtName) ty)
  | traitVtablePtrImpl (trId tid implId : Nat) (vtEnv : MonoEnv) (ty : Ty)
      (vtGid : Nat) (vtName : VTableName) (vt : VTable) :
      resolveTraitRef? T bundle env trId = .ok (.Impl implId vtEnv.tyArgs vtEnv.constArgs vtEnv.traitArgs) →
      (∃ timpl, findTraitImpl? bundle implId = .ok timpl ∧ timpl.vtableGlobalId = some vtGid) →
      tbl.vtOfKey { globalId := vtGid, env := vtEnv } = some vtName →
      prog.vtables.get vtName = some vt →
      ConstInst T bundle prog tbl env (.TraitVTablePtr trId tid) ty (.Constant (.VTablePointer vtName) ty)
  | traitVtablePtrSynth (trId tid implId : Nat) (vtEnv : MonoEnv) (ty : Ty)
      (vtName : VTableName) (vt : VTable) :
      resolveTraitRef? T bundle env trId = .ok (.Impl implId vtEnv.tyArgs vtEnv.constArgs vtEnv.traitArgs) →
      (∃ timpl, findTraitImpl? bundle implId = .ok timpl ∧ timpl.vtableGlobalId = none) →
      tbl.synthVtOf implId vtEnv = some vtName →
      prog.vtables.get vtName = some vt →
      ConstInst T bundle prog tbl env (.TraitVTablePtr trId tid) ty (.Constant (.VTablePointer vtName) ty)
  | traitConstEvalBool (trId cid : Nat) (n : Int) :
      (∃ implId implTys implConsts implTrs timpl gref g,
        resolveTraitRef? T bundle env trId = .ok (.Impl implId implTys implConsts implTrs) ∧
        findTraitImpl? bundle implId = .ok timpl ∧
        timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
        bundle.globals.find? (·.id == gref.2.declId) = some g ∧
        g.bytes = none ∧ !g.isLocal = true ∧ g.isStdSizedTypeProp = true ∧
        evalSizedTypePropInt? T g.name implTys .Bool = some n) →
      ConstInst T bundle prog tbl env (.TraitConst trId cid) .Bool (.Constant (.Bool (n != 0)) .Bool)
  | traitConstEvalNonBool (trId cid : Nat) (ty : Ty) (n : Int) (e : ValueExpr) :
      ty ≠ .Bool →
      (∃ implId implTys implConsts implTrs timpl gref g,
        resolveTraitRef? T bundle env trId = .ok (.Impl implId implTys implConsts implTrs) ∧
        findTraitImpl? bundle implId = .ok timpl ∧
        timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
        bundle.globals.find? (·.id == gref.2.declId) = some g ∧
        g.bytes = none ∧ !g.isLocal = true ∧ g.isStdSizedTypeProp = true ∧
        evalSizedTypePropInt? T g.name implTys ty = some n) →
      IntConstExprOk n ty e →
      ConstInst T bundle prog tbl env (.TraitConst trId cid) ty e
  | traitConstGlobal (trId cid : Nat) (ty : Ty) (grefId : Nat) (gName : GlobalName) :
      (∃ implId implTys implConsts implTrs timpl gref g,
        resolveTraitRef? T bundle env trId = .ok (.Impl implId implTys implConsts implTrs) ∧
        findTraitImpl? bundle implId = .ok timpl ∧
        timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
        bundle.globals.find? (·.id == gref.2.declId) = some g ∧
        g.bytes.isSome = true ∧ grefId = gref.2.declId) →
      ty.metaKind = .None →
      tbl.globalOfId grefId = some gName →
      gName = ⟨mkName grefId⟩ →
      ConstInst T bundle prog tbl env (.TraitConst trId cid) ty
        (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None))) ty))

def PlacePoSafe (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localPolyTys : List (Nat × PolyTyId)) (allowPo : Bool) : PolyPlaceExpr → Prop
  | p@(.Field root _) =>
    bundle.hasPointeeOnly = false ∨
    ((match placeNominalKey? T bundle env localPolyTys root with
      | some rnk => isPointeeOnlyNominalKey bundle rnk = false
      | none => true) ∧
     (allowPo = true ∨ match placeNominalKey? T bundle env localPolyTys p with
      | some nnk => isPointeeOnlyNominalKey bundle nnk = false
      | none => true))
  | p@(.Index _ _) =>
    bundle.hasPointeeOnly = false ∨ allowPo = true ∨
    (match placeNominalKey? T bundle env localPolyTys p with
     | some nnk => isPointeeOnlyNominalKey bundle nnk = false
     | none => true)
  | .Downcast root _ _ =>
    bundle.hasPointeeOnly = false ∨
    (match placeNominalKey? T bundle env localPolyTys root with
     | some rnk => isPointeeOnlyNominalKey bundle rnk = false
     | none => true)
  | _ => True

mutual
  /-- Relational judgment for lowered `PolyPlaceExpr` (`lowerPlaceCore?`). -/
  inductive PlaceInstCore (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
      (localPolyTys : List (Nat × PolyTyId)) : Bool → PolyPlaceExpr → PlaceExpr → Prop where
    | local {allowPo : Bool} (id : Nat) :
        promotedSubs.find? (·.1 == id) = none →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo (.Local id) (.Local ⟨mkName id⟩)
    | localPromoted {allowPo : Bool} (id : Nat) (bufName : GlobalName) (pointeeTy : Ty) :
        promotedSubs.find? (·.1 == id) = some (id, bufName, pointeeTy) →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo
          (.Local id)
          (.Deref (.Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))) pointeeTy)
    | global {allowPo : Bool} (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
        (g : PolyGlobalDecl) (gty : Ty) (gName : GlobalName) :
        bundle.globals.find? (·.id == declId) = some g →
        g.isThreadLocal = false →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
        gty.metaKind = .None →
        tbl.globalOfId declId = some gName →
        gName = ⟨mkName declId⟩ →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo
          (.Global declId tArgs cArgs)
          (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None))) gty)
    | globalWide {allowPo : Bool} (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
        (g : PolyGlobalDecl) (gty : Ty) (gName : GlobalName)
        (pm : PolyConst) (metaVal : ValueExpr) :
        bundle.globals.find? (·.id == declId) = some g →
        g.isThreadLocal = false →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
        gty.metaKind ≠ .None →
        g.ptrMetadata? = some pm →
        ConstInst T bundle prog tbl { tyArgs := [], constArgs := [], traitArgs := [] }
          pm (gty.metaKind.ty T) metaVal →
        tbl.globalOfId declId = some gName →
        gName = ⟨mkName declId⟩ →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo
          (.Global declId tArgs cArgs)
          (.Deref (.BinOp (.ConstructWidePointer (.Raw gty.metaKind))
            (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None)))
            metaVal) gty)
    | deref {allowPo : Bool} (operand : PolyValueExpr) (pty : PolyTyId) (mOperand : ValueExpr) (mTy : Ty) :
        ValueInst T bundle prog tbl env promotedSubs localPolyTys operand mOperand →
        (resolvePoly? T bundle env pty allowPo).map (·.ty) = .ok mTy →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo (.Deref operand pty) (.Deref mOperand mTy)
    | field {allowPo : Bool} (root : PolyPlaceExpr) (field : Nat) (mRoot : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo root mRoot →
        PlacePoSafe T bundle env localPolyTys allowPo (.Field root field) →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo (.Field root field) (.Field mRoot (Int.ofNat field))
    | index {allowPo : Bool} (root : PolyPlaceExpr) (index : PolyValueExpr) (mRoot : PlaceExpr) (mIdx : ValueExpr) :
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo root mRoot →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys index mIdx →
        PlacePoSafe T bundle env localPolyTys allowPo (.Index root index) →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo (.Index root index) (.Index mRoot mIdx)
    | downcast {allowPo : Bool} (root : PolyPlaceExpr) (adtId variantIdx : Nat) (mRoot : PlaceExpr) (disc : Int) :
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo root mRoot →
        PlacePoSafe T bundle env localPolyTys allowPo (.Downcast root adtId variantIdx) →
        variantDiscriminant? bundle adtId variantIdx = .ok disc →
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys allowPo (.Downcast root adtId variantIdx) (.Downcast mRoot disc)

  inductive ValueListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
      (localPolyTys : List (Nat × PolyTyId)) : List PolyValueExpr → List ValueExpr → Prop where
    | nil : ValueListInst T bundle prog tbl env promotedSubs localPolyTys [] []
    | cons (v : PolyValueExpr) (vs : List PolyValueExpr) (mv : ValueExpr) (mvs : List ValueExpr) :
        ValueInst T bundle prog tbl env promotedSubs localPolyTys v mv →
        ValueListInst T bundle prog tbl env promotedSubs localPolyTys vs mvs →
        ValueListInst T bundle prog tbl env promotedSubs localPolyTys (v :: vs) (mv :: mvs)

  /-- Relational judgment for lowered `PolyValueExpr` (`lowerValue?`). -/
  inductive ValueInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
      (localPolyTys : List (Nat × PolyTyId)) : PolyValueExpr → ValueExpr → Prop where
    | constantEnumInt (disc : Int) (it : IntType) (pty : PolyTyId)
        (variants : SpecMap Int Variant) (dt : IntType) (d : Discriminator) (sz : Size) (al : Align) (var : Variant) :
        resolvePolyTy? T bundle env pty = .ok (.Enum variants dt d sz al) →
        variants.get disc = some var →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Constant (.Int disc it) pty)
          (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al))
    | constantEnumVar (vid : Nat) (disc : Int) (pty : PolyTyId)
        (variants : SpecMap Int Variant) (dt : IntType) (d : Discriminator) (sz : Size) (al : Align) (var : Variant) :
        resolvePolyTy? T bundle env pty = .ok (.Enum variants dt d sz al) →
        env.constArgs[vid]? = some disc →
        variants.get disc = some var →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Constant (.Var 0 vid) pty)
          (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al))
    | constantUnitInt (v : Int) (it : IntType) (pty : PolyTyId) (hl : TupleHeadLayout) (ut : Option Ty) :
        resolvePolyTy? T bundle env pty = .ok (.Tuple [] hl ut) →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Constant (.Int v it) pty) (.Tuple [] (.Tuple [] hl ut))
    | constantUnitVar (depth vid : Nat) (pty : PolyTyId) (hl : TupleHeadLayout) (ut : Option Ty) :
        resolvePolyTy? T bundle env pty = .ok (.Tuple [] hl ut) →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Constant (.Var depth vid) pty) (.Tuple [] (.Tuple [] hl ut))
    | constant (c : PolyConst) (pty : PolyTyId) (mTy : Ty) (mv : ValueExpr) :
        resolvePolyTy? T bundle env pty = .ok mTy →
        (((∀ variants dt d sz al, mTy ≠ .Enum variants dt d sz al) ∧
          (∀ hl ut, mTy ≠ .Tuple [] hl ut)) ∨
         ((∀ v it, c ≠ .Int v it) ∧ (∀ depth vid, c ≠ .Var depth vid))) →
        ConstInst T bundle prog tbl env c mTy mv →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Constant c pty) mv
    | tuple (elems : List PolyValueExpr) (pty : PolyTyId) (mElems : List ValueExpr) (mTy : Ty) :
        resolvePolyTy? T bundle env pty = .ok mTy →
        ValueListInst T bundle prog tbl env promotedSubs localPolyTys elems mElems →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Tuple elems pty) (.Tuple mElems mTy)
    | repeat (val : PolyValueExpr) (count : PolyConst) (pty : PolyTyId) (mVal : ValueExpr) (n : Int) (mTy : Ty) :
        resolvePolyTy? T bundle env pty = .ok mTy →
        resolveConstInt? T bundle env count = .ok n →
        0 ≤ n →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys val mVal →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Repeat val count pty)
          (.Tuple (List.replicate n.toNat mVal) mTy)
    | union (field : Nat) (expr : PolyValueExpr) (unionTy : PolyTyId) (mExpr : ValueExpr) (mTy : Ty) :
        resolvePolyTy? T bundle env unionTy = .ok mTy →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys expr mExpr →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Union field expr unionTy) (.Union (Int.ofNat field) mExpr mTy)
    | variantTuple (adtId variantIdx : Nat) (elems : List PolyValueExpr) (enumTy pty : PolyTyId)
        (mEnumTy variantTy : Ty) (disc : Int) (mElems : List ValueExpr) :
        resolvePolyTy? T bundle env enumTy = .ok mEnumTy →
        variantDiscriminant? bundle adtId variantIdx = .ok disc →
        (∃ variants dt d sz al var, mEnumTy = .Enum variants dt d sz al ∧ variants.get disc = some var ∧ variantTy = var.ty) →
        ValueListInst T bundle prog tbl env promotedSubs localPolyTys elems mElems →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Variant adtId variantIdx (.Tuple elems pty) enumTy)
          (.Variant disc (.Tuple mElems variantTy) mEnumTy)
    | variantOther (adtId variantIdx : Nat) (data : PolyValueExpr) (enumTy : PolyTyId)
        (mEnumTy : Ty) (disc : Int) (mData : ValueExpr) :
        (∀ elems pty, data ≠ .Tuple elems pty) →
        resolvePolyTy? T bundle env enumTy = .ok mEnumTy →
        variantDiscriminant? bundle adtId variantIdx = .ok disc →
        (∃ variants dt d sz al var, mEnumTy = .Enum variants dt d sz al ∧ variants.get disc = some var) →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys data mData →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Variant adtId variantIdx data enumTy)
          (.Variant disc mData mEnumTy)
    | getDiscriminant (place : PolyPlaceExpr) (placeTy? : Option PolyTyId) (mPlace : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys false place mPlace →
        (placeTy? = none ∨ ∃ ptId variants dt d sz al,
          placeTy? = some ptId ∧ resolvePolyTy? T bundle env ptId = .ok (.Enum variants dt d sz al)) →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.GetDiscriminant place placeTy?) (.GetDiscriminant mPlace)
    | getDiscriminantNonEnum (place : PolyPlaceExpr) (ptId : PolyTyId) (mPt : Ty) (mPlace : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys false place mPlace →
        resolvePolyTy? T bundle env ptId = .ok mPt →
        (∀ variants dt d sz al, mPt ≠ .Enum variants dt d sz al) →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.GetDiscriminant place (some ptId))
          (.Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }))
    | load (place : PolyPlaceExpr) (mPlace : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys false place mPlace →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.Load place) (.Load mPlace)
    | addrOf (target : PolyPlaceExpr) (ptrTy : PolyTyId) (mTarget : PlaceExpr) (pt : PtrType) :
        PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys true target mTarget →
        resolvePolyTy? T bundle env ptrTy = .ok (.Ptr pt) →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.AddrOf target ptrTy) (.AddrOf mTarget pt)
    | unOp (op : PolyUnOp) (operand : PolyValueExpr) (mOperand res : ValueExpr) :
        ValueInst T bundle prog tbl env promotedSubs localPolyTys operand mOperand →
        lowerUnOpExpr? T bundle env op mOperand = .ok res →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.UnOp op operand) res
    | binOp (op : PolyBinOp) (left right : PolyValueExpr) (mLeft mRight res : ValueExpr) :
        ValueInst T bundle prog tbl env promotedSubs localPolyTys left mLeft →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys right mRight →
        lowerBinOpExpr? T bundle env op mLeft mRight = .ok res →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.BinOp op left right) res
    | sizeOf (pty : PolyTyId) (sz : Int) (usizeIt : IntType) :
        resolveConstInt? T bundle env (.SizeOf pty) = .ok sz →
        usizeIt = IntType.usizeTy T →
        usizeIt.canRepresent sz = true →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.SizeOf pty) (.Constant (.Int sz) (.Int usizeIt))
    | alignOf (pty : PolyTyId) (al : Int) (usizeIt : IntType) :
        resolveConstInt? T bundle env (.AlignOf pty) = .ok al →
        usizeIt = IntType.usizeTy T →
        usizeIt.canRepresent al = true →
        ValueInst T bundle prog tbl env promotedSubs localPolyTys (.AlignOf pty) (.Constant (.Int al) (.Int usizeIt))
end

abbrev PlaceInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (localPolyTys : List (Nat × PolyTyId)) :=
  PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys false

inductive ArgInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (localPolyTys : List (Nat × PolyTyId)) : PolyArgumentExpr → ArgumentExpr → Prop where
  | byValue (v : PolyValueExpr) (mv : ValueExpr) :
      ValueInst T bundle prog tbl env promotedSubs localPolyTys v mv →
      ArgInst T bundle prog tbl env promotedSubs localPolyTys (.ByValue v) (.ByValue mv)
  | inPlace (p : PolyPlaceExpr) (mp : PlaceExpr) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys p mp →
      ArgInst T bundle prog tbl env promotedSubs localPolyTys (.InPlace p) (.InPlace mp)

inductive StmtInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (localPolyTys : List (Nat × PolyTyId)) : PolyStatement → Statement → Prop where
  | assign (dest : PolyPlaceExpr) (src : PolyValueExpr) (mDest : PlaceExpr) (mSrc : ValueExpr) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys dest mDest →
      ValueInst T bundle prog tbl env promotedSubs localPolyTys src mSrc →
      StmtInst T bundle prog tbl env promotedSubs localPolyTys (.Assign dest src) (.Assign mDest mSrc)
  | placeMention (p : PolyPlaceExpr) (mP : PlaceExpr) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys p mP →
      StmtInst T bundle prog tbl env promotedSubs localPolyTys (.PlaceMention p) (.PlaceMention mP)
  | setDiscriminant (dest : PolyPlaceExpr) (adtId variantIdx : Nat) (mDest : PlaceExpr) (disc : Int) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys dest mDest →
      variantDiscriminant? bundle adtId variantIdx = .ok disc →
      StmtInst T bundle prog tbl env promotedSubs localPolyTys (.SetDiscriminant dest adtId variantIdx) (.SetDiscriminant mDest disc)
  | validate (p : PolyPlaceExpr) (fnEntry : Bool) (mP : PlaceExpr) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys p mP →
      StmtInst T bundle prog tbl env promotedSubs localPolyTys (.Validate p fnEntry) (.Validate mP fnEntry)
  | deinit (p : PolyPlaceExpr) (mP : PlaceExpr) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys p mP →
      StmtInst T bundle prog tbl env promotedSubs localPolyTys (.Deinit p) (.Deinit mP)
  | storageLive (loc : Nat) :
      StmtInst T bundle prog tbl env promotedSubs localPolyTys (.StorageLive loc) (.StorageLive ⟨mkName loc⟩)
  | storageDead (loc : Nat) :
      StmtInst T bundle prog tbl env promotedSubs localPolyTys (.StorageDead loc) (.StorageDead ⟨mkName loc⟩)

/-- Relational judgment for lowered statement lists (`instantiatePolyFunction?`),
    allowing non-enum `GetDiscriminant` `PlaceMention` prepends, `IntWithOverflow` /
    `GetDiscriminant` rewrites, promoted `StorageLive`/`StorageDead` elision, and
    `!tyNeedsValidate` non-entry local `Validate` elision. -/
inductive StmtListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (localPolyTys : List (Nat × PolyTyId)) (fnLocals : SpecMap LocalName Ty) :
    List PolyStatement → List Statement → Prop where
  | nil : StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals [] []
  | cons (s : PolyStatement) (ss : List PolyStatement) (ms : Statement) (mss : List Statement) :
      StmtInst T bundle prog tbl env promotedSubs localPolyTys s ms →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals (s :: ss) (ms :: mss)
  | prependMention (p : PolyPlaceExpr) (mP : PlaceExpr) (ss : List PolyStatement) (mss : List Statement) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys p mP →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss (.PlaceMention mP :: mss)
  | skipPromotedLive (loc : Nat) (ss : List PolyStatement) (mss : List Statement) :
      promotedSubs.any (·.1 == loc) = true →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals (.StorageLive loc :: ss) mss
  | skipPromotedDead (loc : Nat) (ss : List PolyStatement) (mss : List Statement) :
      promotedSubs.any (·.1 == loc) = true →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals (.StorageDead loc :: ss) mss
  | skipNoSafePtrValidate (lid : Nat) (lty : Ty) (ss : List PolyStatement) (mss : List Statement) :
      fnLocals.get ⟨mkName lid⟩ = some lty →
      (!tyNeedsValidate lty) = true →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals (.Validate (.Local lid) false :: ss) mss
  | assignIntWithOverflowSwap (dest : PolyPlaceExpr) (iop : IntBinOpWithOverflow) (l r : PolyValueExpr)
      (mDest : PlaceExpr) (mLeft mRight : ValueExpr) (destTy woTy : Ty) (it : IntType)
      (tmpLoc : LocalName) (ss : List PolyStatement) (mss : List Statement) :
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys dest mDest →
      ValueInst T bundle prog tbl env promotedSubs localPolyTys l mLeft →
      ValueInst T bundle prog tbl env promotedSubs localPolyTys r mRight →
      destTy = .Tuple [(_, .Bool), (_, .Int it)] _ none →
      it.withOverflow? T = some woTy →
      fnLocals.get tmpLoc = some woTy →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals
        (.Assign dest (.BinOp (.IntWithOverflow iop) l r) :: ss)
        (.StorageLive tmpLoc ::
         .Assign (.Local tmpLoc) (.BinOp (.IntWithOverflow iop) mLeft mRight) ::
         .Assign mDest (.Tuple [.Load (.Field (.Local tmpLoc) 1), .Load (.Field (.Local tmpLoc) 0)] destTy) ::
         .StorageDead tmpLoc :: mss)
  | assignDiscrCast (dest place : PolyPlaceExpr) (ptId : PolyTyId) (mDest mPlace : PlaceExpr)
      (variants : SpecMap Int Variant) (enumDiscTy destIt : IntType) (d : Discriminator) (sz : Size) (al : Align)
      (ss : List PolyStatement) (mss : List Statement) :
      resolvePolyTy? T bundle env ptId = .ok (.Enum variants enumDiscTy d sz al) →
      destIt ≠ enumDiscTy →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys dest mDest →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys place mPlace →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals
        (.Assign dest (.GetDiscriminant place (some ptId)) :: ss)
        (.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)) :: mss)
  | assignDiscrNonEnumUnit (dest place : PolyPlaceExpr) (ptId : PolyTyId) (mPt : Ty) (mDest : PlaceExpr)
      (ss : List PolyStatement) (mss : List Statement) :
      resolvePolyTy? T bundle env ptId = .ok mPt →
      (∀ variants dt d sz al, mPt ≠ .Enum variants dt d sz al) →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys dest mDest →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals
        (.Assign dest (.GetDiscriminant place (some ptId)) :: ss)
        (.Assign mDest (.Tuple [] unitTy) :: mss)
  | assignDiscrNonEnumInt (dest place : PolyPlaceExpr) (ptId : PolyTyId) (mPt : Ty) (mDest : PlaceExpr)
      (destIt : IntType) (ss : List PolyStatement) (mss : List Statement) :
      resolvePolyTy? T bundle env ptId = .ok mPt →
      (∀ variants dt d sz al, mPt ≠ .Enum variants dt d sz al) →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys dest mDest →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss mss →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals
        (.Assign dest (.GetDiscriminant place (some ptId)) :: ss)
        (.Assign mDest (.Constant (.Int 0) (.Int destIt)) :: mss)

/-- Relational judgment for lowered `PolyTerminator` (`lowerTerm?` + `.Drop` + `noopDestruct`),
    returning `(tailStmts, terminator, extraBlocks)`. -/
inductive TermInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (localPolyTys : List (Nat × PolyTyId)) (inStaticInit : Bool) (blkKind : BbKind)
    (fnBlocks : SpecMap BbName BasicBlock) (fnLocals : SpecMap LocalName Ty) :
    PolyTerminator → List Statement → Terminator → Prop where
  | goto (bid : Nat) :
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Goto bid) [] (.Goto ⟨mkName bid⟩)
  | switch (val : PolyValueExpr) (cases : List (Int × Nat)) (fb : Nat) (mVal : ValueExpr) (cmap : SpecMap Int BbName) :
      ValueInst T bundle prog tbl env promotedSubs localPolyTys val mVal →
      cmap = cases.foldl (fun m (k, bid) => (m.insert k ⟨mkName bid⟩).2) SpecMap.empty →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Switch val cases fb) [] (.Switch mVal cmap ⟨mkName fb⟩)
  | unreachable :
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        .Unreachable [] .Unreachable
  | intrinsic (intr : PolyIntrinsicOp) (args : List PolyValueExpr) (ret : PolyPlaceExpr)
      (nextOpt : Option Nat) (mArgs : List ValueExpr) (mRet : PlaceExpr) :
      ValueListInst T bundle prog tbl env promotedSubs localPolyTys args mArgs →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys ret mRet →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Intrinsic intr args ret nextOpt) []
        (.Intrinsic intr.toMini mArgs mRet (nextOpt.map (fun b => ⟨mkName b⟩)))
  | callNoopDestruct (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat) (extraStmts : List Statement) (mRet : PlaceExpr) (t : Terminator) :
      CalleeInst T bundle prog tbl env inStaticInit callee none →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys ret mRet →
      (∃ mPlaceStmts mAssignStmts,
        extraStmts = mPlaceStmts ++ mAssignStmts ∧
        ((mPlaceStmts = []) ∨
         (∃ p mP, args = [.ByValue (.AddrOf p _)] ∧
           PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys true p mP ∧
           mPlaceStmts = [.PlaceMention mP])) ∧
        (mAssignStmts = [] ∨ mAssignStmts = [.Assign mRet (.Tuple [] unitTy)])) →
      t = (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable) →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Call callee cc args ret nextOpt unwindOpt) extraStmts t
  | call (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat)
      (fnName : FnName) (mArgs : List ArgumentExpr) (mRet : PlaceExpr) :
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName) →
      ListRel (ArgInst T bundle prog tbl env promotedSubs localPolyTys) args mArgs →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys ret mRet →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Call callee cc args ret nextOpt unwindOpt) []
        (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
          (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)))
  | callDynByVal (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat)
      (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
      (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
      (mCallTrs : List ResolvedTraitRef)
      (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
      (dynSuperPath : List Nat) (dynAssocTraitArgs : List (Option DynTraitArgKey))
      (dynNonSelfArgKey? : Option DynTraitArgKey)
      (cacheKey : DynTrampKey) (fnName : FnName) (rawRecvTy : PtrType) (trampFn : Function)
      (recvPlace : PlaceExpr) (rest : List ArgumentExpr) (mRet : PlaceExpr) :
      resolveCalleeFull? T bundle env callee =
        .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?) →
      buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocTraitArgs dynNonSelfArgKey? = .ok (cacheKey, some rawRecvTy, trampFn) →
      tbl.dynTrampoline cacheKey = some fnName →
      prog.functions.get fnName = some trampFn →
      ListRel (ArgInst T bundle prog tbl env promotedSubs localPolyTys) args (.InPlace recvPlace :: rest) →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys ret mRet →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Call callee cc args ret nextOpt unwindOpt) []
        (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc
          (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest) mRet
          (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)))
  | callIndirect (fnVal : PolyValueExpr) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat)
      (mFnVal : ValueExpr) (mArgs : List ArgumentExpr) (mRet : PlaceExpr) :
      ValueInst T bundle prog tbl env promotedSubs localPolyTys fnVal mFnVal →
      ListRel (ArgInst T bundle prog tbl env promotedSubs localPolyTys) args mArgs →
      PlaceInst T bundle prog tbl env promotedSubs localPolyTys ret mRet →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.CallIndirect fnVal cc args ret nextOpt unwindOpt) []
        (.Call mFnVal cc mArgs mRet
          (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)))
  | dropNoop (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (rc : ResolvedCallee) (mPlace : PlaceExpr) :
      resolveCalleeFull? T bundle env callee = .ok rc →
      dropCalleeNeedsDrop? T bundle env callee rc = .ok false →
      PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys true place mPlace →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads)
        (.PlaceMention mPlace ::
          ((placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩))
        (.Goto ⟨mkName nextBlock⟩)
  | dropDirect (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (rc : ResolvedCallee) (fnName : FnName) (mk : PointerMetaKind)
      (mPlace : PlaceExpr) (retLoc : LocalName) (afterBb : BbName) (uwBb? : Option BbName) :
      resolveCalleeFull? T bundle env callee = .ok rc →
      dropCalleeNeedsDrop? T bundle env callee rc = .ok true →
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName) →
      resolveMetaKind? T bundle env ty = .ok mk →
      PlaceInstCore T bundle prog tbl env promotedSubs localPolyTys true place mPlace →
      fnLocals.get retLoc = some unitTy →
      (let deadStmts := .StorageDead retLoc ::
        ((placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩)
       fnBlocks.get afterBb = some { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind } ∧
       match unwindBlock, uwBb? with
       | none, none => True
       | some u, some uwBb =>
         ∃ uwKind, fnBlocks.get uwBb = some { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwKind }
       | _, _ => False) →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads)
        [.StorageLive retLoc]
        (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
          [.ByValue (.AddrOf mPlace (.Raw mk))] (.Local retLoc) (some afterBb) uwBb?)
  | dropStaged (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (rc : ResolvedCallee) (fnName : FnName) (mTy : Ty) (mSz : Size) (rawPtrTy : PtrType)
      (tmpLoc retLoc : LocalName) (stageStmts : List Statement)
      (afterBb : BbName) (uwBb? : Option BbName) :
      resolveCalleeFull? T bundle env callee = .ok rc →
      dropCalleeNeedsDrop? T bundle env callee rc = .ok true →
      CalleeInst T bundle prog tbl env inStaticInit callee (some fnName) →
      resolvePolyTy? T bundle env ty = .ok mTy →
      (∃ al, mTy.layout? T = some (.Sized mSz al)) →
      rawPtrTy = .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind) →
      fnLocals.get tmpLoc = some mTy →
      fnLocals.get retLoc = some unitTy →
      (let valStmts := if tyNeedsValidate mTy then [Statement.Validate (.Local tmpLoc) false] else []
       ∃ stageLoadExpr deinitStmts,
         stageStmts = [.StorageLive tmpLoc, .Assign (.Local tmpLoc) stageLoadExpr] ++ deinitStmts ++ valStmts ++ [.StorageLive retLoc] ∧
         ((packedSub? = none ∧
           ∃ mPlace, PlaceInst T bundle prog tbl env promotedSubs localPolyTys place mPlace ∧
             stageLoadExpr = .Load mPlace ∧
             deinitStmts = [.Deinit (.Deref (.AddrOf mPlace (.Raw .None)) (.Array (.Int u8IntTy) mSz.bytes))]) ∨
          (∃ base fromIdx count mBase,
            packedSub? = some (base, fromIdx, count) ∧
            PlaceInst T bundle prog tbl env promotedSubs localPolyTys base mBase ∧
            (let usizeTy : Ty := .Int (IntType.usizeTy T)
             let elemPlaces := (List.range count).map fun i =>
               PlaceExpr.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy)
             stageLoadExpr = .Tuple (elemPlaces.map ValueExpr.Load) mTy ∧
             deinitStmts = match mTy with
               | .Array elemTy _ =>
                 match elemTy.layout? T with
                 | some (.Sized elemSz _) =>
                   elemPlaces.map fun ep => Statement.Deinit (.Deref (.AddrOf ep (.Raw .None)) (.Array (.Int u8IntTy) elemSz.bytes))
                 | _ => []
               | _ => [])))) →
      (let deadStmts := .StorageDead tmpLoc :: .StorageDead retLoc ::
        ((placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩)
       fnBlocks.get afterBb = some { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind } ∧
       match unwindBlock, uwBb? with
       | none, none => True
       | some u, some uwBb =>
         ∃ uwKind, fnBlocks.get uwBb = some { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwKind }
       | _, _ => False) →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads)
        stageStmts
        (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
          [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc) (some afterBb) uwBb?)
  | «return» :
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals .Return [] .Return
  | startUnwind (payload : PolyValueExpr) (ub : Nat) (mPay : ValueExpr) :
      ValueInst T bundle prog tbl env promotedSubs localPolyTys payload mPay →
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.StartUnwind payload ub) [] (.StartUnwind mPay ⟨mkName ub⟩)
  | stopUnwind (nb : Nat) :
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        (.StopUnwind nb) [] (.StopUnwind ⟨mkName nb⟩)
  | resumeUnwind :
      TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
        .ResumeUnwind [] .ResumeUnwind

structure BlockInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (localPolyTys : List (Nat × PolyTyId)) (inStaticInit : Bool)
    (fnBlocks : SpecMap BbName BasicBlock) (fnLocals : SpecMap LocalName Ty)
    (pbb : PolyBasicBlock) (bb : BasicBlock) : Prop where
  stmts_split : ∃ (preStmts : List Statement) (mentionPlaces : List PlaceExpr) (termStmts : List Statement),
    bb.statements = preStmts ++ (mentionPlaces.map Statement.PlaceMention) ++ termStmts ∧
    StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals pbb.statements preStmts ∧
    (∀ mp ∈ mentionPlaces, ∃ p, PlaceInst T bundle prog tbl env promotedSubs localPolyTys p mp) ∧
    TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit pbb.kind fnBlocks fnLocals
      pbb.terminator termStmts bb.terminator
  kind_eq : bb.kind = pbb.kind

def PromotedSubsOk (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (pf : PolyFunction) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty)) : Prop :=
  if pf.constInitKind == .None then promotedSubs = []
  else
    (∀ targetLoc ptPolyId, (targetLoc, ptPolyId) ∈ pf.promotedLocals →
      ∃ bufName pointeeTy sz al,
        (targetLoc, bufName, pointeeTy) ∈ promotedSubs ∧
        resolvePolyTy? T bundle env ptPolyId = .ok pointeeTy ∧
        pointeeTy.layout? T = some (.Sized sz al) ∧
        prog.globals.get bufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∧
    (∀ targetLoc bufName pointeeTy, (targetLoc, bufName, pointeeTy) ∈ promotedSubs →
      ∃ ptPolyId, (targetLoc, ptPolyId) ∈ pf.promotedLocals ∧
        resolvePolyTy? T bundle env ptPolyId = .ok pointeeTy)

structure StandardFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (inStaticInit : Bool) (fn : Function) : Prop where
  args_eq   : fn.args = pf.args.map (fun id => ⟨mkName id⟩)
  ret_eq    : fn.ret = ⟨mkName pf.ret⟩
  start_eq  : fn.start = ⟨mkName pf.start⟩
  cc_eq     : fn.calling_convention = pf.callingConvention
  iw_eq     : fn.implicit_writes = pf.implicitWrites
  prom_ok   : PromotedSubsOk T bundle prog pf env promotedSubs
  locals_ok : ∀ (lid : Nat) (pty : PolyTyId), (lid, pty) ∈ pf.locals → ∃ rty,
    resolvePoly? T bundle env pty false = .ok rty ∧
    fn.locals.get ⟨mkName lid⟩ = some rty.ty
  blocks_ok : ∀ (bid : Nat) (pbb : PolyBasicBlock), (bid, pbb) ∈ pf.blocks → ∃ bb,
    fn.blocks.get ⟨mkName bid⟩ = some bb ∧
    BlockInst T bundle prog tbl env promotedSubs pf.locals inStaticInit fn.blocks fn.locals pbb bb

/-! ## Section 4: `SpecialOpFunInst`, `GlobalInst`, `VTableInst`, and `MonoInst` -/

def tyZeroValidSimple (T : Type) [Target T] (ty : Ty) (fuel : Nat := 128) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if tyLayoutInhabited ty == false then false
    else match ty with
    | .Int _ | .Bool | .Union _ _ _ _ => true
    | .Ptr (.Raw .None) | .Ptr (.Raw .ElementCount) => true
    | .Ptr _ => false
    | .PatternedPrim inner pat =>
      tyZeroValidSimple T inner fuel' &&
      match pat with
      | .PatternedPtrNonNull => false
      | .PatternedInt niches => !(niches.any fun (lo, hi) => lo ≤ 0 && 0 < hi)
    | .Array _ _ => true
    | .Tuple fields _ none => fields.all fun (_, fty) => tyZeroValidSimple T fty fuel'
    | _ => false
termination_by structural fuel

inductive SpecialOpBody (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv)
    (baseLocals : SpecMap LocalName Ty) (argTys : List Ty) (retTy : Ty)
    (valStmts : List Statement) : String → SpecMap LocalName Ty → SpecMap BbName BasicBlock → Prop where
  | isValStaticallyKnown :
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "is_val_statically_known" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool false) .Bool)]
          terminator := .Return
          kind := .Regular
        }).2
  | joinHandleDrop :
      retTy = unitTy →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "std::thread::join_handle_drop" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] unitTy)]
          terminator := .Return
          kind := .Regular
        }).2
  | needsDrop (sop : String) (tyArg : ResolvedTy) (needsDropVal : Bool) :
      (sop == "needs_drop" || sop.startsWith "needs_drop:") = true →
      env.tyArgs.head? = some tyArg →
      (let destructIdx? : Option Nat := if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
       match destructIdx?.bind (env.traitArgs[·]?) with
       | some dRef =>
         destructRefNeedsDrop? T bundle dRef = .ok needsDropVal ∨
         (∃ err tid assocs isCopyClone,
           destructRefNeedsDrop? T bundle dRef = .error err ∧
           dRef = .Builtin tid assocs isCopyClone ∧
           !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false)
       | none =>
         !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false) →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts sop baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool needsDropVal) .Bool)]
          terminator := .Return
          kind := .Regular
        }).2
  | assertZeroValidAbort (tyArg : ResolvedTy) :
      env.tyArgs.head? = some tyArg →
      tyArg.isPointeeOnly = false →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "assert_zero_valid" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts
          terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none
          kind := .Regular
        }).2
  | assertZeroValidPass (tyArg : ResolvedTy) :
      env.tyArgs.head? = some tyArg →
      tyArg.isPointeeOnly = false →
      tyZeroValidSimple T tyArg.ty = true →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "assert_zero_valid" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)]
          terminator := .Return
          kind := .Regular
        }).2
  | assertInhabited (tyArg : ResolvedTy) (inhabited : Bool) :
      env.tyArgs.head? = some tyArg →
      tyArg.isPointeeOnly = false →
      inhabited = tyLayoutInhabited tyArg.ty →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "assert_inhabited" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ (
          if inhabited then
            { statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)]
              terminator := .Return, kind := .Regular }
          else
            { statements := valStmts
              terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none, kind := .Regular })).2
  | atomicFence :
      (env.constArgs = [] ∨ ∃ ord, env.constArgs = [ord] ∧ (ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4)) →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "atomic:fence" baseLocals
        (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)]
          terminator := .Return, kind := .Regular
        }).2
  | atomicLoad (ptrId : Nat) (ptrTy : Ty) :
      pf.args = [ptrId] → argTys = [ptrTy] →
      (env.constArgs = [] ∨ (∃ ord, env.constArgs = [ord] ∧ (ord = 0 ∨ ord = 2 ∨ ord = 4)) ∨
        (∃ ord, env.constArgs = [ord, 0] ∧ (ord = 0 ∨ ord = 2 ∨ ord = 4))) →
      isAtomicScalarOrThinPtrTy retTy = true →
      checkAtomicSize? T retTy "atomic_load" = .ok () →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "atomic:load" baseLocals
        ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2
  | atomicStore (ptrId valId : Nat) (ptrTy valTy : Ty) :
      pf.args = [ptrId, valId] → argTys = [ptrTy, valTy] →
      (env.constArgs = [] ∨ (∃ ord, env.constArgs = [ord] ∧ (ord = 0 ∨ ord = 1 ∨ ord = 4)) ∨
        (∃ ord, env.constArgs = [ord, 0] ∧ (ord = 0 ∨ ord = 1 ∨ ord = 4))) →
      isAtomicScalarOrThinPtrTy valTy = true →
      checkAtomicSize? T valTy "atomic_store" = .ok () →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts "atomic:store" baseLocals
        ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts
          terminator := .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
            (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2
  | atomicCasLoop (sop : String) (ptrId valId : Nat) (ptrTy : Ty) (it : IntType)
      (maxLid : Nat) (nextVal : ValueExpr) :
      (sop = "atomic:xadd" ∨ sop = "atomic:xsub" ∨ sop = "atomic:xchg" ∨
       sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor" ∨ sop = "atomic:nand") →
      pf.args = [ptrId, valId] → argTys = [ptrTy, .Int it] → retTy = .Int it →
      (env.constArgs = [] ∨ ∃ ord, env.constArgs = [ord] ∧ 0 ≤ ord ∧ ord ≤ 4) →
      checkAtomicSize? T (.Int it) sop = .ok () →
      maxLid = pf.locals.foldl (fun m p => max m p.1) 0 →
      nextVal = (match sop with
        | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | "atomic:xchg" => .Load (.Local ⟨mkName valId⟩)
        | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
        | "atomic:nand" =>
          let uIt : IntType := { signed := .Unsigned, size := it.size }
          if it.signed == .Signed then
            .UnOp (.Cast (.IntToInt it)) (.UnOp (.Int .BitNot) (.BinOp (.Int .BitAnd)
              (.UnOp (.Cast (.IntToInt uIt)) (.Load (.Local ⟨mkName (maxLid + 1)⟩)))
              (.UnOp (.Cast (.IntToInt uIt)) (.Load (.Local ⟨mkName valId⟩)))))
          else .UnOp (.Int .BitNot) (.BinOp (.Int .BitAnd) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩)))
        | _ => .BinOp (.Int .BitXor) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))) →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts sop
        ((((baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2.insert ⟨mkName (maxLid + 2)⟩ (.Int it)).2.insert
          ⟨mkName (maxLid + 3)⟩ (.Int it)).2)
        (((((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩, .StorageLive ⟨mkName (maxLid + 2)⟩, .StorageLive ⟨mkName (maxLid + 3)⟩]
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) nextVal]
          terminator := .Intrinsic .AtomicCompareExchange
            [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName (maxLid + 1)⟩), .Load (.Local ⟨mkName (maxLid + 3)⟩)]
            (.Local ⟨mkName (maxLid + 2)⟩) (some ⟨mkName 2⟩)
          kind := .Regular
        }).2.insert ⟨mkName 2⟩ {
          statements := []
          terminator := .Switch
            (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
              (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 2)⟩)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))))
            ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩
          kind := .Regular
        }).2.insert ⟨mkName 3⟩ {
          statements := [.Assign (.Local ⟨mkName (maxLid + 1)⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩))]
          terminator := .Goto ⟨mkName 1⟩
          kind := .Regular
        }).2.insert ⟨mkName 4⟩ {
          statements := [
            .Assign (.Local ⟨mkName pf.ret⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩)),
            .StorageDead ⟨mkName (maxLid + 1)⟩, .StorageDead ⟨mkName (maxLid + 2)⟩, .StorageDead ⟨mkName (maxLid + 3)⟩
          ]
          terminator := .Return
          kind := .Regular
        }).2
  | atomicMinMax (sop : String) (ptrId valId : Nat) (ptrTy : Ty) (it : IntType)
      (maxLid : Nat) (cmpIt : IntType) (curCmp valCmp cmpExpr : ValueExpr) :
      (sop = "atomic:max" ∨ sop = "atomic:umax" ∨ sop = "atomic:min" ∨ sop = "atomic:umin") →
      pf.args = [ptrId, valId] → argTys = [ptrTy, .Int it] → retTy = .Int it →
      (env.constArgs = [] ∨ ∃ ord, env.constArgs = [ord] ∧ 0 ≤ ord ∧ ord ≤ 4) →
      checkAtomicSize? T (.Int it) sop = .ok () →
      maxLid = pf.locals.foldl (fun m p => max m p.1) 0 →
      cmpIt = { signed := if sop == "atomic:umax" || sop == "atomic:umin" then .Unsigned else .Signed, size := it.size } →
      curCmp = (if it.signed == cmpIt.signed then .Load (.Local ⟨mkName (maxLid + 1)⟩)
                else .UnOp (.Cast (.IntToInt cmpIt)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))) →
      valCmp = (if it.signed == cmpIt.signed then .Load (.Local ⟨mkName valId⟩)
                else .UnOp (.Cast (.IntToInt cmpIt)) (.Load (.Local ⟨mkName valId⟩))) →
      cmpExpr = (if sop == "atomic:max" || sop == "atomic:umax" then .BinOp (.Rel .Lt) curCmp valCmp
                 else .BinOp (.Rel .Lt) valCmp curCmp) →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts sop
        ((((baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2.insert ⟨mkName (maxLid + 2)⟩ (.Int it)).2.insert
          ⟨mkName (maxLid + 3)⟩ (.Int it)).2)
        ((((((((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩, .StorageLive ⟨mkName (maxLid + 2)⟩, .StorageLive ⟨mkName (maxLid + 3)⟩]
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := []
          terminator := .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) cmpExpr) ((SpecMap.empty.insert 1 ⟨mkName 5⟩).2) ⟨mkName 6⟩
          kind := .Regular
        }).2.insert ⟨mkName 5⟩ {
          statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) (.Load (.Local ⟨mkName valId⟩))]
          terminator := .Goto ⟨mkName 7⟩
          kind := .Regular
        }).2.insert ⟨mkName 6⟩ {
          statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) (.Load (.Local ⟨mkName (maxLid + 1)⟩))]
          terminator := .Goto ⟨mkName 7⟩
          kind := .Regular
        }).2.insert ⟨mkName 7⟩ {
          statements := []
          terminator := .Intrinsic .AtomicCompareExchange
            [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName (maxLid + 1)⟩), .Load (.Local ⟨mkName (maxLid + 3)⟩)]
            (.Local ⟨mkName (maxLid + 2)⟩) (some ⟨mkName 2⟩)
          kind := .Regular
        }).2.insert ⟨mkName 2⟩ {
          statements := []
          terminator := .Switch
            (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
              (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 2)⟩)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))))
            ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩
          kind := .Regular
        }).2.insert ⟨mkName 3⟩ {
          statements := [.Assign (.Local ⟨mkName (maxLid + 1)⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩))]
          terminator := .Goto ⟨mkName 1⟩
          kind := .Regular
        }).2.insert ⟨mkName 4⟩ {
          statements := [
            .Assign (.Local ⟨mkName pf.ret⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩)),
            .StorageDead ⟨mkName (maxLid + 1)⟩, .StorageDead ⟨mkName (maxLid + 2)⟩, .StorageDead ⟨mkName (maxLid + 3)⟩
          ]
          terminator := .Return
          kind := .Regular
        }).2
  | atomicCompareExchange (sop : String) (ptrId oldId newId : Nat) (ptrTy : Ty) (it : IntType) (newTy : Ty)
      (maxLid : Nat) (tupElems : List ValueExpr) :
      (sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak") →
      pf.args = [ptrId, oldId, newId] → argTys = [ptrTy, .Int it, newTy] →
      (env.constArgs = [] ∨ ∃ succ fail, env.constArgs = [succ, fail] ∧ 0 ≤ succ ∧ succ ≤ 4 ∧ (fail = 0 ∨ fail = 2 ∨ fail = 4)) →
      checkAtomicSize? T (.Int it) sop = .ok () →
      maxLid = pf.locals.foldl (fun m p => max m p.1) 0 →
      (let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName oldId⟩))
       tupElems = match retTy with
         | .Tuple [(_, .Bool), _] _ none => [okExpr, .Load (.Local ⟨mkName (maxLid + 1)⟩)]
         | _ => [.Load (.Local ⟨mkName (maxLid + 1)⟩), okExpr]) →
      SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy valStmts sop
        (baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2
        ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩]
          terminator := .Intrinsic .AtomicCompareExchange
            [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName oldId⟩), .Load (.Local ⟨mkName newId⟩)]
            (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ {
          statements := [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple tupElems retTy), .StorageDead ⟨mkName (maxLid + 1)⟩]
          terminator := .Return
          kind := .Regular
        }).2

structure SpecialOpFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (fn : Function) (sop : String) : Prop where
  args_eq  : fn.args = pf.args.map (fun l => ⟨mkName l⟩)
  ret_eq   : fn.ret = ⟨mkName pf.ret⟩
  start_eq : fn.start = ⟨mkName 0⟩
  cc_eq    : fn.calling_convention = pf.callingConvention
  iw_eq    : fn.implicit_writes = pf.implicitWrites
  body_ok  : ∃ baseLocals argTys retTy,
    (∀ lid pty, (lid, pty) ∈ pf.locals → ∃ rty,
      resolvePoly? T bundle env pty false = .ok rty ∧ baseLocals.get ⟨mkName lid⟩ = some rty.ty) ∧
    baseLocals.get ⟨mkName pf.ret⟩ = some retTy ∧
    ListRel (fun id ty => baseLocals.get ⟨mkName id⟩ = some ty) pf.args argTys ∧
    SpecialOpBody T bundle prog tbl pf env baseLocals argTys retTy
      (pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)) sop fn.locals fn.blocks

inductive FunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (key : MonoKey) (fn : Function) : Prop where
  | standard (promotedSubs : List (Nat × GlobalName × Ty)) :
      pf.specialOp? = none →
      (pf.constInitKind != .ConstOrPromoted) = true →
      StandardFunInst T bundle prog tbl pf key.env promotedSubs key.inStaticInit fn →
      FunInst T bundle prog tbl pf key fn
  | constInner (promotedSubs : List (Nat × GlobalName × Ty))
      (retBufName flagName : GlobalName) (retTy : Ty) (entryBb storeRetBb : BbName)
      (baseLocals : SpecMap LocalName Ty) (baseBlocks : SpecMap BbName BasicBlock) :
      pf.specialOp? = none →
      pf.constInitKind = .ConstOrPromoted →
      key.inStaticInit = true →
      StandardFunInst T bundle prog tbl pf key.env promotedSubs true
        { locals := baseLocals, args := fn.args, ret := fn.ret,
          calling_convention := fn.calling_convention, blocks := baseBlocks,
          start := ⟨mkName pf.start⟩, implicit_writes := fn.implicit_writes } →
      baseLocals.get ⟨mkName pf.ret⟩ = some retTy →
      tbl.constInitCache pf.id key.env = some (retBufName, flagName) →
      (∃ sz al, retTy.layout? T = some (.Sized sz al) ∧
        prog.globals.get retBufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al } ∧
        prog.globals.get flagName = some { bytes := [some 0], relocations := [], align := Align.ONE }) →
      (∃ entryBid flagTmpLoc unitTmpLoc checkBb goBb doneRetBb cachedBb : Nat,
        fn.locals = ((baseLocals.insert ⟨mkName flagTmpLoc⟩ (.Int u8IntTy)).2.insert ⟨mkName unitTmpLoc⟩ unitTy).2 ∧
        entryBb = ⟨mkName entryBid⟩ ∧
        storeRetBb = ⟨mkName (entryBid + 3)⟩ ∧
        fn.start = entryBb ∧
        (let rawPtrTy : Ty := .Ptr (.Raw .None)
         let retBufPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
         let flagPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
         let retBufPlace : PlaceExpr := .Deref retBufPtrExpr retTy
         let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
         let blocksRewritten := baseBlocks.entries.foldl (fun acc (bn, b) =>
           let b' := match b.terminator with
             | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
             | _ => b
           (acc.insert bn b').2) SpecMap.empty
         let extraBlks : List (BbName × BasicBlock) := [
           (entryBb, { statements := [.StorageLive ⟨mkName flagTmpLoc⟩], terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local ⟨mkName flagTmpLoc⟩) (some ⟨mkName checkBb⟩), kind := .Regular }),
           (⟨mkName checkBb⟩, { statements := [], terminator := .Switch (.Load (.Local ⟨mkName flagTmpLoc⟩)) ((SpecMap.empty.insert 0 ⟨mkName goBb⟩).2) ⟨mkName cachedBb⟩, kind := .Regular }),
           (⟨mkName goBb⟩, { statements := [.StorageDead ⟨mkName flagTmpLoc⟩], terminator := .Goto ⟨mkName pf.start⟩, kind := .Regular }),
           (storeRetBb, { statements := [.Assign retBufPlace (.Load (.Local ⟨mkName pf.ret⟩)), .StorageLive ⟨mkName unitTmpLoc⟩], terminator := .Intrinsic .AtomicStore [flagPtrExpr, constU8 1] (.Local ⟨mkName unitTmpLoc⟩) (some ⟨mkName doneRetBb⟩), kind := .Regular }),
           (⟨mkName doneRetBb⟩, { statements := [.StorageDead ⟨mkName unitTmpLoc⟩], terminator := .Return, kind := .Regular }),
           (⟨mkName cachedBb⟩, { statements := [.StorageDead ⟨mkName flagTmpLoc⟩, .Assign (.Local ⟨mkName pf.ret⟩) (.Load retBufPlace)], terminator := .Return, kind := .Regular })
         ]
         fn.blocks = extraBlks.foldl (fun acc (bn, b) => (acc.insert bn b).2) blocksRewritten)) →
      FunInst T bundle prog tbl pf key fn
  | specialOp (sop : String) :
      pf.specialOp? = some sop →
      SpecialOpFunInst T bundle prog tbl pf key.env fn sop →
      FunInst T bundle prog tbl pf key fn
  | constOuter (lockName retBufName flagName : GlobalName) (innerKey : MonoKey) (innerFnName : FnName)
      (preEntries postEntries : List StaticInitEntry) (preCg postCg : List (List Nat)) (retTy : Ty) :
      pf.specialOp? = none →
      pf.constInitKind = .ConstOrPromoted →
      key.inStaticInit = false →
      pf.args = [] →
      (∃ retPoly, pf.locals.find? (·.1 == pf.ret) = some (pf.ret, retPoly) ∧
        resolvePolyTy? T bundle key.env retPoly = .ok retTy) →
      tbl.staticInitLock = some lockName →
      prog.globals.get lockName = some { bytes := [some 0], relocations := [], align := Align.ONE } →
      tbl.constInitCache pf.id key.env = some (retBufName, flagName) →
      (∃ sz al, retTy.layout? T = some (.Sized sz al) ∧
        prog.globals.get retBufName = some { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al } ∧
        prog.globals.get flagName = some { bytes := [some 0], relocations := [], align := Align.ONE }) →
      preEntries.length = preCg.length →
      postEntries.length = postCg.length →
      (∀ p ∈ preEntries.zip preCg, StaticInitEntryOk T bundle prog tbl p.1 p.2) →
      (∀ p ∈ postEntries.zip postCg, StaticInitEntryOk T bundle prog tbl p.1 p.2) →
      innerKey.funId = key.funId →
      innerKey.env = key.env →
      innerKey.inStaticInit = true →
      tbl.fnOfKey innerKey = some innerFnName →
      fn = buildConstOuterWrapperFn pf retTy retBufName flagName lockName innerFnName preEntries postEntries →
      FunInst T bundle prog tbl pf key fn

structure GlobalInst (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
    (g : PolyGlobalDecl) (mg : Global) : Prop where
  not_tls   : g.isThreadLocal = false
  has_bytes : ∃ bytes effTy gAlign,
    g.bytes = some bytes ∧
    resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok effTy ∧
    (g.bytesFromRustc = true → ∃ rTy, g.rustcTy = some rTy ∧ sameByteLayout rTy effTy = true) ∧
    (match effTy.layout? T with
     | some (.Sized sz al) =>
       bytes.length = sz.bytes.toNat ∧
       gAlign = (if al.bytes > g.align.bytes then al else g.align)
     | some (.Slice elemSz al) =>
       (elemSz.bytes.toNat ≠ 0 → bytes.length % elemSz.bytes.toNat = 0) ∧
       gAlign = (if al.bytes > g.align.bytes then al else g.align)
     | some (.Tuple head _) =>
       bytes.length ≥ head.«end».bytes.toNat ∧
       gAlign = (if head.align.bytes > g.align.bytes then head.align else g.align)
     | _ => gAlign = g.align) ∧
    gAlign.bytes ≥ 0 ∧ Target.validSize T ⟨gAlign.bytes.toNat⟩ ∧
    mg = {
      bytes := bytes
      relocations := g.relocations.map fun r =>
        let targetName : GlobalName := match tbl.staticInitData r.globalId with
          | some (bn, _) => bn
          | none => ⟨mkName r.globalId⟩
        (⟨r.offset⟩, { name := targetName, offset := ⟨r.targetOffset⟩ })
      align := gAlign
    }

inductive SuperVTableStep (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (vtEnv : MonoEnv) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef) :
    ResolvedTraitRef → VTableName → Prop where
  | implVt (sImplId : Nat) (sEnv : MonoEnv) (sTimpl : PolyTraitImpl) (sVtGid : Nat) (vtName : VTableName) :
      findTraitImpl? bundle sImplId = .ok sTimpl →
      sTimpl.vtableGlobalId = some sVtGid →
      tbl.vtOfKey { globalId := sVtGid, env := sEnv } = some vtName →
      (∃ vt, prog.vtables.get vtName = some vt) →
      SuperVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef?
        (.Impl sImplId sEnv.tyArgs sEnv.constArgs sEnv.traitArgs) vtName
  | synthVt (sImplId : Nat) (sEnv : MonoEnv) (sTimpl : PolyTraitImpl) (vtName : VTableName) :
      findTraitImpl? bundle sImplId = .ok sTimpl →
      sTimpl.vtableGlobalId = none →
      tbl.synthVtOf sImplId sEnv = some vtName →
      (∃ vt, prog.vtables.get vtName = some vt) →
      SuperVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef?
        (.Impl sImplId sEnv.tyArgs sEnv.constArgs sEnv.traitArgs) vtName
  | builtinVt (sTid : Nat) (assocs : List (Nat × ResolvedTy)) (isCC : Bool) (vtName : VTableName) :
      tbl.builtinVtOf sTid rSelf.ty rSelf.pointee selfDestructRef? = some vtName →
      (∃ vt, prog.vtables.get vtName = some vt) →
      SuperVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef?
        (.Builtin sTid assocs isCC) vtName

def DropShimOk (T : Type) [Target T] (bundle : PolyBundle) (prog : Program) (tbl : MonoTables)
    (traitId : Nat) (dRef : ResolvedTraitRef) (fn : Function) : Prop :=
  let dynRawPtrTy : Ty := .Ptr (.Raw (.VTablePointer ⟨mkName traitId⟩))
  let loc0 : LocalName := ⟨mkName 0⟩
  let loc1 : LocalName := ⟨mkName 1⟩
  let bb0 : BbName := ⟨mkName 0⟩
  (dRef = .NoopDestruct ∧ fn = {
    locals := ((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2
    args := [loc1], ret := loc0, calling_convention := .Rust
    blocks := (SpecMap.empty.insert bb0 {
      statements := [.Validate (.Local loc1) true, .Assign (.Local loc0) (.Tuple [] unitTy)]
      terminator := .Return, kind := .Regular
    }).2
    start := bb0, implicit_writes := true
  }) ∨
  (∃ destructImplId dTys dConsts dTrs destructImpl methodFun dEnv dropGlueKey dropGlueFn,
    dRef = .Impl destructImplId dTys dConsts dTrs ∧
    findTraitImpl? bundle destructImplId = .ok destructImpl ∧
    destructImpl.methods.find? (·.1 == 0) = some (0, methodFun) ∧
    dEnv = { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } ∧
    (∃ fTys fConsts fTrs,
      methodFun.typeArgs.mapM (resolvePoly? T bundle dEnv · true) = .ok fTys ∧
      methodFun.constArgs.mapM (resolveConstInt? T bundle dEnv) = .ok fConsts ∧
      methodFun.traitRefs.mapM (resolveTraitRef? T bundle dEnv) = .ok fTrs ∧
      dropGlueKey = { funId := methodFun.funId, env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs } }) ∧
    tbl.fnOfKey dropGlueKey = some dropGlueFn ∧
    (∃ gfn, prog.functions.get dropGlueFn = some gfn) ∧
    (let loc2 : LocalName := ⟨mkName 2⟩
     let bb1 : BbName := ⟨mkName 1⟩
     fn = {
      locals := (((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2.insert loc2 (.Ptr (.Raw .None))).2
      args := [loc1], ret := loc0, calling_convention := .Rust
      blocks := ((SpecMap.empty.insert bb0 {
        statements := [.Validate (.Local loc1) true, .StorageLive loc2, .Assign (.Local loc2) (.UnOp .GetThinPointer (.Load (.Local loc1)))]
        terminator := .Call (.Constant (.FnPointer dropGlueFn) (.Ptr .FnPtr)) .Rust
          [.ByValue (.Load (.Local loc2))] (.Local loc0) (some bb1) none
        kind := .Regular
      }).2.insert bb1 { statements := [.StorageDead loc2], terminator := .Return, kind := .Regular }).2
      start := bb0, implicit_writes := true
    }))

structure BuiltinSizedVTableInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (traitId : Nat) (selfTy : Ty) (pi : PointeeInfo)
    (dRef? : Option ResolvedTraitRef) (vt : VTable) : Prop where
  spec :
    ∃ (td : PolyTraitDecl) (al : Specr.Align),
      findTraitDecl? bundle traitId = .ok td ∧
      vt.trait_name = ⟨mkName traitId⟩ ∧
      pi.layout = .Sized vt.size al ∧ vt.align = al ∧ pi.unsafe_cells = .Sized vt.cells ∧
      (∀ slotIdx, slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) →
        td.dropSlot? = some slotIdx ∧ ∃ fnName, vt.methods.get ⟨mkName slotIdx⟩ = some fnName) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ (slotIdx : Nat) (dRef : ResolvedTraitRef) (fn : Function),
          slot = ⟨mkName slotIdx⟩ ∧
          slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) ∧
          td.dropSlot? = some slotIdx ∧ dRef? = some dRef ∧
          tbl.dropShim traitId selfTy dRef = some fnName ∧
          prog.functions.get fnName = some fn ∧
          DropShimOk T bundle prog tbl traitId dRef fn)

structure DeclaredVTableInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (globalId : Nat) (vtEnv : MonoEnv) (vt : VTable) : Prop where
  spec :
    ∃ (vtd : PolyVTableDecl) (rSelf : ResolvedTy) (al : Specr.Align),
      findVTableDecl? bundle globalId = .ok vtd ∧
      resolvePoly? T bundle vtEnv vtd.selfTy true = .ok rSelf ∧
      rSelf.pointee.layout = .Sized vt.size al ∧ vt.align = al ∧ rSelf.pointee.unsafe_cells = .Sized vt.cells ∧
      vt.trait_name = ⟨mkName vtd.traitId⟩ ∧
      (∀ slotIdx mFun, (slotIdx, mFun) ∈ vtd.methods →
        ∃ fnName, vt.methods.get ⟨mkName slotIdx⟩ = some fnName ∧
          CalleeInst T bundle prog tbl vtEnv false (.Fun mFun) (some fnName)) ∧
      (∀ ss, ss ∈ vtd.superSlots →
        ∃ superVtName fnName,
          vt.methods.get ⟨mkName ss.slotIdx⟩ = some fnName ∧
          tbl.superGetter superVtName ss.superTraitId = some fnName ∧
          prog.functions.get fnName = some (buildSuperVTableGetterFn superVtName ss.superTraitId)) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        (∃ slotIdx mFun, slot = ⟨mkName slotIdx⟩ ∧ (slotIdx, mFun) ∈ vtd.methods) ∨
        (∃ ss, slot = ⟨mkName ss.slotIdx⟩ ∧ ss ∈ vtd.superSlots))

structure SynthesizedVTableInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (implId : Nat) (vtEnv : MonoEnv) (vt : VTable) : Prop where
  spec :
    ∃ (timpl : PolyTraitImpl) (td : PolyTraitDecl) (selfPolyTy : PolyTyId)
      (rSelf : ResolvedTy) (al : Specr.Align) (selfDestructRef? : Option ResolvedTraitRef),
      findTraitImpl? bundle implId = .ok timpl ∧
      findTraitDecl? bundle timpl.traitId = .ok td ∧
      timpl.implTypeArgs[0]? = some selfPolyTy ∧
      resolvePoly? T bundle vtEnv selfPolyTy true = .ok rSelf ∧
      (match td.selfDestructClauseIdx? with
       | some dIdx => ∃ dTrId dRef, timpl.impliedTraitRefs[dIdx]? = some dTrId ∧
           resolveTraitRef? T bundle vtEnv dTrId = .ok dRef ∧ selfDestructRef? = some dRef
       | none => selfDestructRef? = none) ∧
      vt.trait_name = ⟨mkName td.id⟩ ∧
      rSelf.pointee.layout = .Sized vt.size al ∧ vt.align = al ∧ rSelf.pointee.unsafe_cells = .Sized vt.cells ∧
      (∀ slotIdx, slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) →
        ∃ fnName, vt.methods.get ⟨mkName slotIdx⟩ = some fnName) ∧
      (∀ slot fnName, vt.methods.get slot = some fnName →
        ∃ slotIdx, slot = ⟨mkName slotIdx⟩ ∧
          slotIdx ∈ td.vtableMethodSlots.getD (List.range td.methods.length) ∧
          ((∃ methodId methodFun concreteFn dynRecvTy shimAbi isByVal,
              (td.vtableMethodMap.find? (·.2 == slotIdx) = some (methodId, slotIdx) ∨
               (td.vtableMethodMap.find? (·.2 == slotIdx) = none ∧ td.vtableMethodSlots.isNone = true ∧ methodId = slotIdx)) ∧
              timpl.methods.find? (·.1 == methodId) = some (methodId, methodFun) ∧
              CalleeInst T bundle prog tbl vtEnv false (.Fun methodFun) (some concreteFn) ∧
              tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByVal = some fnName ∧
              (∃ fn, prog.functions.get fnName = some fn)) ∨
           (∃ dRef fn,
              td.vtableMethodMap.find? (·.2 == slotIdx) = none ∧
              td.vtableMethodSlots.isNone = false ∧ td.dropSlot? = some slotIdx ∧
              selfDestructRef? = some dRef ∧
              tbl.dropShim td.id rSelf.ty dRef = some fnName ∧
              prog.functions.get fnName = some fn ∧
              DropShimOk T bundle prog tbl td.id dRef fn) ∨
           (∃ impIdx superTraitId superTrId superRef superVtName,
              td.vtableMethodMap.find? (·.2 == slotIdx) = none ∧
              td.vtableMethodSlots.isNone = false ∧ td.dropSlot? ≠ some slotIdx ∧
              td.superTraitSlots.find? (·.1 == slotIdx) = some (slotIdx, impIdx, superTraitId) ∧
              timpl.impliedTraitRefs[impIdx]? = some superTrId ∧
              resolveTraitRef? T bundle vtEnv superTrId = .ok superRef ∧
              SuperVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef? superRef superVtName ∧
              tbl.superGetter superVtName superTraitId = some fnName ∧
              prog.functions.get fnName = some (buildSuperVTableGetterFn superVtName superTraitId))))

/-- Top-level relational monomorphization specification with explicit witnesses `(tbl, mainId, mainName)`. -/
structure MonoInstWith (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (mainId : Nat) (mainName : FnName) : Prop where
  prog_wf    : prog.Wf T
  start_id   : bundle.startFn = some mainId
  main_entry : tbl.fnOfKey { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } = some mainName
  start_fn   : prog.functions.get prog.start = some (makeStartFunction mainName)
  traits_eq  : prog.traits = buildTraitsMap bundle
  fns_ok     : ∀ key fnName, tbl.fnOfKey key = some fnName →
                ∃ pf fn, findFun? bundle key.funId = .ok pf ∧
                  prog.functions.get fnName = some fn ∧
                  FunInst T bundle prog tbl pf key fn
  globals_ok : ∀ gid gName, tbl.globalOfId gid = some gName →
                ∃ g mg, g ∈ bundle.globals.toList ∧ g.id = gid ∧
                  gName = ⟨mkName gid⟩ ∧
                  prog.globals.get gName = some mg ∧
                  GlobalInst T bundle tbl g mg
  vtables_ok :
    (∀ k vn, tbl.vtOfKey k = some vn →
      ∃ vt, prog.vtables.get vn = some vt ∧ DeclaredVTableInst T bundle prog tbl k.globalId k.env vt) ∧
    (∀ implId env vn, tbl.synthVtOf implId env = some vn →
      ∃ vt, prog.vtables.get vn = some vt ∧ SynthesizedVTableInst T bundle prog tbl implId env vt) ∧
    (∀ tid selfTy pi dRef? vn, tbl.builtinVtOf tid selfTy pi dRef? = some vn →
      ∃ vt, prog.vtables.get vn = some vt ∧ BuiltinSizedVTableInst T bundle prog tbl tid selfTy pi dRef? vt)

/-- Top-level declarative monomorphization specification (`MonoInst`). -/
def MonoInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program) : Prop :=
  ∃ tbl mainId mainName, MonoInstWith T bundle prog tbl mainId mainName

end MiniRust.Poly
