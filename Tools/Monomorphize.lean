import PolyMiniRust.Syntax
import PolyMiniRust.Resolve
import PolyMiniRust.MonoSpec

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName TraitName TraitMethodName
  LocalName BbName Offset Target)

inductive CyclicProjStep where
  | field (idx : Nat)
  | variant (disc : Int)
  | opaqueProj
  deriving BEq, Repr, Inhabited

private def mergeSortedAssoc {κ α : Type} [Ord κ] (combine : α → α → Option α)
    (xs ys : List (κ × α)) (fuel : Nat) : List (κ × α) :=
  match fuel with
  | 0 => xs ++ ys
  | fuel' + 1 =>
    match xs, ys with
    | [], _ => ys
    | _, [] => xs
    | (kx, vx) :: xr, (ky, vy) :: yr =>
      match compare kx ky with
      | .lt => (kx, vx) :: mergeSortedAssoc combine xr ys fuel'
      | .gt => (ky, vy) :: mergeSortedAssoc combine xs yr fuel'
      | .eq =>
        let rest := mergeSortedAssoc combine xr yr fuel'
        match combine vx vy with
        | some v => (kx, v) :: rest
        | none => rest
termination_by structural fuel

private def insertSortedAssoc {κ α : Type} [Ord κ] (combine : α → α → Option α)
    (k : κ) (v : α) (xs : List (κ × α)) : List (κ × α) :=
  match xs with
  | [] => [(k, v)]
  | (kx, vx) :: rest =>
    match compare k kx with
    | .lt => (k, v) :: (kx, vx) :: rest
    | .eq =>
      match combine vx v with
      | some v' => (kx, v') :: rest
      | none => rest
    | .gt => (kx, vx) :: insertSortedAssoc combine k v rest
termination_by structural xs

def CyclicTaintTree.trunc (depth : Nat) (t : CyclicTaintTree) : CyclicTaintTree :=
  match depth with
  | 0 => match t with | .clean => .clean | _ => .leaf
  | depth' + 1 =>
    match t with
    | .clean => .clean
    | .leaf => .leaf
    | .indPtr p =>
      match CyclicTaintTree.trunc depth' p with
      | .clean => .clean
      | p' => .indPtr p'
    | .fields fs =>
      let fs' := fs.filterMap fun (k, v) =>
        match CyclicTaintTree.trunc depth' v with
        | .clean => none
        | v' => some (k, v')
      if fs'.isEmpty then .clean else .fields fs'
    | .variants vs =>
      let vs' := vs.filterMap fun (k, v) =>
        match CyclicTaintTree.trunc depth' v with
        | .clean => none
        | v' => some (k, v')
      if vs'.isEmpty then .clean else .variants vs'
termination_by structural depth

def CyclicTaintTree.join (a b : CyclicTaintTree) (depth : Nat := 7) : CyclicTaintTree :=
  match depth with
  | 0 => if a == .clean && b == .clean then .clean else .leaf
  | depth' + 1 =>
    match a, b with
    | .clean, x => CyclicTaintTree.trunc (depth' + 1) x
    | x, .clean => CyclicTaintTree.trunc (depth' + 1) x
    | .leaf, _ => .leaf
    | _, .leaf => .leaf
    | .indPtr pa, .indPtr pb =>
      match CyclicTaintTree.join pa pb depth' with
      | .clean => .clean
      | p' => .indPtr p'
    | .fields fa, .fields fb =>
      let merged := mergeSortedAssoc
        (fun va vb =>
          let j := CyclicTaintTree.join va vb depth'
          if j == .clean then none else some j)
        fa fb (fa.length + fb.length + 1)
      if merged.isEmpty then .clean else .fields merged
    | .variants va, .variants vb =>
      let merged := mergeSortedAssoc
        (fun x y =>
          let j := CyclicTaintTree.join x y depth'
          if j == .clean then none else some j)
        va vb (va.length + vb.length + 1)
      if merged.isEmpty then .clean else .variants merged
    | _, _ => .leaf
termination_by structural depth

def CyclicTaintTree.mkIndPtr (t : CyclicTaintTree) (depth : Nat := 7) : CyclicTaintTree :=
  match t with
  | .clean => .clean
  | _ =>
    match depth with
    | 0 => .leaf
    | depth' + 1 =>
      match CyclicTaintTree.trunc depth' t with
      | .clean => .clean
      | t' => .indPtr t'

def CyclicTaintTree.mkFields (entries : List (Nat × CyclicTaintTree)) (depth : Nat := 7) : CyclicTaintTree :=
  let nonClean := entries.filter (·.2 != .clean)
  if nonClean.isEmpty then .clean
  else match depth with
  | 0 => .leaf
  | depth' + 1 =>
    let sorted := nonClean.foldl (fun acc (k, v) =>
      let vt := CyclicTaintTree.trunc depth' v
      if vt == .clean then acc
      else insertSortedAssoc (fun a b =>
        let j := CyclicTaintTree.join a b depth'
        if j == .clean then none else some j) k vt acc) []
    if sorted.isEmpty then .clean else .fields sorted

def CyclicTaintTree.mkVariants (entries : List (Int × CyclicTaintTree)) (depth : Nat := 7) : CyclicTaintTree :=
  let nonClean := entries.filter (·.2 != .clean)
  if nonClean.isEmpty then .clean
  else match depth with
  | 0 => .leaf
  | depth' + 1 =>
    let sorted := nonClean.foldl (fun acc (k, v) =>
      let vt := CyclicTaintTree.trunc depth' v
      if vt == .clean then acc
      else insertSortedAssoc (fun a b =>
        let j := CyclicTaintTree.join a b depth'
        if j == .clean then none else some j) k vt acc) []
    if sorted.isEmpty then .clean else .variants sorted

def CyclicTaintTree.projectField (t : CyclicTaintTree) (idx : Nat) : CyclicTaintTree :=
  match t with
  | .clean => .clean
  | .leaf => .leaf
  | .fields fs => (fs.find? (·.1 == idx)).map Prod.snd |>.getD .clean
  | _ => .leaf

def CyclicTaintTree.projectVariant (t : CyclicTaintTree) (disc : Int) : CyclicTaintTree :=
  match t with
  | .clean => .clean
  | .leaf => .leaf
  | .variants vs => (vs.find? (·.1 == disc)).map Prod.snd |>.getD .clean
  | _ => .leaf

def CyclicTaintTree.collapseAggregate : CyclicTaintTree → CyclicTaintTree
  | .clean => .clean
  | .indPtr _ => .indPtr .leaf
  | _ => .leaf

def liftCyclicProjPath (path : List CyclicProjStep) (leafTree : CyclicTaintTree) (depth : Nat := 7) :
    CyclicTaintTree :=
  match path with
  | [] => CyclicTaintTree.trunc depth leafTree
  | step :: rest =>
    if leafTree == .clean then .clean
    else
      let inner := liftCyclicProjPath rest leafTree depth
      match step with
      | .field idx => CyclicTaintTree.mkFields [(idx, inner)] depth
      | .variant disc => CyclicTaintTree.mkVariants [(disc, inner)] depth
      | .opaqueProj => if inner == .clean then .clean else .leaf
termination_by structural path

private def joinTaintTreeMap (m : Std.HashMap Nat CyclicTaintTree) (loc : Nat) (t : CyclicTaintTree) :
    Std.HashMap Nat CyclicTaintTree :=
  if t == .clean then m
  else
    let prev := m.getD loc .clean
    let joined := CyclicTaintTree.join prev t
    if joined == prev then m else m.insert loc joined

private def taintTreeMapEq (a b : Std.HashMap Nat CyclicTaintTree) : Bool :=
  a.size == b.size && a.fold (fun ok k v => ok && b.get? k == some v) true


structure MonoState where
  worklist : List (MonoKey × FnName)
  assigned : List (MonoKey × FnName)
  assignedByFun : Std.HashMap Nat (List (MonoKey × FnName)) := {}
  functions : SpecMap FnName Function
  nextFnId : Nat
  usedGlobals : List Nat := []
  vtableAssigned : List (VTableMonoKey × VTableName) := []
  synthVTables : List ((Nat × MonoEnv) × VTableName) := []
  builtinSizedVTables : List ((Nat × PointeeInfo × Option ResolvedTraitRef) × VTableName) := []
  dropShims : List ((Nat × Ty × ResolvedTraitRef) × FnName) := []
  vtableMethodShims : List ((Nat × FnName × Ty × CallingConvention × Bool) × FnName) := []
  superGetters : List ((VTableName × Nat) × FnName) := []
  vtables : SpecMap VTableName VTable := SpecMap.empty
  nextVTableId : Nat := 0
  dynTrampolines : List ((Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty) × FnName) := []
  builtinSizedVTablesFull : List ((Nat × Ty × PointeeInfo × Option ResolvedTraitRef) × VTableName) := []
  dropShimsFull : List ((Nat × Ty × ResolvedTraitRef) × FnName) := []
  dynTrampolinesFull : List ((Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty × Option Ty × CallingConvention) × FnName) := []
  builtinCopyClones : List ((Bool × ResolvedTy) × FnName) := []
  staticGlobalGetters : List ((Nat × Ty) × FnName) := []
  staticInitLockGlobal? : Option GlobalName := none
  staticInitData : List (Nat × GlobalName × GlobalName) := []
  staticInitAddrs : List ((Nat × Bool) × FnName) := []
  constInitCaches : List ((Nat × MonoEnv) × GlobalName × GlobalName) := []
  promotedGlobals : List (GlobalName × Global) := []
  nextPromotedGlobalId : Nat := 1000000
  fnPromotedSubs : List (MonoKey × List (Nat × GlobalName × Ty)) := []
  staticInitChains : List (Nat × List (Nat × List Nat)) := []
  constOuterChains : List (MonoKey × List (Nat × List Nat) × List (Nat × List Nat) × MonoKey) := []
  warnings : List String := []
  checkedRustcCompat : Bool := false

def ensureStaticInitLock (st : MonoState) : GlobalName × MonoState :=
  match st.staticInitLockGlobal? with
  | some nm => (nm, st)
  | none =>
    let lockId := st.nextPromotedGlobalId
    let lockName : GlobalName := ⟨mkName lockId⟩
    let lockGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
    (lockName, { st with
      staticInitLockGlobal? := some lockName
      nextPromotedGlobalId := lockId + 1
      promotedGlobals := (lockName, lockGlobal) :: st.promotedGlobals
    })

def addWarning (st : MonoState) (msg : String) : MonoState :=
  if st.warnings.contains msg then st
  else { st with warnings := msg :: st.warnings }

def markGlobalUsed (st : MonoState) (gid : Nat) : MonoState :=
  if st.usedGlobals.contains gid then st
  else { st with usedGlobals := gid :: st.usedGlobals }

def internInst (st : MonoState) (key : MonoKey) : FnName × MonoState :=
  let bucket := st.assignedByFun.getD key.funId []
  match bucket.find? (fun p => p.1 == key) with
  | some (_, nm) => (nm, st)
  | none =>
    match (if st.assignedByFun.isEmpty then st.assigned.find? (fun p => p.1 == key) else none) with
    | some (_, nm) => (nm, st)
    | none =>
      let nm : FnName := ⟨mkName st.nextFnId⟩
      (nm, { st with
        worklist := st.worklist ++ [(key, nm)]
        assigned := (key, nm) :: st.assigned
        assignedByFun := st.assignedByFun.insert key.funId ((key, nm) :: bucket)
        nextFnId := st.nextFnId + 1 })


def internDynDispatchTrampoline? (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
    (dynSuperPath : List Nat := [])
    (dynAssocTraitArgs : List (Option DynTraitArgKey) := [])
    (dynNonSelfArgKey? : Option DynTraitArgKey := none)
    (st : MonoState) : Except String (FnName × Option PtrType × MonoState) := do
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
            throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) vtableMethodSlots missing drop slot {dSlot} for dyn Destruct"
        | none =>
          if !(List.range vtd.methods.length).contains dSlot then
            throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) missing vtable layout for dyn Destruct slot {dSlot}"
        pure (vtd.id, dSlot, ([] : List (Nat × Nat)), ([] : List Nat))
      | other =>
        throw s!"dyn Destruct dispatch expected TraitObject pointee layout, got {repr other}"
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
              | throw s!"dyn dispatch receiver on `{td.name}` method {methodId} has wrong or ambiguous supertrait path {repr dynSuperPath} from {repr dyn0.pointee.layout}"
            pure (vtd.id, slotIdx, spath, cpath)
        | _ => pure (tid, slotIdx, [], [])
      | none => pure (tid, slotIdx, [], [])
  let some (some msig) := td.methodSigs[methodId]?
    | throw s!"TraitDecl `{td.name}` (#{tid}) missing signature for method {methodId}"
  let dynSelfTys ←
    if dynTys.isEmpty then
      let tn : TraitName := ⟨mkName tid⟩
      let normArgs := normDynAssocArgKeys dynAssocTraitArgs
      pure [{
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
        dynAssocTraitArgs := normArgs
        nominalKey := .dynTrait tid td.impliedFreeze td.impliedUnpin td.impliedUnpin td.impliedUnpin [] dynAssocs normArgs
      }]
    else
      pure dynTys
  let dynSelfTr : ResolvedTraitRef :=
    .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
      dynAssocTraitArgs dynNonSelfArgKey?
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
      -- By-value unsized `self: Self` dyn methods (e.g. `FnOnce::call_once` via `Box<dyn FnOnce>`)
      -- use `*mut dyn Trait` as the vtable shim ABI receiver; caller passes `&raw mut *self`.
      let rawPt : PtrType := .Raw expectedMk
      let ptrRecvTy : Ty := .Ptr rawPt
      pure (some rawPt, ptrRecvTy :: argTys.drop 1, ptrRecvTy, ([] : List Nat), ptrRecvTy)
    | _ =>
      let some (lp, lt) := findMonoDynLeafPath? expectedMk rawRecvTy
        | throw s!"dyn dispatch receiver on `{td.name}` method {methodId} does not contain a unique wide pointer with metadata {repr expectedMk}: {repr rawRecvTy}"
      pure (none, argTys, rawRecvTy, lp, lt)
  let superInfo? : Option (Ty × Ty) ←
    if superSlotPath.isEmpty then
      pure none
    else
      let some upcastLeafTy := upcastLeafDynTy? ⟨mkName tid⟩ leafTy
        | throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: cannot upcast receiver leaf {repr leafTy}"
      let superTargetTy : Ty ← match leafPath with
        | [] => pure upcastLeafTy
        | _ =>
          let some msigRecvId := msig.inputs[0]?
            | throw s!"dyn dispatch on `{td.name}` method {methodId} has no receiver argument"
          let superDynEnv := buildSuperDynEnvForMethod? tid superCidPath td dynSelfTys dynConsts
            dynAssocs dynAssocDestructs dynAssocTraitArgs dynNonSelfArgKey?
            mCallTys mCallConsts mCallTrs
          resolvePolyTy? T bundle superDynEnv msigRecvId
      pure (some (upcastLeafTy, superTargetTy))
  let superTargetTy? := superInfo?.map Prod.snd
  let cacheKey := (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy, superTargetTy?, msig.abi)
  match st.dynTrampolinesFull.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => return (nm, byValRawRecvTy?, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
    localsMap := (localsMap.insert ⟨mkName 0⟩ retTy).2
    let mut argLocs : List LocalName := []
    for (aty, idx) in effArgTys.zipIdx do
      let loc : LocalName := ⟨mkName (idx + 1)⟩
      localsMap := (localsMap.insert loc aty).2
      argLocs := argLocs ++ [loc]
    let leafPlace : PlaceExpr :=
      leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (PlaceExpr.Local ⟨mkName 1⟩)
    let leafLoad : ValueExpr := .Load leafPlace
    let leafPtrVal : ValueExpr := match leafTy with
      | .Ptr _ => leafLoad
      | .PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) leafLoad
      | _ => leafLoad
    let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
    let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
    let mut curVtExpr := recvMeta
    let mut vtTempLocs : List LocalName := []
    for ((stepSlot, nextTraitId), i) in superSlotPath.zipIdx do
      let vtLoc : LocalName := ⟨mkName (effArgTys.length + 1 + i)⟩
      let vtLocTy : Ty := .Ptr (.VTablePtr ⟨mkName nextTraitId⟩)
      localsMap := (localsMap.insert vtLoc vtLocTy).2
      vtTempLocs := vtTempLocs ++ [vtLoc]
      let stepStmts : List Statement :=
        (if i == 0 then argLocs.map fun l => .Validate (.Local l) true else []) ++
        [.StorageLive vtLoc]
      let stepBb : BasicBlock := {
        statements := stepStmts
        terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName stepSlot⟩) curVtExpr) .Rust []
          (.Local vtLoc) (some ⟨mkName (i + 1)⟩) none
        kind := .Regular
      }
      blocksMap := (blocksMap.insert ⟨mkName i⟩ stepBb).2
      curVtExpr := .Load (.Local vtLoc)
    let callArgs ←
      match superInfo? with
      | none =>
        pure (argLocs.map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
      | some (upcastLeafTy, superTargetTy) =>
        let upcastLeafExpr : ValueExpr ← match upcastLeafTy with
          | .Ptr upt =>
            pure (.BinOp (.ConstructWidePointer upt) (.UnOp .GetThinPointer leafPtrVal) curVtExpr)
          | .PatternedPrim (.Ptr upt) _ =>
            pure (.UnOp (.Cast (.Transmute upcastLeafTy))
              (.BinOp (.ConstructWidePointer (.Raw upt.metaKind)) (.UnOp .GetThinPointer leafPtrVal) curVtExpr))
          | _ =>
            throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: unexpected upcast leaf {repr upcastLeafTy}"
        let (upcastRecvExpr, _) ←
          rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩) recvTy superTargetTy leafPath upcastLeafExpr upcastLeafTy
        pure (ArgumentExpr.ByValue upcastRecvExpr ::
          (argLocs.drop 1).map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
    let callBbIdx := superSlotPath.length
    let retBbIdx := callBbIdx + 1
    let fnPtrExpr := ValueExpr.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) curVtExpr
    let callBb : BasicBlock := {
      statements := if superSlotPath.isEmpty then argLocs.map fun l => .Validate (.Local l) true else []
      terminator := .Call fnPtrExpr msig.abi callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName retBbIdx⟩) none
      kind := .Regular
    }
    let retBb : BasicBlock := {
      statements := vtTempLocs.map fun l => .StorageDead l
      terminator := .Return
      kind := .Regular
    }
    blocksMap := ((blocksMap.insert ⟨mkName callBbIdx⟩ callBb).2.insert ⟨mkName retBbIdx⟩ retBb).2
    let fn : Function := {
      locals := localsMap
      args := argLocs
      ret := ⟨mkName 0⟩
      calling_convention := msig.abi
      blocks := blocksMap
      start := ⟨mkName 0⟩
      implicit_writes := false
    }
    return (fnName, byValRawRecvTy?, { st with
      functions := (st.functions.insert fnName fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolinesFull := (cacheKey, fnName) :: st.dynTrampolinesFull
    })

def internBuiltinCopyClone? (isCloneFrom : Bool) (rSelf : ResolvedTy) (st : MonoState) :
    FnName × MonoState :=
  let cacheKey := (isCloneFrom, rSelf)
  match st.builtinCopyClones.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf) with
  | some (_, nm) => (nm, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let loc0 : LocalName := ⟨mkName 0⟩
    let loc1 : LocalName := ⟨mkName 1⟩
    let loc2 : LocalName := ⟨mkName 2⟩
    let bb0 : BbName := ⟨mkName 0⟩
    let refImmTy : Ty := .Ptr (.Ref .Immutable rSelf.pointee)
    let fn : Function :=
      if isCloneFrom then
        -- Mirror `core/src/clone.rs:249` (`*self = source.clone()`): stage `*source` into a
        -- temporary and run `.Validate (.Local loc3) false` BEFORE storing `*self` so inner
        -- references inside tuples, closures, and nested arrays are reborrowed first (`R32-H1`).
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
    (fnName, { st with
      functions := (st.functions.insert fnName fn).2
      nextFnId := st.nextFnId + 1
      builtinCopyClones := (cacheKey, fnName) :: st.builtinCopyClones
    })

def internStaticGlobalGetter? (gid : Nat) (ty : Ty) (st : MonoState) :
    FnName × MonoState :=
  let cacheKey := (gid, ty)
  match st.staticGlobalGetters.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => (nm, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let localsMap : SpecMap LocalName Ty := (SpecMap.empty.insert ⟨mkName 0⟩ ty).2
    let ptrTy : PtrType := .Raw ty.metaKind
    let ptrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := ⟨mkName gid⟩, offset := Size.ZERO }) (.Ptr ptrTy)
    let bb0 : BasicBlock := {
      statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref ptrExpr ty))]
      terminator := .Return
      kind := .Regular
    }
    let blocksMap := (SpecMap.empty.insert ⟨mkName 0⟩ bb0).2
    let fn : Function := {
      locals := localsMap
      args := []
      ret := ⟨mkName 0⟩
      calling_convention := .Rust
      blocks := blocksMap
      start := ⟨mkName 0⟩
      implicit_writes := true
    }
    let st1 := markGlobalUsed st gid
    (fnName, { st1 with
      functions := (st1.functions.insert fnName fn).2
      nextFnId := st1.nextFnId + 1
      staticGlobalGetters := (cacheKey, fnName) :: st1.staticGlobalGetters
    })

/-! ## Topological Static & Const Initializer Dependency Analysis (`R7-H7`, `R8-H2`, `R8-H3`, `R8-H4`) -/

private def monoPlaceRootLocal? : PolyPlaceExpr → Option Nat
  | .Local id => some id
  | .Field base _ | .Index base _ | .Downcast base _ _ => monoPlaceRootLocal? base
  | .Deref _ _ | .Global _ _ _ => none

private def derefOperandLocal? : PolyValueExpr → Option Nat
  | .Load p => monoPlaceRootLocal? p
  | .UnOp (.Cast _) inner => derefOperandLocal? inner
  | _ => none

/-- If `p` is a 1-deref projection of a pointer local `(*ptrLoc).field...`, return `some ptrLoc`. -/
private def monoPlaceDerefRootLocal? : PolyPlaceExpr → Option Nat
  | .Deref v _ => derefOperandLocal? v
  | .Field base _ | .Index base _ | .Downcast base _ _ => monoPlaceDerefRootLocal? base
  | .Local _ | .Global _ _ _ => none

private def derefNestedRootLocal? : PolyValueExpr → Option Nat
  | .Load p => monoPlaceDerefRootLocal? p
  | .UnOp (.Cast _) inner => derefNestedRootLocal? inner
  | _ => none

private def variantDiscOrIdx (bundle : PolyBundle) (adtId variantIdx : Nat) : Int :=
  match findAdt? bundle adtId with
  | .ok adt =>
    match adt.kind with
    | .Enum variants =>
      match variants[variantIdx]? with
      | some (_, disc, _) => disc
      | none => Int.ofNat variantIdx
    | _ => Int.ofNat variantIdx
  | .error _ => Int.ofNat variantIdx

private def constArrayIndexNat? (env : MonoEnv) (idxExpr : PolyValueExpr) : Option Nat :=
  match idxExpr with
  | .Constant (.Int k _) _ => if 0 <= k && k <= 1048576 then some k.toNat else none
  | .Constant (.Var 0 vid) _ =>
    match env.constArgs[vid]? with
    | some k => if 0 <= k && k <= 1048576 then some k.toNat else none
    | none => none
  | _ => none

private def polyPlaceResolvedTy? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localTys : Nat → Option Ty) (p : PolyPlaceExpr) (fuel : Nat := 64) : Option Ty :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match p with
    | .Local id => localTys id
    | .Global declId _ _ =>
      match bundle.globals.find? (·.id == declId) with
      | some g =>
        let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
        (resolvePolyTy? T bundle emptyEnv g.ty).toOption
      | none => none
    | .Deref _ ty => (resolvePolyTy? T bundle env ty).toOption
    | .Field base idx =>
      match polyPlaceResolvedTy? T bundle env localTys base fuel' with
      | some (.Tuple sized _ unsized?) =>
        if idx < sized.length then sized[idx]?.map Prod.snd
        else if idx == sized.length then unsized?
        else none
      | some (.Union uFields _ _ _) => uFields[idx]?.map Prod.snd
      | _ => none
    | .Index base _ =>
      match polyPlaceResolvedTy? T bundle env localTys base fuel' with
      | some (.Array elem _) => some elem
      | some (.Slice elem) => some elem
      | _ => none
    | .Downcast base adtId vIdx =>
      match polyPlaceResolvedTy? T bundle env localTys base fuel' with
      | some (.Enum variants _ _ _ _) =>
        let disc := variantDiscOrIdx bundle adtId vIdx
        (variants.get disc).map (·.ty)
      | _ => none
termination_by structural fuel

/-- Extract `(rootLoc, stepsRootToLeaf)` for a direct local projection (no `.Deref` or `.Global`).
    Only `Ty.Tuple` `.Field` and constant `Ty.Array` `.Index` projections are field-disjoint;
    `Ty.Union` overlapping fields and dynamic/slice indices collapse to `.opaqueProj`. -/
private def monoPlaceLocalProjPath? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localTys : Nat → Option Ty) : PolyPlaceExpr → Option (Nat × List CyclicProjStep)
  | .Local id => some (id, [])
  | .Field base idx =>
    let step : CyclicProjStep :=
      match polyPlaceResolvedTy? T bundle env localTys base with
      | some (.Tuple ..) => .field idx
      | _ => .opaqueProj
    (monoPlaceLocalProjPath? T bundle env localTys base).map fun (id, steps) => (id, steps ++ [step])
  | .Downcast base adtId vIdx =>
    let disc := variantDiscOrIdx bundle adtId vIdx
    (monoPlaceLocalProjPath? T bundle env localTys base).map fun (id, steps) => (id, steps ++ [.variant disc])
  | .Index base idxExpr =>
    let step : CyclicProjStep :=
      match polyPlaceResolvedTy? T bundle env localTys base, constArrayIndexNat? env idxExpr with
      | some (.Array ..), some k => .field k
      | _, _ => .opaqueProj
    (monoPlaceLocalProjPath? T bundle env localTys base).map fun (id, steps) => (id, steps ++ [step])
  | .Deref _ _ | .Global _ _ _ => none

/-- Extract `(ptrLoc, stepsAfterDeref)` for a 1-deref projection of a pointer local (collapsing
    nested `.Deref` above a deeper `monoPlaceDerefRootLocal?` to `[.opaqueProj]`). -/
private def monoPlaceDerefProjPath? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localTys : Nat → Option Ty) : PolyPlaceExpr → Option (Nat × List CyclicProjStep)
  | .Deref v _ =>
    match derefOperandLocal? v with
    | some ptrLoc => some (ptrLoc, [])
    | none => (derefNestedRootLocal? v).map fun ptrLoc => (ptrLoc, [.opaqueProj])
  | .Field base idx =>
    let step : CyclicProjStep :=
      match polyPlaceResolvedTy? T bundle env localTys base with
      | some (.Tuple ..) => .field idx
      | _ => .opaqueProj
    (monoPlaceDerefProjPath? T bundle env localTys base).map fun (id, steps) => (id, steps ++ [step])
  | .Downcast base adtId vIdx =>
    let disc := variantDiscOrIdx bundle adtId vIdx
    (monoPlaceDerefProjPath? T bundle env localTys base).map fun (id, steps) => (id, steps ++ [.variant disc])
  | .Index base idxExpr =>
    let step : CyclicProjStep :=
      match polyPlaceResolvedTy? T bundle env localTys base, constArrayIndexNat? env idxExpr with
      | some (.Array ..), some k => .field k
      | _, _ => .opaqueProj
    (monoPlaceDerefProjPath? T bundle env localTys base).map fun (id, steps) => (id, steps ++ [step])
  | .Local _ | .Global _ _ _ => none

mutual
  private def polyPlaceMentionsAny (tainted : Std.HashSet Nat) : PolyPlaceExpr → Bool
    | .Local id => tainted.contains id
    | .Global _ _ _ => false
    | .Deref v _ => polyValueMentionsAny tainted v
    | .Field b _ | .Downcast b _ _ => polyPlaceMentionsAny tainted b
    | .Index b i => polyPlaceMentionsAny tainted b || polyValueMentionsAny tainted i

  private def polyValueListMentionsAny (tainted : Std.HashSet Nat) : List PolyValueExpr → Bool
    | [] => false
    | v :: rest => polyValueMentionsAny tainted v || polyValueListMentionsAny tainted rest

  private def polyValueMentionsAny (tainted : Std.HashSet Nat) : PolyValueExpr → Bool
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => false
    | .Tuple es _ => polyValueListMentionsAny tainted es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => polyValueMentionsAny tainted v
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => polyPlaceMentionsAny tainted p
    | .BinOp _ l r => polyValueMentionsAny tainted l || polyValueMentionsAny tainted r
end

private def polyArgMentionsAny (tainted : Std.HashSet Nat) : PolyArgumentExpr → Bool
  | .ByValue v => polyValueMentionsAny tainted v
  | .InPlace p => polyPlaceMentionsAny tainted p

private def listUnionNat (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

private def sortNatsAsc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x =>
    let rec ins : List Nat → List Nat
      | [] => [x]
      | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys
    ins acc) []

mutual
  private def polyPlaceLocalIds : PolyPlaceExpr → List Nat
    | .Local id => [id]
    | .Global _ _ _ => []
    | .Deref v _ => polyValueLocalIds v
    | .Field b _ | .Downcast b _ _ => polyPlaceLocalIds b
    | .Index b i => listUnionNat (polyPlaceLocalIds b) (polyValueLocalIds i)

  private def polyValueListLocalIds : List PolyValueExpr → List Nat
    | [] => []
    | v :: rest => listUnionNat (polyValueLocalIds v) (polyValueListLocalIds rest)

  private def polyValueLocalIds : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .Tuple es _ => polyValueListLocalIds es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => polyValueLocalIds v
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => polyPlaceLocalIds p
    | .BinOp _ l r => listUnionNat (polyValueLocalIds l) (polyValueLocalIds r)
end

private def polyArgLocalIds : PolyArgumentExpr → List Nat
  | .ByValue v => polyValueLocalIds v
  | .InPlace p => polyPlaceLocalIds p

private def listUnionOutTargets (a b : List (Nat × Option (List CyclicProjStep))) :
    List (Nat × Option (List CyclicProjStep)) :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

/-- Monotone points-to summary for a local pointer variable inside `analyzeStaticDepGraph?`:
    `locs` = stack locals in the current function, `params` = parameter indices `0 .. args.length - 1`
    whose pointees `*param_k` are aliased, `unknown = true` if the pointer may alias anything else
    (globals, heap, call return values, aggregate-escaped pointers), in which case writes fail closed
    and reads conservatively over-approximate all address-taken locals and parameters (`R103B-3-H1`). -/
private structure LocalPtsSet where
  locs : List Nat := []
  params : List Nat := []
  unknown : Bool := false
  deriving BEq, Inhabited

private def LocalPtsSet.union (a b : LocalPtsSet) : LocalPtsSet :=
  { locs := sortNatsAsc (listUnionNat a.locs b.locs)
    params := sortNatsAsc (listUnionNat a.params b.params)
    unknown := a.unknown || b.unknown }

private def evalValuePts (pts : Std.HashMap Nat LocalPtsSet) : PolyValueExpr → LocalPtsSet
  | .AddrOf p _ =>
    match monoPlaceRootLocal? p with
    | some dloc => { locs := [dloc] }
    | none =>
      match monoPlaceDerefRootLocal? p with
      | some basePtr => pts.getD basePtr { unknown := true }
      | none => { unknown := true }
  | .Load (.Local src) => pts.getD src { unknown := true }
  | .UnOp (.Cast _) inner => evalValuePts pts inner
  | _ => { unknown := true }

private def evalArgPts (pts : Std.HashMap Nat LocalPtsSet) : PolyArgumentExpr → LocalPtsSet
  | .ByValue v => evalValuePts pts v
  | .InPlace p => evalValuePts pts (.Load p)

mutual
  private def collectPlaceEscapedAddrLocs : PolyPlaceExpr → List Nat
    | .Local _ | .Global _ _ _ => []
    | .Deref v _ => collectNestedEscapedAddrLocs v
    | .Field b _ | .Downcast b _ _ => collectPlaceEscapedAddrLocs b
    | .Index b i => listUnionNat (collectPlaceEscapedAddrLocs b) (collectNestedEscapedAddrLocs i)

  private def collectValueListEscapedAddrLocs : List PolyValueExpr → List Nat
    | [] => []
    | v :: rest => listUnionNat (collectNestedEscapedAddrLocs v) (collectValueListEscapedAddrLocs rest)

  /-- Collect stack locals whose `&loc` appears nested inside aggregates / binary ops rather than as
      a top-level scalar pointer value, poisoning them as `.unknown` for out-pointer tracking. -/
  private def collectNestedEscapedAddrLocs : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .AddrOf p _ =>
      let sub := collectPlaceEscapedAddrLocs p
      match monoPlaceRootLocal? p with
      | some dloc => listUnionNat [dloc] sub
      | none => sub
    | .Tuple es _ => collectValueListEscapedAddrLocs es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => collectNestedEscapedAddrLocs v
    | .GetDiscriminant p _ | .Load p => collectPlaceEscapedAddrLocs p
    | .BinOp _ l r => listUnionNat (collectNestedEscapedAddrLocs l) (collectNestedEscapedAddrLocs r)
end

private def collectTopValueEscapedAddrLocs : PolyValueExpr → List Nat
  | .AddrOf p _ => collectPlaceEscapedAddrLocs p
  | .UnOp (.Cast _) inner => collectTopValueEscapedAddrLocs inner
  | other => collectNestedEscapedAddrLocs other

mutual
  private def collectPlaceEscapedLoadedLocs : PolyPlaceExpr → List Nat
    | .Local _ | .Global _ _ _ => []
    | .Deref v _ => collectNestedEscapedLoadedLocs v
    | .Field b _ | .Downcast b _ _ => collectPlaceEscapedLoadedLocs b
    | .Index b i => listUnionNat (collectPlaceEscapedLoadedLocs b) (collectNestedEscapedLoadedLocs i)

  private def collectValueListEscapedLoadedLocs : List PolyValueExpr → List Nat
    | [] => []
    | v :: rest => listUnionNat (collectNestedEscapedLoadedLocs v) (collectValueListEscapedLoadedLocs rest)

  /-- Collect pointer locals loaded inside aggregates, derefs, or non-cast ops (`let arr = [pp]`,
      `R103B-3-H1`) so their pointees are transitively poisoned when they escape into opaque values. -/
  private def collectNestedEscapedLoadedLocs : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .AddrOf p _ => collectPlaceEscapedLoadedLocs p
    | .Tuple es _ => collectValueListEscapedLoadedLocs es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => collectNestedEscapedLoadedLocs v
    | .GetDiscriminant p _ => collectPlaceEscapedLoadedLocs p
    | .Load p =>
      let sub := collectPlaceEscapedLoadedLocs p
      match monoPlaceRootLocal? p with
      | some lid => listUnionNat [lid] sub
      | none => sub
    | .BinOp _ l r => listUnionNat (collectNestedEscapedLoadedLocs l) (collectNestedEscapedLoadedLocs r)
end

private def collectTopAddrPlaceEscapedLoadedLocs : PolyPlaceExpr → List Nat
  | .Local _ | .Global _ _ _ => []
  | .Deref (.Load (.Local _)) _ => []
  | .Deref (.UnOp (.Cast _) (.Load (.Local _))) _ => []
  | .Deref v _ => collectNestedEscapedLoadedLocs v
  | .Field b _ | .Downcast b _ _ => collectTopAddrPlaceEscapedLoadedLocs b
  | .Index b i => listUnionNat (collectTopAddrPlaceEscapedLoadedLocs b) (collectNestedEscapedLoadedLocs i)

private def collectTopValueEscapedLoadedLocs : PolyValueExpr → List Nat
  | .Load (.Local _) => []
  | .AddrOf p _ => collectTopAddrPlaceEscapedLoadedLocs p
  | .UnOp (.Cast _) inner => collectTopValueEscapedLoadedLocs inner
  | other => collectNestedEscapedLoadedLocs other

private def computeFnLocalPts (pf : PolyFunction) : Std.HashMap Nat LocalPtsSet := Id.run do
  let mut pts : Std.HashMap Nat LocalPtsSet := {}
  for (argLoc, idx) in pf.args.zipIdx do
    pts := pts.insert argLoc { params := [idx] }
  let poisonLoc (m : Std.HashMap Nat LocalPtsSet) (l : Nat) : Std.HashMap Nat LocalPtsSet :=
    m.insert l ((m.getD l {}).union { unknown := true })
  let mut addrTaken : List Nat := []
  for (_, blk) in pf.blocks do
    for st in blk.statements do
      match st with
      | .Assign dest src =>
        addrTaken := listUnionNat addrTaken (collectPlaceEscapedAddrLocs dest)
        addrTaken := listUnionNat addrTaken (collectNestedEscapedAddrLocs src)
        for el in collectPlaceEscapedAddrLocs dest do
          pts := poisonLoc pts el
        for el in collectTopValueEscapedAddrLocs src do
          pts := poisonLoc pts el
      | .PlaceMention p | .SetDiscriminant p _ _ | .Deinit p | .Validate p _ =>
        addrTaken := listUnionNat addrTaken (collectPlaceEscapedAddrLocs p)
        for el in collectPlaceEscapedAddrLocs p do
          pts := poisonLoc pts el
      | .StorageLive _ | .StorageDead _ => pure ()
    match blk.terminator with
    | .Call _ _ args ret _ _ | .CallIndirect _ _ args ret _ _ =>
      addrTaken := listUnionNat addrTaken (collectPlaceEscapedAddrLocs ret)
      for el in collectPlaceEscapedAddrLocs ret do
        pts := poisonLoc pts el
      for a in args do
        match a with
        | .ByValue v =>
          addrTaken := listUnionNat addrTaken (collectNestedEscapedAddrLocs v)
          for el in collectTopValueEscapedAddrLocs v do
            pts := poisonLoc pts el
        | .InPlace p =>
          addrTaken := listUnionNat addrTaken (collectPlaceEscapedAddrLocs p)
          for el in collectPlaceEscapedAddrLocs p do
            pts := poisonLoc pts el
      if let .CallIndirect fnVal _ _ _ _ _ := blk.terminator then
        addrTaken := listUnionNat addrTaken (collectNestedEscapedAddrLocs fnVal)
        for el in collectNestedEscapedAddrLocs fnVal do
          pts := poisonLoc pts el
    | .Intrinsic _ args ret _ =>
      addrTaken := listUnionNat addrTaken (collectPlaceEscapedAddrLocs ret)
      for el in collectPlaceEscapedAddrLocs ret do
        pts := poisonLoc pts el
      for v in args do
        addrTaken := listUnionNat addrTaken (collectNestedEscapedAddrLocs v)
        for el in collectNestedEscapedAddrLocs v do
          pts := poisonLoc pts el
    | .Switch v _ _ | .StartUnwind v _ =>
      addrTaken := listUnionNat addrTaken (collectNestedEscapedAddrLocs v)
      for el in collectNestedEscapedAddrLocs v do
        pts := poisonLoc pts el
    | .Drop place _ _ _ _ _ packedSub? _ =>
      addrTaken := listUnionNat addrTaken (collectPlaceEscapedAddrLocs place)
      for el in collectPlaceEscapedAddrLocs place do
        pts := poisonLoc pts el
      if let some dloc := monoPlaceRootLocal? place then
        addrTaken := listUnionNat addrTaken [dloc]
      if let some (subBase, _, _) := packedSub? then
        addrTaken := listUnionNat addrTaken (collectPlaceEscapedAddrLocs subBase)
        for el in collectPlaceEscapedAddrLocs subBase do
          pts := poisonLoc pts el
        if let some dloc := monoPlaceRootLocal? subBase then
          addrTaken := listUnionNat addrTaken [dloc]
    | _ => pure ()
  addrTaken := sortNatsAsc addrTaken
  let poisonPtsLocs (m : Std.HashMap Nat LocalPtsSet) (seedLocs : List Nat) :
      Std.HashMap Nat LocalPtsSet := Id.run do
    let mut res := m
    let mut visited : List Nat := []
    let mut frontier : List Nat := seedLocs
    let maxSteps := addrTaken.length + pf.locals.length + 2
    for _ in [0:maxSteps] do
      if frontier.isEmpty then break
      let mut next : List Nat := []
      for tl in frontier do
        if !visited.contains tl then
          visited := tl :: visited
          let prev := res.getD tl {}
          res := poisonLoc res tl
          for nl in prev.locs do
            if !visited.contains nl && !next.contains nl then
              next := nl :: next
          if prev.unknown then
            for al in addrTaken do
              if !visited.contains al && !next.contains al then
                next := al :: next
      frontier := next
    return res
  let poisonEscapedLoaded (m : Std.HashMap Nat LocalPtsSet) (loadedLocs : List Nat) :
      Std.HashMap Nat LocalPtsSet := Id.run do
    let mut res := m
    for ll in loadedLocs do
      let lp := res.getD ll {}
      if !lp.locs.isEmpty then
        res := poisonPtsLocs res lp.locs
    return res
  let maxIter := 2 * (pf.locals.length + pf.args.length) + 8
  let mut conv := false
  for _ in [0:maxIter] do
    let prev := pts
    for (_, blk) in pf.blocks do
      for st in blk.statements do
        match st with
        | .Assign dest src =>
          pts := poisonEscapedLoaded pts (collectTopValueEscapedLoadedLocs src)
          pts := poisonEscapedLoaded pts (collectPlaceEscapedLoadedLocs dest)
          match dest with
          | .Local l =>
            let sp := evalValuePts pts src
            pts := pts.insert l ((pts.getD l {}).union sp)
          | _ =>
            let sp := evalValuePts pts src
            if !sp.locs.isEmpty then
              pts := poisonPtsLocs pts sp.locs
            match monoPlaceRootLocal? dest with
            | some l => pts := poisonLoc pts l
            | none =>
              match monoPlaceDerefRootLocal? dest with
              | some ptrLoc =>
                let p := pts.getD ptrLoc { unknown := true }
                if p.unknown then
                  pts := poisonPtsLocs pts addrTaken
                else
                  pts := poisonPtsLocs pts p.locs
              | none =>
                pts := poisonPtsLocs pts addrTaken
        | _ => pure ()
      match blk.terminator with
      | .Call _ _ args ret _ _ | .CallIndirect _ _ args ret _ _ =>
        pts := poisonEscapedLoaded pts (collectPlaceEscapedLoadedLocs ret)
        match monoPlaceRootLocal? ret with
        | some rloc => pts := poisonLoc pts rloc
        | none =>
          match monoPlaceDerefRootLocal? ret with
          | some ptrLoc =>
            let p := pts.getD ptrLoc { unknown := true }
            if p.unknown then pts := poisonPtsLocs pts addrTaken
            else pts := poisonPtsLocs pts p.locs
          | none =>
            pts := poisonPtsLocs pts addrTaken
        for a in args do
          match a with
          | .ByValue v => pts := poisonEscapedLoaded pts (collectTopValueEscapedLoadedLocs v)
          | .InPlace p => pts := poisonEscapedLoaded pts (collectPlaceEscapedLoadedLocs p)
          let ap := evalArgPts pts a
          if !ap.locs.isEmpty then
            pts := poisonPtsLocs pts ap.locs
      | .Intrinsic _ args ret _ =>
        pts := poisonEscapedLoaded pts (collectPlaceEscapedLoadedLocs ret)
        match monoPlaceRootLocal? ret with
        | some rloc => pts := poisonLoc pts rloc
        | none =>
          pts := poisonPtsLocs pts addrTaken
        for v in args do
          pts := poisonEscapedLoaded pts (collectNestedEscapedLoadedLocs v)
          let vp := evalValuePts pts v
          if !vp.locs.isEmpty then
            pts := poisonPtsLocs pts vp.locs
      | .Drop place _ _ _ _ _ packedSub? _ =>
        pts := poisonEscapedLoaded pts (collectPlaceEscapedLoadedLocs place)
        if let some l := monoPlaceRootLocal? place then
          pts := poisonPtsLocs pts [l]
        if let some (subBase, _, _) := packedSub? then
          pts := poisonEscapedLoaded pts (collectPlaceEscapedLoadedLocs subBase)
          if let some l := monoPlaceRootLocal? subBase then
            pts := poisonPtsLocs pts [l]
      | _ => pure ()
    let same :=
      pts.size == prev.size &&
      pts.fold (fun ok k v => ok && prev.get? k == some v) true
    if same then
      conv := true
      break
  let allParams := List.range pf.args.length
  let topSet : LocalPtsSet := { locs := addrTaken, params := allParams, unknown := true }
  let mut finalPts : Std.HashMap Nat LocalPtsSet := {}
  if !conv then
    for (lid, _) in pf.locals do
      finalPts := finalPts.insert lid topSet
    return finalPts
  for (lid, _) in pf.locals do
    match pts.get? lid with
    | some ps =>
      if ps.unknown then
        finalPts := finalPts.insert lid {
          locs := sortNatsAsc (listUnionNat ps.locs addrTaken)
          params := allParams
          unknown := true
        }
      else
        finalPts := finalPts.insert lid ps
    | none =>
      finalPts := finalPts.insert lid topSet
  return finalPts

/-- Pure intra-procedural local out-pointer target map for `noRetagTrees` propagation (`R41D`, `C3-M1`, `R92-H1`):
    maps each pointer local `ptrLoc` (`_tmp = &mut s.f`, reborrow `&mut *ptrLoc`, or copy/cast) to
    candidate stack locals `(s, pathOpt)` whose sub-place may be written through `*ptrLoc`.
    Integrates sound `computeFnLocalPts` over-approximation when a pointer local is poisoned (`R103B-3-H1`). -/
private def computeLocalOutPtrTargets (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localTys : Nat → Option Ty) (pfun : PolyFunction) :
    Std.HashMap Nat (List (Nat × Option (List CyclicProjStep))) := Id.run do
  let pts := computeFnLocalPts pfun
  let mut targets : Std.HashMap Nat (List (Nat × Option (List CyclicProjStep))) := {}
  let addTargets (m : Std.HashMap Nat (List (Nat × Option (List CyclicProjStep))))
      (dst : Nat) (ts : List (Nat × Option (List CyclicProjStep))) :
      Std.HashMap Nat (List (Nat × Option (List CyclicProjStep))) :=
    if ts.isEmpty then m else m.insert dst (listUnionOutTargets (m.getD dst []) ts)
  for (lid, _) in pfun.locals do
    let ps := pts.getD lid { unknown := true }
    if ps.unknown && !ps.locs.isEmpty then
      targets := addTargets targets lid (ps.locs.map fun tl => (tl, none))
  let rec rhsTargets (m : Std.HashMap Nat (List (Nat × Option (List CyclicProjStep)))) :
      PolyValueExpr → List (Nat × Option (List CyclicProjStep))
    | .AddrOf p _ =>
      match monoPlaceLocalProjPath? T bundle env localTys p with
      | some (rootLoc, path) => [(rootLoc, if path.length <= 7 then some path else none)]
      | none =>
        match monoPlaceDerefProjPath? T bundle env localTys p with
        | some (basePtr, dpath) =>
          (m.getD basePtr []).map fun (rl, pOpt) =>
            match pOpt with
            | some pref =>
              if pref.length + dpath.length <= 7 then (rl, some (pref ++ dpath)) else (rl, none)
            | none => (rl, none)
        | none => []
    | .Load (.Local src) => m.getD src []
    | .UnOp _ inner => rhsTargets m inner
    | _ => []
  let maxIter := pfun.locals.length + 4
  for _ in [0:maxIter] do
    let prevSum := targets.fold (fun acc _ ts => acc + ts.length) 0
    for (_, blk) in pfun.blocks do
      for s in blk.statements do
        if let .Assign (.Local dst) src := s then
          targets := addTargets targets dst (rhsTargets targets src)
    let curSum := targets.fold (fun acc _ ts => acc + ts.length) 0
    if curSum == prevSum then break
  return targets

/-- 2-level interprocedural parameter summary (`R8-H2`, `C3-M1`):
    - `d1`: function may directly dereference arg (1 hop, reading `*arg`).
    - `dDeep`: function may dereference a value loaded through `arg` (≥2 hops, e.g. `arg.next.val`).
    - `retDir`: `arg` (or an address-only projection of `arg`) may flow directly to return local.
    - `retLoad`: a value loaded through ≥1 deref of `arg` may flow to return local.
    - `outDir`: parameter indices `k` into whose `*arg_k` this `arg` may be stored without deref.
    - `outLoad`: parameter indices `k` into whose `*arg_k` a value loaded through `arg` may be stored. -/
structure ArgDerefSummary where
  d1 : Bool := false
  dDeep : Bool := false
  retDir : Bool := false
  retLoad : Bool := false
  outDir : List Nat := []
  outLoad : List Nat := []
  deriving BEq, Inhabited

/-- Result of evaluating a place/value under taint sets `(t0, t1, tInd)` (`C3-M1`, `R92-H1`):
    - `tree0`: field-sensitive taint tree for values carrying `arg` directly (depth 1).
    - `has1`: carries a value loaded by dereferencing `arg` (≥1 deref).
    - `hasInd`: carries the address of a stack local that holds `arg` (`&r`, depth 2). -/
private structure TaintEval2 where
  tree0 : CyclicTaintTree := .clean
  has1 : Bool := false
  hasInd : Bool := false
  d1 : Bool := false
  dDeep : Bool := false

private def TaintEval2.has0 (e : TaintEval2) : Bool := e.tree0 != .clean

private def TaintEval2.or (a b : TaintEval2) : TaintEval2 :=
  { tree0 := CyclicTaintTree.join a.tree0 b.tree0
    has1 := a.has1 || b.has1
    hasInd := a.hasInd || b.hasInd
    d1 := a.d1 || b.d1
    dDeep := a.dDeep || b.dDeep }

private def isLazyStatic (bundle : PolyBundle) (gid : Nat) : Bool :=
  match bundle.globals.find? (·.id == gid) with
  | some g => g.isStatic && g.bytes.isNone
  | none => false

private def relocLazyStaticsOf (bundle : PolyBundle) (gid : Nat)
    (visited : List Nat := []) (fuel : Nat := 32) : List Nat :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if visited.contains gid then []
    else match bundle.globals.find? (·.id == gid) with
    | none => []
    | some g =>
      let selfList := if g.isStatic && g.bytes.isNone then [gid] else []
      let visited' := gid :: visited
      g.relocations.foldl (fun acc rel =>
        listUnionNat acc (relocLazyStaticsOf bundle rel.globalId visited' fuel')) selfList
termination_by structural fuel

private def constRelocLazyStatics (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (c : PolyConst) : List Nat :=
  match c with
  | .GlobalRef declId _ _ => relocLazyStaticsOf bundle declId
  | .TraitConst trId constId =>
    match resolveTraitRef? T bundle env trId with
    | .ok (.Impl implId _ _ _) =>
      match bundle.traitImpls.find? (·.id == implId) with
      | some timpl =>
        match timpl.consts.find? (·.1 == constId) with
        | some (_, gref) => relocLazyStaticsOf bundle gref.declId
        | none => []
      | none => []
    | _ => []
  | _ => []

mutual
  private def polyPlaceRelocGids (bundle : PolyBundle) (constGids : PolyConst → List Nat)
      (p : PolyPlaceExpr) (fuel : Nat := 128) : List Nat :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match p with
      | .Local _ => []
      | .Global declId _ _ => relocLazyStaticsOf bundle declId
      | .Deref v _ => polyValueRelocGids bundle constGids v fuel'
      | .Field b _ | .Downcast b _ _ => polyPlaceRelocGids bundle constGids b fuel'
      | .Index b i =>
        listUnionNat (polyPlaceRelocGids bundle constGids b fuel')
          (polyValueRelocGids bundle constGids i fuel')
  termination_by structural fuel

  private def polyValueListRelocGids (bundle : PolyBundle) (constGids : PolyConst → List Nat)
      (vs : List PolyValueExpr) (fuel : Nat := 128) : List Nat :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match vs with
      | [] => []
      | v :: rest =>
        listUnionNat (polyValueRelocGids bundle constGids v fuel')
          (polyValueListRelocGids bundle constGids rest fuel')
  termination_by structural fuel

  private def polyValueRelocGids (bundle : PolyBundle) (constGids : PolyConst → List Nat)
      (v : PolyValueExpr) (fuel : Nat := 128) : List Nat :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match v with
      | .Constant c _ => constGids c
      | .SizeOf _ | .AlignOf _ => []
      | .Tuple es _ => polyValueListRelocGids bundle constGids es fuel'
      | .Repeat v' _ _ | .Union _ v' _ | .Variant _ _ v' _ | .UnOp _ v' =>
        polyValueRelocGids bundle constGids v' fuel'
      | .GetDiscriminant p _ | .Load p | .AddrOf p _ =>
        polyPlaceRelocGids bundle constGids p fuel'
      | .BinOp _ l r =>
        listUnionNat (polyValueRelocGids bundle constGids l fuel')
          (polyValueRelocGids bundle constGids r fuel')
  termination_by structural fuel
end

private def polyArgRelocGids (bundle : PolyBundle) (constGids : PolyConst → List Nat)
    (a : PolyArgumentExpr) : List Nat :=
  match a with
  | .ByValue v => polyValueRelocGids bundle constGids v
  | .InPlace p => polyPlaceRelocGids bundle constGids p

mutual
  private def evalPlaceTaint2 (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (localTys : Nat → Option Ty) (pts : Std.HashMap Nat LocalPtsSet)
      (t0 : Std.HashMap Nat CyclicTaintTree)
      (t1 tInd pOut0 pOut1 : Std.HashSet Nat) (p : PolyPlaceExpr) (fuel : Nat := 128) : TaintEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      match p with
      | .Local id => { tree0 := t0.getD id .clean, has1 := t1.contains id, hasInd := tInd.contains id }
      | .Global _ _ _ => {}
      | .Deref v _ =>
        let vr := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 v fuel'
        let (extra0, extra1) : Bool × Bool :=
          match derefOperandLocal? v with
          | some ptrLoc =>
            let ps := pts.getD ptrLoc { unknown := true }
            (ps.locs.any (fun l => (t0.getD l .clean) != .clean) || ps.params.any pOut0.contains,
             ps.locs.any t1.contains || ps.params.any pOut1.contains)
          | none => (false, false)
        { tree0 := if vr.hasInd || extra0 then .leaf else .clean
          has1 := vr.has0 || vr.has1 || extra1
          hasInd := false
          d1 := vr.d1 || vr.has0
          dDeep := vr.dDeep || vr.has1 }
      | .Field b idx =>
        let br := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 b fuel'
        let tree' := match polyPlaceResolvedTy? T bundle env localTys b with
          | some (.Tuple ..) => br.tree0.projectField idx
          | _ => if br.tree0 == .clean then .clean else .leaf
        { br with tree0 := tree' }
      | .Downcast b adtId vIdx =>
        let br := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 b fuel'
        let disc := variantDiscOrIdx bundle adtId vIdx
        { br with tree0 := br.tree0.projectVariant disc }
      | .Index b i =>
        let br := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 b fuel'
        let ir := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 i fuel'
        let tree' := match polyPlaceResolvedTy? T bundle env localTys b, constArrayIndexNat? env i with
          | some (.Array ..), some k => br.tree0.projectField k
          | _, _ =>
            match br.tree0 with
            | .clean => .clean
            | .fields fs => fs.foldl (fun acc (_, sub) => CyclicTaintTree.join acc sub) .clean
            | _ => .leaf
        { tree0 := tree', has1 := br.has1, hasInd := br.hasInd,
          d1 := br.d1 || ir.d1, dDeep := br.dDeep || ir.dDeep }
  termination_by structural fuel

  /-- Evaluate `target` in `AddrOf target _`:
      - If `target` is a direct stack local projection (`&r`, no `.Deref`), shift `has0` up to
        `hasInd` (depth 2) without dereferencing `r` (`C3-M1`).
      - If `target` is a reborrow (`&*v` / `&(*v).field`), strip the outermost `.Deref` without
        counting it as a memory read. -/
  private def evalAddrTargetTaint2 (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (localTys : Nat → Option Ty) (pts : Std.HashMap Nat LocalPtsSet)
      (t0 : Std.HashMap Nat CyclicTaintTree)
      (t1 tInd pOut0 pOut1 : Std.HashSet Nat) (p : PolyPlaceExpr) (fuel : Nat := 128) : TaintEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      if (monoPlaceRootLocal? p).isSome then
        let pr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 p fuel'
        { tree0 := .clean, has1 := pr.has1, hasInd := pr.has0 || pr.hasInd, d1 := pr.d1, dDeep := pr.dDeep }
      else
        evalReborrowTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 p fuel'
  termination_by structural fuel

  private def evalReborrowTargetTaint2 (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (localTys : Nat → Option Ty) (pts : Std.HashMap Nat LocalPtsSet)
      (t0 : Std.HashMap Nat CyclicTaintTree)
      (t1 tInd pOut0 pOut1 : Std.HashSet Nat) (p : PolyPlaceExpr) (fuel : Nat := 128) : TaintEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      match p with
      | .Local id => { tree0 := t0.getD id .clean, has1 := t1.contains id, hasInd := tInd.contains id }
      | .Global _ _ _ => {}
      | .Deref v _ => evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 v fuel'
      | .Field b idx =>
        let br := evalReborrowTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 b fuel'
        let tree' := match polyPlaceResolvedTy? T bundle env localTys b with
          | some (.Tuple ..) => br.tree0.projectField idx
          | _ => if br.tree0 == .clean then .clean else .leaf
        { br with tree0 := tree' }
      | .Downcast b adtId vIdx =>
        let br := evalReborrowTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 b fuel'
        let disc := variantDiscOrIdx bundle adtId vIdx
        { br with tree0 := br.tree0.projectVariant disc }
      | .Index b i =>
        let br := evalReborrowTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 b fuel'
        let ir := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 i fuel'
        let tree' := match polyPlaceResolvedTy? T bundle env localTys b, constArrayIndexNat? env i with
          | some (.Array ..), some k => br.tree0.projectField k
          | _, _ =>
            match br.tree0 with
            | .clean => .clean
            | .fields fs => fs.foldl (fun acc (_, sub) => CyclicTaintTree.join acc sub) .clean
            | _ => .leaf
        { tree0 := tree', has1 := br.has1, hasInd := br.hasInd,
          d1 := br.d1 || ir.d1, dDeep := br.dDeep || ir.dDeep }
  termination_by structural fuel

  private def evalTupleTaint2 (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (localTys : Nat → Option Ty) (pts : Std.HashMap Nat LocalPtsSet)
      (t0 : Std.HashMap Nat CyclicTaintTree)
      (t1 tInd pOut0 pOut1 : Std.HashSet Nat) (vs : List PolyValueExpr) (idx : Nat)
      (fuel : Nat := 128) : List (Nat × CyclicTaintTree) × TaintEval2 :=
    match fuel with
    | 0 => ([], {})
    | fuel' + 1 =>
      match vs with
      | [] => ([], {})
      | v :: rest =>
        let r := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 v fuel'
        let (restFs, restEval) := evalTupleTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 rest (idx + 1) fuel'
        let fs := if r.tree0 == .clean then restFs else (idx, r.tree0) :: restFs
        (fs, {
          tree0 := .clean
          has1 := r.has1 || restEval.has1
          hasInd := r.hasInd || restEval.hasInd
          d1 := r.d1 || restEval.d1
          dDeep := r.dDeep || restEval.dDeep
        })
  termination_by structural fuel

  private def evalValueTaint2 (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (localTys : Nat → Option Ty) (pts : Std.HashMap Nat LocalPtsSet)
      (t0 : Std.HashMap Nat CyclicTaintTree)
      (t1 tInd pOut0 pOut1 : Std.HashSet Nat) (v : PolyValueExpr) (fuel : Nat := 128) : TaintEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      match v with
      | .Constant _ _ | .SizeOf _ | .AlignOf _ => {}
      | .Tuple es _ =>
        let (fs, restEval) := evalTupleTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 es 0 fuel'
        { restEval with tree0 := CyclicTaintTree.mkFields fs }
      | .Variant adtId vIdx v' _ =>
        let r := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 v' fuel'
        let disc := variantDiscOrIdx bundle adtId vIdx
        { r with tree0 := CyclicTaintTree.mkVariants [(disc, r.tree0)] }
      | .Repeat v' _ _ | .Union _ v' _ | .UnOp _ v' =>
        let r := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 v' fuel'
        { r with tree0 := if r.has0 then .leaf else .clean }
      | .GetDiscriminant p _ =>
        let pr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 p fuel'
        { pr with tree0 := .clean, has1 := false, hasInd := false }
      | .Load p => evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 p fuel'
      | .AddrOf p _ => evalAddrTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 p fuel'
      | .BinOp _ l r =>
        let lr := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 l fuel'
        let rr := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 r fuel'
        { tree0 := if lr.has0 || rr.has0 then .leaf else .clean
          has1 := lr.has1 || rr.has1
          hasInd := lr.hasInd || rr.hasInd
          d1 := lr.d1 || rr.d1
          dDeep := lr.dDeep || rr.dDeep }
  termination_by structural fuel
end

private def evalArgTaint2 (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localTys : Nat → Option Ty) (pts : Std.HashMap Nat LocalPtsSet)
    (t0 : Std.HashMap Nat CyclicTaintTree)
    (t1 tInd pOut0 pOut1 : Std.HashSet Nat) : PolyArgumentExpr → TaintEval2
  | .ByValue v => evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 v
  | .InPlace p => evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 p

/-- Static GID evaluation result with 2-level local indirection tracking (`C3-M1`):
    - `d1`: static GIDs whose address is carried directly at depth 1 (`&B`).
    - `d2`: static GIDs behind one extra stack-local address-of (`&r` where `r` holds `&B`).
    - `read`: static GIDs actually dereferenced / value-read. -/
private structure GidEval2 where
  d1 : List Nat := []
  d2 : List Nat := []
  read : List Nat := []

private def GidEval2.union (a b : GidEval2) : GidEval2 :=
  { d1 := listUnionNat a.d1 b.d1
    d2 := listUnionNat a.d2 b.d2
    read := listUnionNat a.read b.read }

mutual
  private def evalPlaceGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat × List Nat)
      (constGids : PolyConst → List Nat)
      (globalPlaceGids : Nat → Bool × List Nat)
      (p : PolyPlaceExpr) (fuel : Nat := 128) : GidEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      match p with
      | .Local id =>
        { d1 := locTaint.getD id [], d2 := locIndirectTaint.getD id [], read := [] }
      | .Global declId _ _ =>
        let (isLazy, relocs) := globalPlaceGids declId
        if isLazy then
          let (sd1, sd2) := storedOf declId
          { d1 := sd1, d2 := sd2, read := [declId] }
        else { d1 := relocs }
      | .Deref v _ =>
        let vr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids v fuel'
        let readGids := listUnionNat vr.read vr.d1
        let loadedD1 := vr.d1.foldl (fun acc g => listUnionNat acc (storedOf g).1) []
        let loadedD2 := vr.d1.foldl (fun acc g => listUnionNat acc (storedOf g).2) []
        let (extraAliasD1, extraAliasD2) : List Nat × List Nat :=
          match derefOperandLocal? v with
          | some ptrLoc =>
            let ps := pts.getD ptrLoc { unknown := true }
            let d1Locs := ps.locs.foldl (fun acc l => listUnionNat acc (locTaint.getD l [])) []
            let d2Locs := ps.locs.foldl (fun acc l => listUnionNat acc (locIndirectTaint.getD l [])) []
            (ps.params.foldl (fun acc pi => listUnionNat acc (paramOutTaint.getD pi [])) d1Locs, d2Locs)
          | none => ([], [])
        { d1 := listUnionNat (listUnionNat loadedD1 vr.d2) extraAliasD1
          d2 := listUnionNat loadedD2 extraAliasD2
          read := readGids }
      | .Field b _ | .Downcast b _ _ =>
        evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids b fuel'
      | .Index b i =>
        let br := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids b fuel'
        let ir := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids i fuel'
        { d1 := br.d1, d2 := br.d2, read := listUnionNat br.read ir.read }
  termination_by structural fuel

  private def evalAddrTargetGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat × List Nat)
      (constGids : PolyConst → List Nat)
      (globalPlaceGids : Nat → Bool × List Nat)
      (p : PolyPlaceExpr) (fuel : Nat := 128) : GidEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      if (monoPlaceRootLocal? p).isSome then
        let pr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids p fuel'
        { d1 := [], d2 := listUnionNat pr.d1 pr.d2, read := pr.read }
      else
        evalReborrowTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids p fuel'
  termination_by structural fuel

  private def evalReborrowTargetGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat × List Nat)
      (constGids : PolyConst → List Nat)
      (globalPlaceGids : Nat → Bool × List Nat)
      (p : PolyPlaceExpr) (fuel : Nat := 128) : GidEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      match p with
      | .Local id =>
        { d1 := locTaint.getD id [], d2 := locIndirectTaint.getD id [], read := [] }
      | .Global declId _ _ =>
        let (isLazy, relocs) := globalPlaceGids declId
        if isLazy then { d1 := [declId] }
        else { d2 := relocs }
      | .Deref v _ =>
        evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids v fuel'
      | .Field b _ | .Downcast b _ _ =>
        evalReborrowTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids b fuel'
      | .Index b i =>
        let br := evalReborrowTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids b fuel'
        let ir := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids i fuel'
        { d1 := br.d1, d2 := br.d2, read := listUnionNat br.read ir.read }
  termination_by structural fuel

  private def evalValueListGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat × List Nat)
      (constGids : PolyConst → List Nat)
      (globalPlaceGids : Nat → Bool × List Nat)
      (vs : List PolyValueExpr) (fuel : Nat := 128) : GidEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      match vs with
      | [] => {}
      | v :: rest =>
        (evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids v fuel').union
          (evalValueListGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids rest fuel')
  termination_by structural fuel

  private def evalValueGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat × List Nat)
      (constGids : PolyConst → List Nat)
      (globalPlaceGids : Nat → Bool × List Nat)
      (v : PolyValueExpr) (fuel : Nat := 128) : GidEval2 :=
    match fuel with
    | 0 => {}
    | fuel' + 1 =>
      match v with
      | .Constant c _ => { d1 := constGids c }
      | .SizeOf _ | .AlignOf _ => {}
      | .Tuple es _ =>
        evalValueListGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids es fuel'
      | .Repeat v' _ _ | .Union _ v' _ | .Variant _ _ v' _ | .UnOp _ v' =>
        evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids v' fuel'
      | .GetDiscriminant p _ | .Load p =>
        evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids p fuel'
      | .AddrOf p _ =>
        evalAddrTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids p fuel'
      | .BinOp _ l r =>
        (evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids l fuel').union
          (evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids r fuel')
  termination_by structural fuel
end

private def evalArgGids2 (pts : Std.HashMap Nat LocalPtsSet)
    (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
    (storedOf : Nat → List Nat × List Nat)
    (constGids : PolyConst → List Nat)
    (globalPlaceGids : Nat → Bool × List Nat) : PolyArgumentExpr → GidEval2
  | .ByValue v => evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids v
  | .InPlace p => evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids p

structure StaticDepGraph where
  fns : Array (Nat × MonoEnv × PolyFunction)
  staticInitFn : List (Nat × Nat)
  fnAddrStatics : Array (List Nat)
  fnReadStatics : Array (List Nat)
  fnRetStatics : Array (List Nat)
  fnOutStatics : Array (List (Nat × List Nat)) := #[]
  argSum : Std.HashMap (Nat × Nat) ArgDerefSummary := {}

private def staticTransitiveAddrGids (gr : StaticDepGraph) (seed : Nat) : List Nat := Id.run do
  let directOf (g : Nat) : List Nat :=
    match gr.staticInitFn.find? (·.1 == g) with
    | some (_, idx) => gr.fnAddrStatics[idx]!
    | none => []
  let mut closure : List Nat := []
  let mut frontier : List Nat := [seed]
  for _ in [0:gr.staticInitFn.length + 1] do
    let mut next : List Nat := []
    for g in frontier do
      for h in directOf g do
        if !closure.contains h then
          closure := h :: closure
          next := h :: next
    if next.isEmpty then break
    frontier := next
  return closure

private def expandTransitiveAddrGids (gr : StaticDepGraph) (seeds : List Nat) : List Nat :=
  seeds.foldl (fun acc g => listUnionNat acc (g :: staticTransitiveAddrGids gr g)) []

private def resolveStaticInitFun? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat) :
    Except String (Nat × MonoEnv × PolyFunction) := do
  let some g := bundle.globals.find? (·.id == gid)
    | throw s!"missing static global #{gid}"
  if !g.isStatic then
    throw s!"StaticInitAddr target `{g.name}` (#{g.id}) is not a static"
  if g.isThreadLocal then
    throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
  let some initFid := g.initFun?
    | throw s!"missing bytes for global `{g.name}` (#{g.id})"
  let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let initPf ← findFun? bundle initFid
  if !initPf.args.isEmpty then
    throw s!"static `{g.name}` (#{g.id}) initializer `{initPf.name}` expects {initPf.args.length} arguments"
  let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle emptyEnv · true)
  let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle emptyEnv)
  let iTrs ← g.initTraitRefs.mapM (resolveTraitRef? T bundle emptyEnv)
  let initEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
  return (initFid, initEnv, initPf)

/-- Discover all lazy statics and concrete `inStaticInit` functions reachable from
    `rootFns` and `rootStaticGids`, compute a conservative 2-level interprocedural parameter-deref
    summary (`ArgDerefSummary`), and derive per-function `(addrStatics, readStatics, retStatics)`
    summaries including indirect derefs through pointers stored inside other statics (`R8-H2`).
    Fails closed if any fixed-point loop fails to converge (`R8-H3`). -/
@[nospecialize] private def analyzeStaticDepGraph? (T : Type) [Target T] (bundle : PolyBundle)
    (rootFns : List (Nat × MonoEnv)) (rootStaticGids : List Nat) :
    Except String StaticDepGraph := do
  let mut fns : Array (Nat × MonoEnv × PolyFunction) := #[]
  let mut staticInitFn : List (Nat × Nat) := []
  let mut fnQueue : List Nat := []
  let mut gidQueue : List Nat := rootStaticGids
  let mut seenGids : List Nat := []

  let findOrAddFn (fnsArr : Array (Nat × MonoEnv × PolyFunction)) (q : List Nat)
      (fid : Nat) (env : MonoEnv) : Except String (Nat × Array (Nat × MonoEnv × PolyFunction) × List Nat) := do
    match fnsArr.findIdx? (fun (f, e, _) => f == fid && e == env) with
    | some idx => return (idx, fnsArr, q)
    | none =>
      let pf ← findFun? bundle fid
      let idx := fnsArr.size
      return (idx, fnsArr.push (fid, env, pf), q ++ [idx])

  for (fid, env) in rootFns do
    let (_, fns', q') ← findOrAddFn fns fnQueue fid env
    fns := fns'; fnQueue := q'

  -- Discover reachable call graph & lazy statics (bounded).
  let maxDiscover := 512
  for _ in [0:maxDiscover] do
    if let gid :: restG := gidQueue then
      gidQueue := restG
      if !seenGids.contains gid then
        seenGids := gid :: seenGids
        let (initFid, initEnv, _) ← resolveStaticInitFun? T bundle gid
        let (fnIdx, fns', q') ← findOrAddFn fns fnQueue initFid initEnv
        fns := fns'; fnQueue := q'
        staticInitFn := (gid, fnIdx) :: staticInitFn
    else if let fnIdx :: restF := fnQueue then
      fnQueue := restF
      let some (_, env, pf) := fns[fnIdx]? | continue
      let constGids := constRelocLazyStatics T bundle env
      let pushRelocGids (gs : List Nat) (q : List Nat) : List Nat :=
        gs.foldl (fun acc g => if !seenGids.contains g && !acc.contains g then g :: acc else acc) q
      for (_, blk) in pf.blocks do
        for st in blk.statements do
          match st with
          | .Assign dest src =>
            gidQueue := pushRelocGids (polyPlaceRelocGids bundle constGids dest) gidQueue
            gidQueue := pushRelocGids (polyValueRelocGids bundle constGids src) gidQueue
          | .PlaceMention p | .SetDiscriminant p _ _ | .Deinit p | .Validate p _ =>
            gidQueue := pushRelocGids (polyPlaceRelocGids bundle constGids p) gidQueue
          | .StorageLive _ | .StorageDead _ => pure ()
        match blk.terminator with
        | .Switch v _ _ | .StartUnwind v _ =>
          gidQueue := pushRelocGids (polyValueRelocGids bundle constGids v) gidQueue
        | .Intrinsic _ args ret _ =>
          gidQueue := pushRelocGids (polyPlaceRelocGids bundle constGids ret) gidQueue
          for a in args do
            gidQueue := pushRelocGids (polyValueRelocGids bundle constGids a) gidQueue
        | .Call callee _ args ret _ _ =>
          gidQueue := pushRelocGids (polyPlaceRelocGids bundle constGids ret) gidQueue
          for a in args do
            gidQueue := pushRelocGids (polyArgRelocGids bundle constGids a) gidQueue
          match resolveCalleeFull? T bundle env callee with
          | .ok (.staticInitAddr gid) =>
            if !seenGids.contains gid then gidQueue := gid :: gidQueue
          | .ok (.mono ck) =>
            if !(fns.any (fun (f, e, _) => f == ck.funId && e == ck.env)) && fns.size >= maxDiscover then
              throw "static initializer dependency graph exceeded analysis limit"
            let (_, fns', q') ← findOrAddFn fns fnQueue ck.funId ck.env
            fns := fns'; fnQueue := q'
          | _ => pure ()
        | .CallIndirect fnVal _ args ret _ _ =>
          gidQueue := pushRelocGids (polyValueRelocGids bundle constGids fnVal) gidQueue
          gidQueue := pushRelocGids (polyPlaceRelocGids bundle constGids ret) gidQueue
          for a in args do
            gidQueue := pushRelocGids (polyArgRelocGids bundle constGids a) gidQueue
        | .Drop place _ callee _ _ _ packedSub? _ =>
          gidQueue := pushRelocGids (polyPlaceRelocGids bundle constGids place) gidQueue
          if let some (subBase, _, _) := packedSub? then
            gidQueue := pushRelocGids (polyPlaceRelocGids bundle constGids subBase) gidQueue
          match resolveCalleeFull? T bundle env callee with
          | .ok rc =>
            if (dropCalleeNeedsDrop? T bundle env callee rc).toOption.getD true then
              match rc with
              | .staticInitAddr gid =>
                if !seenGids.contains gid then gidQueue := gid :: gidQueue
              | .mono ck =>
                if !(fns.any (fun (f, e, _) => f == ck.funId && e == ck.env)) && fns.size >= maxDiscover then
                  throw "static initializer dependency graph exceeded analysis limit"
                let (_, fns', q') ← findOrAddFn fns fnQueue ck.funId ck.env
                fns := fns'; fnQueue := q'
              | _ => pure ()
          | .error _ => pure ()
        | _ => pure ()
    else
      break

  if !gidQueue.isEmpty || !fnQueue.isEmpty then
    throw "static initializer dependency graph exceeded analysis limit"

  -- Precompute intra-procedural points-to summaries and resolved local types (`C3-M1`, `R93`).
  let fnPts : Array (Std.HashMap Nat LocalPtsSet) :=
    fns.map fun (_, _, pf) => computeFnLocalPts pf
  let fnLocalTys : Array (Std.HashMap Nat Ty) :=
    fns.map fun (_, env, pf) =>
      pf.locals.foldl (fun acc (lid, ptId) =>
        match (resolvePolyTy? T bundle env ptId).toOption with
        | some ty => acc.insert lid ty
        | none => acc) {}

  -- Pass 1: 2-level interprocedural fixed point for `argSum[(fnIdx, argIdx)]` (`R8-H2`, `C3-M1`).
  let nFns := fns.size
  let totalArgs : Nat := fns.foldl (fun acc (_, _, pf) => acc + pf.args.length) 0
  let maxParams : Nat := fns.foldl (fun acc (_, _, pf) => max acc pf.args.length) 0
  let maxArgOuter := (2 * maxParams + 4) * totalArgs + 4
  let mut argSum : Std.HashMap (Nat × Nat) ArgDerefSummary := {}
  let mut pass1Conv := false
  for _ in [0:maxArgOuter] do
    let mut changed := false
    for fnIdx in [0:nFns] do
      let some (_, env, pf) := fns[fnIdx]? | continue
      let pts := fnPts[fnIdx]!
      let localTys : Nat → Option Ty := fun lid => fnLocalTys[fnIdx]!.get? lid
      for (argLoc, argIdx) in pf.args.zipIdx do
        let prevSum := argSum.getD (fnIdx, argIdx) {}
        let newSum : ArgDerefSummary ←
          if pf.specialOp?.isSome then
            pure { d1 := true, dDeep := true, retDir := true, retLoad := true }
          else do
            let mut t0 : Std.HashMap Nat CyclicTaintTree := ({} : Std.HashMap Nat CyclicTaintTree).insert argLoc .leaf
            let mut t1 : Std.HashSet Nat := {}
            let mut tInd : Std.HashSet Nat := {}
            let mut pOut0 : Std.HashSet Nat := {}
            let mut pOut1 : Std.HashSet Nat := {}
            for op in prevSum.outDir do pOut0 := pOut0.insert op
            for op in prevSum.outLoad do pOut1 := pOut1.insert op
            let mut d1 := prevSum.d1
            let mut dDeep := prevSum.dDeep
            let maxLocalIter := 6 * (pf.locals.length + pf.args.length) + 16
            let mut innerConv := false
            for _ in [0:maxLocalIter] do
              let prevT0 := t0
              let prevKey := (t1.size, tInd.size, pOut0.size, pOut1.size, d1, dDeep)
              for (_, blk) in pf.blocks do
                for st in blk.statements do
                  match st with
                  | .Assign dest src =>
                    let sr := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 src
                    let dr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 dest
                    if sr.d1 || dr.d1 then d1 := true
                    if sr.dDeep || dr.dDeep then dDeep := true
                    if sr.has0 || sr.has1 || sr.hasInd then
                      match monoPlaceLocalProjPath? T bundle env localTys dest with
                      | some (dloc, path) =>
                        if sr.has0 then t0 := joinTaintTreeMap t0 dloc (liftCyclicProjPath path sr.tree0)
                        if sr.has1 then t1 := t1.insert dloc
                        if sr.hasInd then tInd := tInd.insert dloc
                      | none =>
                        match monoPlaceDerefRootLocal? dest with
                        | some ptrLoc =>
                          let ps := pts.getD ptrLoc { unknown := true }
                          if (!ps.locs.isEmpty || !ps.params.isEmpty) && !sr.hasInd then
                            for tl in ps.locs do
                              if sr.has0 then t0 := joinTaintTreeMap t0 tl .leaf
                              if sr.has1 then t1 := t1.insert tl
                            for pi in ps.params do
                              if sr.has0 then pOut0 := pOut0.insert pi
                              if sr.has1 then pOut1 := pOut1.insert pi
                          else
                            if sr.has0 || sr.hasInd then d1 := true; dDeep := true
                            if sr.has1 then dDeep := true
                        | none =>
                          if sr.has0 || sr.hasInd then d1 := true; dDeep := true
                          if sr.has1 then dDeep := true
                  | .PlaceMention p | .SetDiscriminant p _ _ | .Deinit p | .Validate p _ =>
                    let pr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 p
                    if pr.d1 then d1 := true
                    if pr.dDeep then dDeep := true
                  | .StorageLive _ | .StorageDead _ => pure ()
                match blk.terminator with
                | .Switch v _ _ | .StartUnwind v _ =>
                  let vr := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 v
                  if vr.d1 then d1 := true
                  if vr.dDeep then dDeep := true
                | .Intrinsic _ args ret _ =>
                  let rr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 ret
                  if rr.d1 then d1 := true
                  if rr.dDeep then dDeep := true
                  for a in args do
                    let ar := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 a
                    if ar.d1 || ar.has0 || ar.hasInd then d1 := true
                    if ar.dDeep || ar.has0 || ar.has1 || ar.hasInd then dDeep := true
                | .Call callee _ args ret _ _ =>
                  let rr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 ret
                  if rr.d1 then d1 := true
                  if rr.dDeep then dDeep := true
                  let mut ret0 := false
                  let mut ret1 := false
                  let mut retInd := false
                  let mut pendingOut0 : List Nat := []
                  let mut pendingOut1 : List Nat := []
                  for (a, ci) in args.zipIdx do
                    let ar := evalArgTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 a
                    if ar.d1 then d1 := true
                    if ar.dDeep then dDeep := true
                    if ar.has0 || ar.has1 || ar.hasInd then
                      match resolveCalleeFull? T bundle env callee with
                      | .ok (.mono ck) =>
                        match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
                        | some cIdx =>
                          let cs := argSum.getD (cIdx, ci) {}
                          if ar.has0 then
                            if cs.d1 then d1 := true
                            if cs.dDeep then dDeep := true
                            if cs.retDir then ret0 := true
                            if cs.retLoad then ret1 := true
                            pendingOut0 := listUnionNat pendingOut0 cs.outDir
                            pendingOut1 := listUnionNat pendingOut1 cs.outLoad
                          if ar.has1 then
                            if cs.d1 || cs.dDeep then dDeep := true
                            if cs.retDir || cs.retLoad then ret1 := true
                            pendingOut1 := listUnionNat pendingOut1 (listUnionNat cs.outDir cs.outLoad)
                          if ar.hasInd then
                            if cs.dDeep then d1 := true; dDeep := true
                            if cs.retDir then retInd := true
                            if cs.retLoad then ret0 := true
                            if !cs.outDir.isEmpty then d1 := true; dDeep := true
                            pendingOut0 := listUnionNat pendingOut0 cs.outLoad
                        | none =>
                          if ar.has0 || ar.hasInd then d1 := true
                          dDeep := true; ret1 := true
                      | .ok .noopDestruct => pure ()
                      | _ =>
                        if ar.has0 || ar.hasInd then d1 := true
                        dDeep := true; ret1 := true
                  for outIdx in pendingOut0 do
                    match args[outIdx]? with
                    | some outArg =>
                      let outPts := evalArgPts pts outArg
                      let outT := evalArgTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 outArg
                      if !outPts.unknown && (!outPts.locs.isEmpty || !outPts.params.isEmpty) &&
                          !outT.has0 && !outT.has1 then
                        for tl in outPts.locs do t0 := joinTaintTreeMap t0 tl .leaf
                        for pi in outPts.params do pOut0 := pOut0.insert pi
                      else
                        d1 := true; dDeep := true
                    | none =>
                      d1 := true; dDeep := true
                  for outIdx in pendingOut1 do
                    match args[outIdx]? with
                    | some outArg =>
                      let outPts := evalArgPts pts outArg
                      let outT := evalArgTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 outArg
                      if !outPts.unknown && (!outPts.locs.isEmpty || !outPts.params.isEmpty) &&
                          !outT.has0 && !outT.has1 then
                        for tl in outPts.locs do t1 := t1.insert tl
                        for pi in outPts.params do pOut1 := pOut1.insert pi
                      else
                        dDeep := true
                    | none =>
                      dDeep := true
                  if ret0 || ret1 || retInd then
                    match monoPlaceLocalProjPath? T bundle env localTys ret with
                    | some (rloc, rpath) =>
                      if ret0 then t0 := joinTaintTreeMap t0 rloc (liftCyclicProjPath rpath .leaf)
                      if ret1 then t1 := t1.insert rloc
                      if retInd then tInd := tInd.insert rloc
                    | none =>
                      match monoPlaceDerefRootLocal? ret with
                      | some ptrLoc =>
                        let ps := pts.getD ptrLoc { unknown := true }
                        if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) && !retInd then
                          for tl in ps.locs do
                            if ret0 then t0 := joinTaintTreeMap t0 tl .leaf
                            if ret1 then t1 := t1.insert tl
                          for pi in ps.params do
                            if ret0 then pOut0 := pOut0.insert pi
                            if ret1 then pOut1 := pOut1.insert pi
                        else
                          if ret0 || retInd then d1 := true
                          dDeep := true
                      | none =>
                        if ret0 || retInd then d1 := true
                        dDeep := true
                | .CallIndirect fnVal _ args ret _ _ =>
                  let fr := evalValueTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 fnVal
                  let rr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 ret
                  if fr.d1 || rr.d1 || fr.has0 || fr.hasInd then d1 := true
                  if fr.dDeep || rr.dDeep || fr.has0 || fr.has1 || fr.hasInd then dDeep := true
                  for a in args do
                    let ar := evalArgTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 a
                    if ar.d1 || ar.has0 || ar.hasInd then d1 := true
                    if ar.dDeep || ar.has0 || ar.has1 || ar.hasInd then dDeep := true
                | .Drop place _ callee _ _ _ packedSub? _ =>
                  let pr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 place
                  if pr.d1 then d1 := true
                  if pr.dDeep then dDeep := true
                  if let some (subBase, _, _) := packedSub? then
                    let sr := evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 subBase
                    if sr.d1 then d1 := true
                    if sr.dDeep then dDeep := true
                  match resolveCalleeFull? T bundle env callee with
                  | .ok .noopDestruct => pure ()
                  | .ok rc =>
                    if (dropCalleeNeedsDrop? T bundle env callee rc).toOption.getD true then
                      let ar := match packedSub? with
                        | some (subBase, _, _) =>
                          (evalAddrTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 place).or
                            (evalPlaceTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 subBase)
                        | none => evalAddrTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 place
                      if ar.d1 then d1 := true
                      if ar.dDeep then dDeep := true
                      if ar.has0 || ar.has1 || ar.hasInd then
                        match rc with
                        | .mono ck =>
                          match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
                          | some cIdx =>
                            let cs := argSum.getD (cIdx, 0) {}
                            if ar.has0 then
                              if cs.d1 then d1 := true
                              if cs.dDeep then dDeep := true
                            if ar.has1 then
                              if cs.d1 || cs.dDeep then dDeep := true
                            if ar.hasInd then
                              if cs.dDeep then d1 := true; dDeep := true
                          | none =>
                            if ar.has0 || ar.hasInd then d1 := true
                            dDeep := true
                        | _ =>
                          if ar.has0 || ar.hasInd then d1 := true
                          dDeep := true
                  | .error _ =>
                    let ar := evalAddrTargetTaint2 T bundle env localTys pts t0 t1 tInd pOut0 pOut1 place
                    if ar.d1 then d1 := true
                    if ar.dDeep then dDeep := true
                    if ar.has0 || ar.has1 || ar.hasInd then
                      if ar.has0 || ar.hasInd then d1 := true
                      dDeep := true
                | _ => pure ()
              if taintTreeMapEq t0 prevT0 && (t1.size, tInd.size, pOut0.size, pOut1.size, d1, dDeep) == prevKey then
                innerConv := true
                break
            if !innerConv then
              throw s!"static initializer mayDeref inner analysis failed to converge in `{pf.name}`"
            let outDir := sortNatsAsc (pOut0.fold (fun acc k => k :: acc) [])
            let outLoad := sortNatsAsc (pOut1.fold (fun acc k => k :: acc) [])
            pure { d1, dDeep, retDir := (t0.getD pf.ret .clean) != .clean, retLoad := t1.contains pf.ret || tInd.contains pf.ret, outDir, outLoad }
        if newSum != prevSum then
          argSum := argSum.insert (fnIdx, argIdx) newSum
          changed := true
    if !changed then
      pass1Conv := true
      break
  if !pass1Conv then
    throw "static initializer mayDeref analysis failed to converge"

  -- Pass 2: Interprocedural fixed point for `(addrStatics, readStatics, retStatics)` with
  -- indirect-deref propagation through pointers stored in other statics (`R8-H2`) and
  -- precise 2-level local `&r` / out-pointer `*out = ...` tracking (`C3-M1`).
  let nStatics := max 1 staticInitFn.length
  let maxOuter2 := min 20000 ((5 * nFns + totalArgs) * nStatics + 8)
  let mut fnAddrStatics : Array (List Nat) := Array.replicate nFns []
  let mut fnReadStatics : Array (List Nat) := Array.replicate nFns []
  let mut fnRetStatics : Array (List Nat) := Array.replicate nFns []
  let mut fnRetD1 : Array (List Nat) := Array.replicate nFns []
  let mut fnRetD2 : Array (List Nat) := Array.replicate nFns []
  let mut fnStoredD1 : Array (List Nat) := Array.replicate nFns []
  let mut fnStoredD2 : Array (List Nat) := Array.replicate nFns []
  let mut fnOutStatics : Array (List (Nat × List Nat)) := Array.replicate nFns []
  let mut pass2Conv := false
  for _ in [0:maxOuter2] do
    let mut changed := false
    let storedOf (gid : Nat) : List Nat × List Nat :=
      match staticInitFn.find? (·.1 == gid) with
      | some (_, idx) => (fnStoredD1[idx]!, fnStoredD2[idx]!)
      | none => ([], [])
    let storedClosureOf (seeds : List Nat) : List Nat := Id.run do
      let mut closure : List Nat := []
      let mut frontier : List Nat := seeds
      for _ in [0:nStatics + 1] do
        let mut next : List Nat := []
        for g in frontier do
          let (sd1, sd2) := storedOf g
          for h in listUnionNat sd1 sd2 do
            if !closure.contains h then
              closure := h :: closure
              next := h :: next
        if next.isEmpty then break
        frontier := next
      return closure
    for fnIdx in [0:nFns] do
      let some (_, env, pf) := fns[fnIdx]? | continue
      let pts := fnPts[fnIdx]!
      let constGids := constRelocLazyStatics T bundle env
      let globalPlaceGids (gid : Nat) : Bool × List Nat :=
        (isLazyStatic bundle gid, relocLazyStaticsOf bundle gid)
      let mut addrS := fnAddrStatics[fnIdx]!
      let mut readS := fnReadStatics[fnIdx]!
      let mut escS := fnStoredD1[fnIdx]!
      let mut locTaint : Std.HashMap Nat (List Nat) := {}
      let mut locIndirectTaint : Std.HashMap Nat (List Nat) := {}
      let mut paramOutTaint : Std.HashMap Nat (List Nat) := {}
      let addLocTaint (m : Std.HashMap Nat (List Nat)) (loc : Nat) (gs : List Nat) :
          Std.HashMap Nat (List Nat) :=
        if gs.isEmpty then m else m.insert loc (listUnionNat (m.getD loc []) gs)
      for (pi, gs) in fnOutStatics[fnIdx]! do
        paramOutTaint := addLocTaint paramOutTaint pi gs

      let maxIter := 2 * (pf.locals.length + pf.args.length + 2) * nStatics + 6
      let mut innerConv := false
      for _ in [0:maxIter] do
        let prevAddrLen := addrS.length
        let prevReadLen := readS.length
        let prevEscLen := escS.length
        let prevTaintSum :=
          locTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          locIndirectTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          paramOutTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0
        for (_, blk) in pf.blocks do
          for st in blk.statements do
            match st with
            | .Assign dest src =>
              let sr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids src
              let dr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids dest
              let sAll := listUnionNat sr.d1 sr.d2
              readS := listUnionNat readS (listUnionNat sr.read dr.read)
              addrS := listUnionNat addrS sAll
              match monoPlaceRootLocal? dest with
              | some dloc =>
                locTaint := addLocTaint locTaint dloc sr.d1
                locIndirectTaint := addLocTaint locIndirectTaint dloc sr.d2
              | none =>
                match monoPlaceDerefRootLocal? dest with
                | some ptrLoc =>
                  let ps := pts.getD ptrLoc { unknown := true }
                  if !ps.unknown && !ps.locs.isEmpty && ps.params.isEmpty then
                    for tl in ps.locs do
                      locTaint := addLocTaint locTaint tl sr.d1
                      locIndirectTaint := addLocTaint locIndirectTaint tl sr.d2
                  else if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) && sr.d2.isEmpty then
                    for tl in ps.locs do
                      locTaint := addLocTaint locTaint tl sr.d1
                    for pi in ps.params do
                      paramOutTaint := addLocTaint paramOutTaint pi sr.d1
                  else
                    for tl in ps.locs do
                      locTaint := addLocTaint locTaint tl sr.d1
                      locIndirectTaint := addLocTaint locIndirectTaint tl sr.d2
                    for pi in ps.params do
                      paramOutTaint := addLocTaint paramOutTaint pi sr.d1
                    if (ps.locs.isEmpty && ps.params.isEmpty) || (!sr.d2.isEmpty && !ps.params.isEmpty) then
                      let esc := listUnionNat sAll (storedClosureOf sAll)
                      readS := listUnionNat readS esc
                      addrS := listUnionNat addrS esc
                      escS := listUnionNat escS esc
                    else
                      addrS := listUnionNat addrS sAll
                      escS := listUnionNat escS sAll
                | none =>
                  let esc := listUnionNat sAll (storedClosureOf sAll)
                  readS := listUnionNat readS esc
                  addrS := listUnionNat addrS esc
                  escS := listUnionNat escS esc
            | .PlaceMention p | .SetDiscriminant p _ _ | .Deinit p | .Validate p _ =>
              let pr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids p
              readS := listUnionNat readS pr.read
            | .StorageLive _ | .StorageDead _ => pure ()
          match blk.terminator with
          | .Switch v _ _ | .StartUnwind v _ =>
            let vr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids v
            readS := listUnionNat readS vr.read
          | .Intrinsic _ args ret _ =>
            let rr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids ret
            readS := listUnionNat readS rr.read
            for a in args do
              let ar := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids a
              let aAll := listUnionNat ar.d1 ar.d2
              let deep := listUnionNat aAll (storedClosureOf aAll)
              readS := listUnionNat readS (listUnionNat ar.read deep)
              addrS := listUnionNat addrS deep
              escS := listUnionNat escS deep
          | .Call callee _ args ret _ _ =>
            let rr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids ret
            readS := listUnionNat readS rr.read
            match resolveCalleeFull? T bundle env callee with
            | .ok (.staticInitAddr gid) =>
              addrS := listUnionNat addrS [gid]
              match monoPlaceRootLocal? ret with
              | some rloc => locTaint := addLocTaint locTaint rloc [gid]
              | none =>
                match monoPlaceDerefRootLocal? ret with
                | some ptrLoc =>
                  let ps := pts.getD ptrLoc { unknown := true }
                  if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) then
                    for tl in ps.locs do locTaint := addLocTaint locTaint tl [gid]
                    for pi in ps.params do paramOutTaint := addLocTaint paramOutTaint pi [gid]
                  else
                    readS := listUnionNat readS [gid]
                    escS := listUnionNat escS [gid]
                | none =>
                  readS := listUnionNat readS [gid]
                  escS := listUnionNat escS [gid]
            | .ok (.mono ck) =>
              match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
              | some cIdx =>
                addrS := listUnionNat addrS fnAddrStatics[cIdx]!
                readS := listUnionNat readS fnReadStatics[cIdx]!
                let mut retAddD1 := fnRetD1[cIdx]!
                let mut retAddD2 := fnRetD2[cIdx]!
                let mut outWrites : List (Nat × List Nat) := fnOutStatics[cIdx]!
                let mut outWritesD2 : List (Nat × List Nat) := []
                let recordOutWrite (ows : List (Nat × List Nat)) (idx : Nat) (gs : List Nat) :
                    List (Nat × List Nat) :=
                  if gs.isEmpty then ows else (idx, gs) :: ows
                for (a, ci) in args.zipIdx do
                  let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids a
                  readS := listUnionNat readS ar.read
                  let cs := argSum.getD (cIdx, ci) {}
                  if !ar.d1.isEmpty then
                    if cs.d1 then
                      readS := listUnionNat readS ar.d1
                    if cs.dDeep then
                      let deep := storedClosureOf ar.d1
                      readS := listUnionNat readS deep
                      addrS := listUnionNat addrS deep
                    if cs.retDir then
                      retAddD1 := listUnionNat retAddD1 ar.d1
                    if cs.retLoad then
                      retAddD1 := listUnionNat retAddD1 (storedClosureOf ar.d1)
                    for outIdx in cs.outDir do
                      outWrites := recordOutWrite outWrites outIdx ar.d1
                    if !cs.outLoad.isEmpty then
                      let loaded := storedClosureOf ar.d1
                      for outIdx in cs.outLoad do
                        outWrites := recordOutWrite outWrites outIdx loaded
                  if !ar.d2.isEmpty then
                    let loadedD2 := if cs.dDeep then listUnionNat ar.d2 (storedClosureOf ar.d2) else ar.d2
                    if cs.dDeep then
                      readS := listUnionNat readS loadedD2
                      addrS := listUnionNat addrS loadedD2
                    if cs.retDir then
                      retAddD2 := listUnionNat retAddD2 ar.d2
                    if cs.retLoad then
                      retAddD1 := listUnionNat retAddD1 loadedD2
                    for outIdx in cs.outLoad do
                      outWrites := recordOutWrite outWrites outIdx loadedD2
                    for outIdx in cs.outDir do
                      outWritesD2 := recordOutWrite outWritesD2 outIdx ar.d2
                for (outIdx, ogs) in outWrites do
                  addrS := listUnionNat addrS ogs
                  match args[outIdx]? with
                  | some outArg =>
                    let outPts := evalArgPts pts outArg
                    let outEval := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids outArg
                    if (!outPts.locs.isEmpty || !outPts.params.isEmpty) && outEval.d1.isEmpty then
                      for tl in outPts.locs do
                        locTaint := addLocTaint locTaint tl ogs
                      for pi in outPts.params do
                        paramOutTaint := addLocTaint paramOutTaint pi ogs
                    else
                      let esc := listUnionNat ogs (storedClosureOf ogs)
                      readS := listUnionNat readS esc
                      addrS := listUnionNat addrS esc
                      escS := listUnionNat escS esc
                  | none =>
                    let esc := listUnionNat ogs (storedClosureOf ogs)
                    readS := listUnionNat readS esc
                    addrS := listUnionNat addrS esc
                    escS := listUnionNat escS esc
                for (outIdx, ogs2) in outWritesD2 do
                  addrS := listUnionNat addrS ogs2
                  match args[outIdx]? with
                  | some outArg =>
                    let outPts := evalArgPts pts outArg
                    let outEval := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids outArg
                    if !outPts.locs.isEmpty && outPts.params.isEmpty && outEval.d1.isEmpty then
                      for tl in outPts.locs do
                        locIndirectTaint := addLocTaint locIndirectTaint tl ogs2
                    else
                      let esc := listUnionNat ogs2 (storedClosureOf ogs2)
                      readS := listUnionNat readS esc
                      addrS := listUnionNat addrS esc
                      escS := listUnionNat escS esc
                  | none =>
                    let esc := listUnionNat ogs2 (storedClosureOf ogs2)
                    readS := listUnionNat readS esc
                    addrS := listUnionNat addrS esc
                    escS := listUnionNat escS esc
                match monoPlaceRootLocal? ret with
                | some rloc =>
                  locTaint := addLocTaint locTaint rloc retAddD1
                  locIndirectTaint := addLocTaint locIndirectTaint rloc retAddD2
                | none =>
                  match monoPlaceDerefRootLocal? ret with
                  | some ptrLoc =>
                    let ps := pts.getD ptrLoc { unknown := true }
                    if !ps.unknown && !ps.locs.isEmpty && ps.params.isEmpty then
                      for tl in ps.locs do
                        locTaint := addLocTaint locTaint tl retAddD1
                        locIndirectTaint := addLocTaint locIndirectTaint tl retAddD2
                    else if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) && retAddD2.isEmpty then
                      for tl in ps.locs do locTaint := addLocTaint locTaint tl retAddD1
                      for pi in ps.params do paramOutTaint := addLocTaint paramOutTaint pi retAddD1
                    else
                      let rAll := listUnionNat retAddD1 retAddD2
                      let esc := listUnionNat rAll (storedClosureOf rAll)
                      readS := listUnionNat readS esc
                      addrS := listUnionNat addrS esc
                      escS := listUnionNat escS esc
                  | none =>
                    let rAll := listUnionNat retAddD1 retAddD2
                    let esc := listUnionNat rAll (storedClosureOf rAll)
                    readS := listUnionNat readS esc
                    addrS := listUnionNat addrS esc
                    escS := listUnionNat escS esc
              | none =>
                for a in args do
                  let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids a
                  let aAll := listUnionNat ar.d1 ar.d2
                  let deep := listUnionNat aAll (storedClosureOf aAll)
                  readS := listUnionNat readS (listUnionNat ar.read deep)
                  addrS := listUnionNat addrS deep
                  escS := listUnionNat escS deep
            | .ok .noopDestruct => pure ()
            | _ =>
              for a in args do
                let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids a
                let aAll := listUnionNat ar.d1 ar.d2
                let deep := listUnionNat aAll (storedClosureOf aAll)
                readS := listUnionNat readS (listUnionNat ar.read deep)
                addrS := listUnionNat addrS deep
                escS := listUnionNat escS deep
          | .CallIndirect fnVal _ args ret _ _ =>
            let fr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids fnVal
            let rr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids ret
            let fAll := listUnionNat fr.d1 fr.d2
            let fDeep := listUnionNat fAll (storedClosureOf fAll)
            readS := listUnionNat readS (listUnionNat fr.read (listUnionNat rr.read fDeep))
            escS := listUnionNat escS fDeep
            for a in args do
              let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids a
              let aAll := listUnionNat ar.d1 ar.d2
              let deep := listUnionNat aAll (storedClosureOf aAll)
              readS := listUnionNat readS (listUnionNat ar.read deep)
              addrS := listUnionNat addrS deep
              escS := listUnionNat escS deep
          | .Drop place _ callee _ _ _ packedSub? _ =>
            let pr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids place
            readS := listUnionNat readS pr.read
            if let some (subBase, _, _) := packedSub? then
              let sr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids subBase
              readS := listUnionNat readS sr.read
            match resolveCalleeFull? T bundle env callee with
            | .ok .noopDestruct => pure ()
            | .ok rc =>
              if (dropCalleeNeedsDrop? T bundle env callee rc).toOption.getD true then
                let ar0 := evalAddrTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids place
                let ar := match packedSub? with
                  | some (subBase, _, _) =>
                    ar0.union (evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids subBase)
                  | none => ar0
                readS := listUnionNat readS ar.read
                match rc with
                | .staticInitAddr gid =>
                  addrS := listUnionNat addrS [gid]
                | .mono ck =>
                  match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
                  | some cIdx =>
                    addrS := listUnionNat addrS fnAddrStatics[cIdx]!
                    readS := listUnionNat readS fnReadStatics[cIdx]!
                    let cs := argSum.getD (cIdx, 0) {}
                    if cs.d1 then
                      readS := listUnionNat readS ar.d1
                    if cs.dDeep then
                      let deep1 := storedClosureOf ar.d1
                      let deep2 := listUnionNat ar.d2 (storedClosureOf ar.d2)
                      let deep := listUnionNat deep1 deep2
                      readS := listUnionNat readS deep
                      addrS := listUnionNat addrS deep
                  | none =>
                    let aAll := listUnionNat ar.d1 ar.d2
                    let deep := listUnionNat aAll (storedClosureOf aAll)
                    readS := listUnionNat readS deep
                    addrS := listUnionNat addrS deep
                    escS := listUnionNat escS deep
                | _ =>
                  let aAll := listUnionNat ar.d1 ar.d2
                  let deep := listUnionNat aAll (storedClosureOf aAll)
                  readS := listUnionNat readS deep
                  addrS := listUnionNat addrS deep
                  escS := listUnionNat escS deep
            | .error _ =>
              let ar := evalAddrTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf constGids globalPlaceGids place
              let aAll := listUnionNat ar.d1 ar.d2
              let deep := listUnionNat aAll (storedClosureOf aAll)
              readS := listUnionNat readS (listUnionNat ar.read deep)
              addrS := listUnionNat addrS deep
              escS := listUnionNat escS deep
          | _ => pure ()
        let curTaintSum :=
          locTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          locIndirectTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          paramOutTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0
        if addrS.length == prevAddrLen && readS.length == prevReadLen &&
            escS.length == prevEscLen && curTaintSum == prevTaintSum then
          innerConv := true
          break
      if !innerConv then
        throw s!"static initializer dependency inner analysis failed to converge in `{pf.name}`"
      let retD1 := listUnionNat fnRetD1[fnIdx]! (locTaint.getD pf.ret [])
      let retD2 := listUnionNat fnRetD2[fnIdx]! (locIndirectTaint.getD pf.ret [])
      let stD1 := listUnionNat fnStoredD1[fnIdx]! (listUnionNat retD1 escS)
      let stD2 := listUnionNat fnStoredD2[fnIdx]! retD2
      let retS := listUnionNat retD1 retD2
      let outS : List (Nat × List Nat) :=
        (List.range pf.args.length).filterMap fun pi =>
          let gs := paramOutTaint.getD pi []
          if gs.isEmpty then none else some (pi, gs)
      let prevOutSum := fnOutStatics[fnIdx]!.foldl (fun acc (_, gs) => acc + gs.length) 0
      let curOutSum := outS.foldl (fun acc (_, gs) => acc + gs.length) 0
      if addrS.length != fnAddrStatics[fnIdx]!.length ||
          readS.length != fnReadStatics[fnIdx]!.length ||
          retS.length != fnRetStatics[fnIdx]!.length ||
          retD1.length != fnRetD1[fnIdx]!.length ||
          retD2.length != fnRetD2[fnIdx]!.length ||
          stD1.length != fnStoredD1[fnIdx]!.length ||
          stD2.length != fnStoredD2[fnIdx]!.length ||
          curOutSum != prevOutSum then
        fnAddrStatics := fnAddrStatics.set! fnIdx addrS
        fnReadStatics := fnReadStatics.set! fnIdx readS
        fnRetStatics := fnRetStatics.set! fnIdx retS
        fnRetD1 := fnRetD1.set! fnIdx retD1
        fnRetD2 := fnRetD2.set! fnIdx retD2
        fnStoredD1 := fnStoredD1.set! fnIdx stD1
        fnStoredD2 := fnStoredD2.set! fnIdx stD2
        fnOutStatics := fnOutStatics.set! fnIdx outS
        changed := true
    if !changed then
      pass2Conv := true
      break
  if !pass2Conv then
    throw "static initializer dependency analysis failed to converge"

  return { fns, staticInitFn, fnAddrStatics, fnReadStatics, fnRetStatics, fnOutStatics, argSum }

/-- Topologically sort lazy statics `gids`:
    - Hard constraint: if static `v` reads static `u`, then `u` MUST precede `v` (cycles fail closed).
    - Soft tie-breaker (`R8-H4`): among statics whose read deps are satisfied, prefer those whose
      address deps (`&u`) are already placed, so all acyclic static reference chains (`A -> &B`)
      initialize `B` before `A` and keep full Tree Borrows `Frozen` tags. -/
private def topoSortStatics? (graph : StaticDepGraph) (gids : List Nat) :
    Except String (List Nat) := do
  let uniq := sortNatsAsc (listUnionNat [] gids)
  let readDepsOf (gid : Nat) : List Nat :=
    match graph.staticInitFn.find? (·.1 == gid) with
    | some (_, fnIdx) => (graph.fnReadStatics[fnIdx]!).filter (uniq.contains ·)
    | none => []
  let addrDepsOf (gid : Nat) : List Nat :=
    match graph.staticInitFn.find? (·.1 == gid) with
    | some (_, fnIdx) => (graph.fnAddrStatics[fnIdx]!).filter (fun u => u != gid && uniq.contains u)
    | none => []
  for v in uniq do
    if (readDepsOf v).contains v then
      throw s!"cyclic lazy static value-read dependency on global #{v}"
  let mut remaining := uniq
  let mut ordered : List Nat := []
  for _ in [0:uniq.length + 1] do
    if remaining.isEmpty then break
    let ready := remaining.filter fun v => (readDepsOf v).all (ordered.contains ·)
    if ready.isEmpty then
      throw s!"cyclic lazy static value-read dependency among globals {repr remaining}"
    let readyAddrSat := ready.filter fun v => (addrDepsOf v).all (ordered.contains ·)
    let chosen :=
      if !readyAddrSat.isEmpty then
        readyAddrSat
      else
        -- Break an `addrDeps` cycle one node at a time (fewest unplaced addrDeps, then smallest gid).
        let pendingCount (v : Nat) : Nat :=
          ((addrDepsOf v).filter fun u => !ordered.contains u).length
        match ready with
        | [] => []
        | first :: rest =>
          let best := rest.foldl (fun b x => if pendingCount x < pendingCount b then x else b) first
          [best]
    ordered := ordered ++ chosen
    remaining := remaining.filter fun v => !chosen.contains v
  if !remaining.isEmpty then
    throw s!"cyclic lazy static value-read dependency among globals {repr remaining}"
  return ordered

private def ensureStaticInitBuf? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat)
    (st : MonoState) : Except String (GlobalName × GlobalName × Nat × MonoEnv × PolyFunction × Ty × MonoState) := do
  let some g := bundle.globals.find? (·.id == gid)
    | throw s!"missing static global #{gid}"
  if !g.isStatic then
    throw s!"StaticInitAddr target `{g.name}` (#{g.id}) is not a static"
  if g.isThreadLocal then
    throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
  let mut st := st
  if g.isTypeErasedRawMem then
    checkRustcLayoutsCompat? T bundle s!"CTFE-evaluated static `{g.name}` (#{g.id})"
    st := { st with checkedRustcCompat := true }
  let some initFid := g.initFun?
    | throw s!"missing bytes for global `{g.name}` (#{g.id})"
  let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let gTy ← resolvePolyTy? T bundle emptyEnv g.ty
  let some (.Sized sz al) := gTy.layout? T
    | throw s!"static global `{g.name}` (#{g.id}) is not sized: {repr gTy}"
  let initPf ← findFun? bundle initFid
  if !initPf.args.isEmpty then
    throw s!"static `{g.name}` (#{g.id}) initializer `{initPf.name}` expects {initPf.args.length} arguments"
  let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle emptyEnv · true)
  let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle emptyEnv)
  let iTrs ← g.initTraitRefs.mapM (resolveTraitRef? T bundle emptyEnv)
  let initEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
  let initRetPoly ← match initPf.locals.find? (fun p => p.1 == initPf.ret) with
    | some (_, pty) => pure pty
    | none => throw s!"static initializer `{initPf.name}` missing return local #{initPf.ret}"
  let initRetTy ← resolvePolyTy? T bundle initEnv initRetPoly
  if initRetTy != gTy then
    throw s!"static `{g.name}` (#{g.id}) type {repr gTy} disagrees with initializer return type {repr initRetTy}"
  let (bufName, flagName, stData) ← match st.staticInitData.find? (fun p => p.1 == gid) with
    | some (_, bn, fn) => pure (bn, fn, st)
    | none => do
      let bufId := st.nextPromotedGlobalId
      let flagId := bufId + 1
      let bn : GlobalName := ⟨mkName bufId⟩
      let fn : GlobalName := ⟨mkName flagId⟩
      let bufAlign := if g.align.bytes > al.bytes then g.align else al
      if !(bufAlign.bytes ≥ 0 && Target.validSize T ⟨bufAlign.bytes.toNat⟩) then
        throw s!"lazy static `{g.name}` (#{g.id}) has alignment {bufAlign.bytes} exceeding target max size"
      let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign }
      let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
      pure (bn, fn, { st with
        nextPromotedGlobalId := flagId + 1
        staticInitData := (gid, bn, fn) :: st.staticInitData
        promotedGlobals := (bn, bufGlobal) :: (fn, flagGlobal) :: st.promotedGlobals
      })
  return (bufName, flagName, initFid, initEnv, initPf, gTy, stData)

private def ensureStaticInitEntry? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat)
    (st : MonoState) (cyclicGids : List Nat := []) : Except String (StaticInitEntry × MonoState) := do
  let (bufName, flagName, initFid, initEnv, initPf, gTy, stData) ← ensureStaticInitBuf? T bundle gid st
  let initKey : MonoKey := {
    funId := initFid, env := initEnv, inStaticInit := true,
    cyclicGids := sortNatsAsc cyclicGids, cyclicNoRetagArgs := []
  }
  let (initFnName, st1) := internInst stData initKey
  return ({ gid, bufName, flagName, initFnName, initCc := initPf.callingConvention, gTy }, st1)

@[nospecialize] def internStaticInitAddr? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat)
    (inStaticInit : Bool) (st : MonoState) : Except String (FnName × MonoState) := do
  match st.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) with
  | some (_, nm) => return (nm, st)
  | none =>
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let u8Ty : IntType := { signed := .Unsigned, size := ⟨1⟩ }
    let retLoc : LocalName := ⟨mkName 0⟩
    if inStaticInit then
      -- Inner call: caller already holds `STATIC_INIT_LOCK` and initializes reachable statics
      -- in topological read-dependency order; return `buf_gid` directly without recursing.
      let (bufName, _, _, _, _, _, st1) ← ensureStaticInitBuf? T bundle gid st
      let fnName : FnName := ⟨mkName st1.nextFnId⟩
      let bufPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) rawPtrTy
      let bb0 : BasicBlock := {
        statements := [.Assign (.Local retLoc) bufPtrExpr]
        terminator := .Return
        kind := .Regular
      }
      let fn : Function := {
        locals := (SpecMap.empty.insert retLoc rawPtrTy).2
        args := []
        ret := retLoc
        calling_convention := .Rust
        blocks := (SpecMap.empty.insert ⟨mkName 0⟩ bb0).2
        start := ⟨mkName 0⟩
        implicit_writes := true
      }
      return (fnName, { st1 with
        nextFnId := st1.nextFnId + 1
        staticInitAddrs := ((gid, true), fnName) :: st1.staticInitAddrs
        functions := (st1.functions.insert fnName fn).2
      })
    else
      -- Outer runtime call: lock-free fast path on `done == 2`; slow path acquires
      -- `STATIC_INIT_LOCK`, initializes all reachable lazy statics in topological value-read
      -- order (failing closed on cyclic read deps), publishes `done = 2` on all of them, and
      -- releases `STATIC_INIT_LOCK`.
      let graph ← analyzeStaticDepGraph? T bundle [] [gid]
      let allReachGids := graph.staticInitFn.map Prod.fst
      let orderedGids ← topoSortStatics? graph allReachGids
      let (lockName, stLock) := ensureStaticInitLock st
      let mut curSt := stLock
      let mut entries : List StaticInitEntry := []
      let mut chainSpec : List (Nat × List Nat) := []
      for (sgid, idx) in orderedGids.zipIdx do
        let sAddr := match graph.staticInitFn.find? (·.1 == sgid) with
          | some (_, fnIdx) => graph.fnAddrStatics[fnIdx]!
          | none => []
        let sAddrTrans := expandTransitiveAddrGids graph sAddr
        let unwrittenGids := sortNatsAsc ((orderedGids.drop idx).filter (sAddrTrans.contains ·))
        let (e, curSt') ← ensureStaticInitEntry? T bundle sgid curSt unwrittenGids
        entries := entries ++ [e]
        chainSpec := chainSpec ++ [(sgid, unwrittenGids)]
        curSt := curSt'
      let some targetEntry := entries.find? (·.gid == gid)
        | throw s!"internal error: target static #{gid} missing from topological order"
      let fnName : FnName := ⟨mkName curSt.nextFnId⟩
      let stReserved : MonoState := {
        curSt with
          nextFnId := curSt.nextFnId + 1
          staticInitAddrs := ((gid, false), fnName) :: curSt.staticInitAddrs
          staticInitChains := (gid, chainSpec) :: curSt.staticInitChains
      }
      let flagTmpLoc : LocalName := ⟨mkName 1⟩
      let unitTmpLoc : LocalName := ⟨mkName 2⟩
      let localsMap : SpecMap LocalName Ty :=
        (((SpecMap.empty.insert retLoc rawPtrTy).2.insert flagTmpLoc (.Int u8Ty)).2.insert unitTmpLoc unitTy).2
      let bufPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := targetEntry.bufName, offset := Size.ZERO }) rawPtrTy
      let flagPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := targetEntry.flagName, offset := Size.ZERO }) rawPtrTy
      let lockPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
      let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8Ty)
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
          terminator := .Switch (.Load (.Local flagTmpLoc))
            ((SpecMap.empty.insert 2 fastRetBb).2) ⟨mkName 2⟩
          kind := .Regular
        }),
        (⟨mkName 2⟩, {
          statements := []
          terminator := .Intrinsic .AtomicCompareExchange [lockPtrExpr, constU8 0, constU8 1]
            (.Local flagTmpLoc) (some ⟨mkName 3⟩)
          kind := .Regular
        }),
        (⟨mkName 3⟩, {
          statements := []
          terminator := .Switch (.Load (.Local flagTmpLoc))
            ((SpecMap.empty.insert 0 initStartBb).2) ⟨mkName 2⟩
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
      let blocksMap := (headerBlks ++ initBlks ++ pubBlks).foldl
        (fun acc (k, v) => (acc.insert k v).2) SpecMap.empty
      let fn : Function := {
        locals := localsMap
        args := []
        ret := retLoc
        calling_convention := .Rust
        blocks := blocksMap
        start := ⟨mkName 0⟩
        implicit_writes := true
      }
      return (fnName, { stReserved with functions := (stReserved.functions.insert fnName fn).2 })

def resolveCallee? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (st : MonoState) : Except String (FnName × MonoState) := do
  match ← resolveCalleeFull? T bundle env callee with
  | .mono key => return internInst st key
  | .dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey? =>
    let (fnName, byValRawRecvTy?, st') ←
      internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey? st
    if byValRawRecvTy?.isSome then
      throw "cannot form function pointer to unsized by-value Self dyn method"
    return (fnName, st')
  | .builtinCopyClone isCloneFrom rSelf => return internBuiltinCopyClone? isCloneFrom rSelf st
  | .staticGlobalGetter gid gTy => return internStaticGlobalGetter? gid gTy st
  | .staticInitAddr gid => internStaticInitAddr? T bundle gid false st
  | .noopDestruct => throw "cannot form function pointer to NoopDestruct callee"

def internSuperVTableGetter? (superVtName : VTableName) (superTraitId : Nat)
    (st : MonoState) : FnName × MonoState :=
  let cacheKey := (superVtName, superTraitId)
  match st.superGetters.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => (nm, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let retTy : Ty := .Ptr (.VTablePtr ⟨mkName superTraitId⟩)
    let loc0 : LocalName := ⟨mkName 0⟩
    let bb0 : BbName := ⟨mkName 0⟩
    let b0 : BasicBlock := {
      statements := [.Assign (.Local loc0) (.Constant (.VTablePointer superVtName) retTy)]
      terminator := .Return
      kind := .Regular
    }
    let fn : Function := {
      locals := (SpecMap.empty.insert loc0 retTy).2
      args := []
      ret := loc0
      calling_convention := .Rust
      blocks := (SpecMap.empty.insert bb0 b0).2
      start := bb0
      implicit_writes := true
    }
    (fnName, { st with
      functions := (st.functions.insert fnName fn).2
      nextFnId := st.nextFnId + 1
      superGetters := (cacheKey, fnName) :: st.superGetters
    })

def internDropShimForDestruct? (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (destructRef : ResolvedTraitRef) (st : MonoState) :
    Except String (FnName × MonoState) := do
  let cacheKey := (traitId, rSelf.ty, destructRef)
  match st.dropShimsFull.find? (fun p => p.1.1 == traitId && p.1.2.1 == rSelf.ty && p.1.2.2.beqExact destructRef) with
  | some (_, nm) => return (nm, st)
  | none =>
    -- Use raw pointers (`*mut dyn Trait` / `*mut Self`) matching Rust's `drop_in_place(*mut T)`
    -- so we do not introduce spurious `&mut` Tree Borrows retags or protectors on drop.
    let dynRawPtrTy : Ty := .Ptr (.Raw (.VTablePointer ⟨mkName traitId⟩))
    let loc0 : LocalName := ⟨mkName 0⟩
    let loc1 : LocalName := ⟨mkName 1⟩
    let bb0 : BbName := ⟨mkName 0⟩
    let mkFn (lmap : SpecMap LocalName Ty) (blks : SpecMap BbName BasicBlock) : Function := {
      locals := lmap
      args := [loc1]
      ret := loc0
      calling_convention := .Rust
      blocks := blks
      start := bb0
      implicit_writes := true
    }
    match destructRef with
    | .NoopDestruct =>
      let fnName : FnName := ⟨mkName st.nextFnId⟩
      let lmap := ((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2
      let b0 : BasicBlock := {
        statements := [.Validate (.Local loc1) true, .Assign (.Local loc0) (.Tuple [] unitTy)]
        terminator := .Return
        kind := .Regular
      }
      let fn := mkFn lmap (SpecMap.empty.insert bb0 b0).2
      return (fnName, { st with
        functions := (st.functions.insert fnName fn).2
        nextFnId := st.nextFnId + 1
        dropShimsFull := (cacheKey, fnName) :: st.dropShimsFull
      })
    | .Impl destructImplId dTys dConsts dTrs =>
      let destructImpl ← findTraitImpl? bundle destructImplId
      let some (_, methodFun) := destructImpl.methods.find? (fun p => p.1 == 0)
        | throw s!"Destruct TraitImpl `{destructImpl.name}` (#{destructImplId}) missing drop_glue method 0"
      let dEnv : MonoEnv := { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }
      let fTys ← methodFun.typeArgs.mapM (resolvePoly? T bundle dEnv · true)
      let fConsts ← methodFun.constArgs.mapM (resolveConstInt? T bundle dEnv)
      let fTrs ← methodFun.traitRefs.mapM (resolveTraitRef? T bundle dEnv)
      let (dropGlueFn, curSt) := internInst st {
        funId := methodFun.funId
        env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs }
      }
      let fnName : FnName := ⟨mkName curSt.nextFnId⟩
      let selfRawPtrTy : Ty := .Ptr (.Raw .None)
      let loc2 : LocalName := ⟨mkName 2⟩
      let bb1 : BbName := ⟨mkName 1⟩
      let lmap := (((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2.insert loc2 selfRawPtrTy).2
      let b0 : BasicBlock := {
        statements := [
          .Validate (.Local loc1) true,
          .StorageLive loc2,
          .Assign (.Local loc2) (.UnOp .GetThinPointer (.Load (.Local loc1)))
        ]
        terminator := .Call (.Constant (.FnPointer dropGlueFn) (.Ptr .FnPtr)) .Rust
          [.ByValue (.Load (.Local loc2))] (.Local loc0) (some bb1) none
        kind := .Regular
      }
      let b1 : BasicBlock := {
        statements := [.StorageDead loc2]
        terminator := .Return
        kind := .Regular
      }
      let blks := ((SpecMap.empty.insert bb0 b0).2.insert bb1 b1).2
      let fn := mkFn lmap blks
      return (fnName, { curSt with
        functions := (curSt.functions.insert fnName fn).2
        nextFnId := curSt.nextFnId + 1
        dropShimsFull := (cacheKey, fnName) :: curSt.dropShimsFull
      })
    | other =>
      throw s!"cannot synthesize drop shim for trait #{traitId} with non-concrete Destruct ref {repr other}"

def internVTableMethodShim? (T : Type) [Target T] (bundle : PolyBundle)
    (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv)
    (methodFun : PolyFunRef) (st : MonoState) : Except String (FnName × MonoState) := do
  let some (some msig) := td.methodSigs[methodId]?
    | throw s!"synthesized vtable shim for `{td.name}` (#{td.id}) missing signature for method {methodId}"
  let .mono concreteKey ← resolveCalleeFull? T bundle vtEnv (.Fun methodFun)
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-mono callee"
  let (concreteFn, st1) := internInst st concreteKey
  let pf ← findFun? bundle concreteKey.funId
  let localTyOf (lid : Nat) : Except String PolyTyId :=
    match pf.locals.find? (fun p => p.1 == lid) with
    | some (_, pty) => .ok pty
    | none => .error s!"function `{pf.name}` missing local #{lid}"
  let concreteArgTys ← pf.args.mapM fun lid => do
    resolvePolyTy? T bundle concreteKey.env (← localTyOf lid)
  let concreteRetTy ← resolvePolyTy? T bundle concreteKey.env (← localTyOf pf.ret)
  if msig.inputs.length != concreteArgTys.length then
    throw s!"synthesized vtable shim for `{td.name}` method {methodId}: arity mismatch ({msig.inputs.length} vs {concreteArgTys.length})"
  let some msigRecvId := msig.inputs[0]?
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: trait signature has no receiver"
  let some concreteRecvTy := concreteArgTys[0]?
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: method `{pf.name}` has no receiver argument"
  let msigRecvDef ← getPolyTy? bundle msigRecvId
  let isSelfTypeVar (id : PolyTyId) : Bool :=
    match getPolyTy? bundle id with
    | .ok (.TypeVar 0 0) => true
    | _ => false
  let dynPi : PointeeInfo := {
    layout := .TraitObject ⟨mkName td.id⟩
    inhabited := true
    unsafe_cells := .TraitObject
    freeze := td.impliedFreeze
    unpin := td.impliedUnpin
  }
  let (dynRecvTy, isByValueSelf) : Ty × Bool ← match msigRecvDef with
    | .Ref rk selfId =>
      if !isSelfTypeVar selfId then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self ref receiver {repr msigRecvDef}"
      match concreteRecvTy with
      | .Ptr (.Ref rk' pi) =>
        if rk' != rk || pi.layout.metaKind != .None then
          throw s!"synthesized vtable shim for `{td.name}` method {methodId}: mismatched concrete ref receiver {repr concreteRecvTy}"
        pure (.Ptr (.Ref rk dynPi), false)
      | other =>
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected ref receiver, got {repr other}"
    | .Box selfId _ =>
      if !isSelfTypeVar selfId then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self Box receiver {repr msigRecvDef}"
      match concreteRecvTy with
      | .Ptr (.Box pi) =>
        if pi.layout.metaKind != .None then
          throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-thin concrete Box receiver {repr concreteRecvTy}"
        pure (.Ptr (.Box dynPi), false)
      | other =>
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected Box receiver, got {repr other}"
    | .RawPtr _ selfId =>
      if !isSelfTypeVar selfId then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self raw ptr receiver {repr msigRecvDef}"
      match concreteRecvTy with
      | .Ptr (.Raw .None) =>
        pure (.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩)), false)
      | other =>
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected thin raw ptr receiver, got {repr other}"
    | .TypeVar 0 0 =>
      if concreteRecvTy.metaKind != .None then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: unsized by-value Self receiver {repr concreteRecvTy}"
      -- By-value `self: Self` dyn methods (e.g. `FnOnce::call_once`) receive `*mut dyn Trait`
      -- in the vtable ABI and move out of `*(target_self as *mut Self)`.
      pure (.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩)), true)
    | other =>
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: unsupported trait receiver shape {repr other}"
  let shimAbi := msig.abi
  let cacheKey := (td.id, concreteFn, dynRecvTy, shimAbi, isByValueSelf)
  match st1.vtableMethodShims.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => return (nm, st1)
  | none =>
    let fnName : FnName := ⟨mkName st1.nextFnId⟩
    let shimArgTys : List Ty := dynRecvTy :: concreteArgTys.drop 1
    let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
    localsMap := (localsMap.insert ⟨mkName 0⟩ concreteRetTy).2
    let mut argLocs : List LocalName := []
    for (aty, idx) in shimArgTys.zipIdx do
      let loc : LocalName := ⟨mkName (idx + 1)⟩
      localsMap := (localsMap.insert loc aty).2
      argLocs := argLocs ++ [loc]
    let recvArg : ArgumentExpr :=
      if isByValueSelf then
        ArgumentExpr.InPlace (.Deref (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩))) concreteRecvTy)
      else
        ArgumentExpr.ByValue (.UnOp (.Cast (.Transmute concreteRecvTy))
          (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩))))
    let callArgs : List ArgumentExpr :=
      recvArg :: (argLocs.drop 1).map fun l => ArgumentExpr.InPlace (.Local l)
    let bb0 : BasicBlock := {
      statements := argLocs.map fun l => .Validate (.Local l) true
      terminator := .Call (.Constant (.FnPointer concreteFn) (.Ptr .FnPtr))
        pf.callingConvention callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    }
    let bb1 : BasicBlock := {
      statements := []
      terminator := .Return
      kind := .Regular
    }
    let blocksMap := ((SpecMap.empty.insert ⟨mkName 0⟩ bb0).2.insert ⟨mkName 1⟩ bb1).2
    let fn : Function := {
      locals := localsMap
      args := argLocs
      ret := ⟨mkName 0⟩
      calling_convention := shimAbi
      blocks := blocksMap
      start := ⟨mkName 0⟩
      implicit_writes := pf.implicitWrites
    }
    return (fnName, { st1 with
      functions := (st1.functions.insert fnName fn).2
      nextFnId := st1.nextFnId + 1
      vtableMethodShims := (cacheKey, fnName) :: st1.vtableMethodShims
    })

def internBuiltinSizedVTable? (T : Type) [Target T] (bundle : PolyBundle) (traitId : Nat)
    (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef := none) (st : MonoState) :
    Except String (VTableName × MonoState) := do
  let pi := rSelf.pointee
  let key := (traitId, rSelf.ty, pi, selfDestructRef?)
  let optTrBeqExact : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
    | some a, some b => a.beqExact b
    | none, none => true
    | _, _ => false
  match st.builtinSizedVTablesFull.find? (fun p => p.1.1 == traitId && p.1.2.1 == rSelf.ty && p.1.2.2.1 == pi && optTrBeqExact p.1.2.2.2 selfDestructRef?) with
  | some (_, nm) => return (nm, st)
  | none =>
    let (.Sized sz al) := pi.layout
      | throw s!"builtin VTable for trait #{traitId} self type is not sized"
    let (.Sized cells) := pi.unsafe_cells
      | throw s!"builtin VTable for trait #{traitId} self type has non-sized UnsafeCell strategy"
    let td ← findTraitDecl? bundle traitId
    let vtName : VTableName := ⟨mkName st.nextVTableId⟩
    let mut curSt : MonoState := {
      st with
        builtinSizedVTablesFull := (key, vtName) :: st.builtinSizedVTablesFull
        nextVTableId := st.nextVTableId + 1
    }
    let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
    let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
    for slotIdx in slots do
      if td.dropSlot? == some slotIdx then
        let some dRef := selfDestructRef?
          | throw s!"builtin VTable `{td.name}` (#{traitId}) missing Self: Destruct proof for slot {slotIdx}"
        let (fnName, nxtSt) ← internDropShimForDestruct? T bundle traitId rSelf dRef curSt
        curSt := nxtSt
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      else
        throw s!"builtin VTable `{td.name}` (#{traitId}) cannot synthesize slot {slotIdx}"
    let vtable : VTable := {
      trait_name := ⟨mkName traitId⟩
      size := sz
      align := al
      cells
      methods := methodsMap
    }
    return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })

mutual
  def internVTable? (T : Type) [Target T] (bundle : PolyBundle)
      (globalId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel : Nat := 32) :
      Except String (VTableName × MonoState) := do
    match fuel with
    | 0 => throw s!"internVTable? fuel exhausted on global #{globalId}"
    | fuel' + 1 =>
      let key : VTableMonoKey := { globalId, env := vtEnv }
      match st.vtableAssigned.find? (fun p => p.1 == key) with
      | some (_, nm) => return (nm, st)
      | none =>
        let vt ← findVTableDecl? bundle globalId
        let rSelf ← resolvePoly? T bundle vtEnv vt.selfTy true
        let (.Sized sz al) := rSelf.pointee.layout
          | throw s!"VTable `{vt.name}` (#{vt.id}) self type is not sized"
        let (.Sized cells) := rSelf.pointee.unsafe_cells
          | throw s!"VTable `{vt.name}` (#{vt.id}) self type has non-sized UnsafeCell strategy"
        let selfDestructRef? ← do
          let timpl? := bundle.traitImpls.find? fun ti =>
            ti.vtableGlobalId == some globalId &&
            ti.numTypeVars == vt.numTypeVars &&
            ti.numConstVars == vt.numConstVars &&
            ti.numTraitClauses == vt.numTraitClauses
          match timpl? with
          | some timpl =>
            let td ← findTraitDecl? bundle vt.traitId
            match td.selfDestructClauseIdx? with
            | some dIdx =>
              match timpl.impliedTraitRefs[dIdx]? with
              | some dTrId =>
                let dRef ← resolveTraitRef? T bundle vtEnv dTrId
                pure (some dRef)
              | none => pure none
            | none => pure none
          | none => pure none
        let vtName : VTableName := ⟨mkName st.nextVTableId⟩
        let mut curSt : MonoState := {
          st with
            vtableAssigned := (key, vtName) :: st.vtableAssigned
            nextVTableId := st.nextVTableId + 1
        }
        let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
        for (slotIdx, mFun) in vt.methods do
          let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun mFun) curSt
          curSt := nxtSt
          methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
        for ss in vt.superSlots do
          let (superVtName, nxtSt) ← match ss.target with
            | .Global gid tArgs cArgs trArgs =>
              let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
              let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
              let sTrs ← trArgs.mapM (resolveTraitRef? T bundle vtEnv)
              let subEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs }
              internVTable? T bundle gid subEnv curSt fuel'
            | .TraitRef trId =>
              let sRef ← resolveTraitRef? T bundle vtEnv trId
              match sRef with
              | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                let sTimpl ← findTraitImpl? bundle sImplId
                let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                match sTimpl.vtableGlobalId with
                | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
                | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
              | .Builtin sTid _ _ =>
                internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
              | other =>
                throw s!"supertrait slot {ss.slotIdx} of VTable `{vt.name}` resolved to {repr other}"
          curSt := nxtSt
          let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId curSt
          curSt := nxtSt2
          methodsMap := (methodsMap.insert ⟨mkName ss.slotIdx⟩ getterFn).2
        let vtable : VTable := {
          trait_name := ⟨mkName vt.traitId⟩
          size := sz
          align := al
          cells
          methods := methodsMap
        }
        return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })

  def internSynthesizedVTable? (T : Type) [Target T] (bundle : PolyBundle)
      (implId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel : Nat := 32) :
      Except String (VTableName × MonoState) := do
    match fuel with
    | 0 => throw s!"internSynthesizedVTable? fuel exhausted on TraitImpl #{implId}"
    | fuel' + 1 =>
      let key := (implId, vtEnv)
      match st.synthVTables.find? (fun p => p.1 == key) with
      | some (_, nm) => return (nm, st)
      | none =>
        let timpl ← findTraitImpl? bundle implId
        let td ← findTraitDecl? bundle timpl.traitId
        let some selfPolyTy := timpl.implTypeArgs[0]?
          | throw s!"TraitImpl `{timpl.name}` (#{implId}) has no self type for synthesized vtable"
        let rSelf ← resolvePoly? T bundle vtEnv selfPolyTy true
        let (.Sized sz al) := rSelf.pointee.layout
          | throw s!"TraitImpl `{timpl.name}` (#{implId}) self type is not sized for synthesized vtable"
        let (.Sized cells) := rSelf.pointee.unsafe_cells
          | throw s!"TraitImpl `{timpl.name}` (#{implId}) self type has non-sized UnsafeCell strategy"
        let selfDestructRef? ← match td.selfDestructClauseIdx? with
          | some dIdx =>
            match timpl.impliedTraitRefs[dIdx]? with
            | some dTrId =>
              let dRef ← resolveTraitRef? T bundle vtEnv dTrId
              pure (some dRef)
            | none =>
              throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {dIdx} for Self: Destruct"
          | none => pure none
        let vtName : VTableName := ⟨mkName st.nextVTableId⟩
        let mut curSt : MonoState := {
          st with
            synthVTables := (key, vtName) :: st.synthVTables
            nextVTableId := st.nextVTableId + 1
        }
        let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
        let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
        for slotIdx in slots do
          let fnName ←
            match td.vtableMethodMap.find? (fun p => p.2 == slotIdx) with
            | some (methodId, _) =>
              let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId)
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {methodId} for vtable slot {slotIdx}"
              let (nm, nxtSt) ← internVTableMethodShim? T bundle td methodId vtEnv methodFun curSt
              curSt := nxtSt
              pure nm
            | none =>
              if td.vtableMethodSlots.isNone then
                let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == slotIdx)
                  | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {slotIdx} for synthesized vtable"
                let (nm, nxtSt) ← internVTableMethodShim? T bundle td slotIdx vtEnv methodFun curSt
                curSt := nxtSt
                pure nm
              else if td.dropSlot? == some slotIdx then
                let some dRef := selfDestructRef?
                  | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing Self: Destruct proof for vtable slot {slotIdx}"
                let (nm, nxtSt) ← internDropShimForDestruct? T bundle td.id rSelf dRef curSt
                curSt := nxtSt
                pure nm
              else if let some (_, impIdx, superTraitId) := td.superTraitSlots.find? (fun p => p.1 == slotIdx) then
                let some superTrId := timpl.impliedTraitRefs[impIdx]?
                  | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {impIdx} for supertrait slot {slotIdx}"
                let sRef ← resolveTraitRef? T bundle vtEnv superTrId
                let (superVtName, nxtSt) ← match sRef with
                  | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                    let sTimpl ← findTraitImpl? bundle sImplId
                    let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                    match sTimpl.vtableGlobalId with
                    | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
                    | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
                  | .Builtin sTid _ _ =>
                    internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
                  | other =>
                    throw s!"TraitImpl `{timpl.name}` (#{implId}) supertrait slot {slotIdx} resolved to {repr other}"
                curSt := nxtSt
                let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName superTraitId curSt
                curSt := nxtSt2
                pure getterFn
              else
                throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method for vtable slot {slotIdx}"
          methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
        let vtable : VTable := {
          trait_name := ⟨mkName td.id⟩
          size := sz
          align := al
          cells
          methods := methodsMap
        }
        return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })
end


private def mkCheckedIntConstExpr? (val : Int) (expectedTy : Ty) : Except String ValueExpr := do
  match expectedTy with
  | .Int it =>
    if !it.canRepresent val then
      throw s!"integer constant {val} out of bounds for {repr it}"
    return .Constant (.Int val) (.Int it)
  | .PatternedPrim (.Int it) _ =>
    if !it.canRepresent val then
      throw s!"integer constant {val} out of bounds for patterned {repr it}"
    return .UnOp (.Cast (.Transmute expectedTy)) (.Constant (.Int val) (.Int it))
  | _ =>
    throw s!"integer constant {val} expected integer type, got {repr expectedTy}"

def lowerConst? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (c : PolyConst) (expectedTy : Ty) (st : MonoState) :
    Except String (ValueExpr × MonoState) := do
  match c with
  | .Bool b => return (.Constant (.Bool b) .Bool, st)
  | .Int v _ =>
    return (← mkCheckedIntConstExpr? v expectedTy, st)
  | .Var depth vid =>
    if depth != 0 then throw s!"non-zero depth {depth} for ConstVar"
    match env.constArgs[vid]? with
    | some n =>
      match expectedTy with
      | .Bool => return (.Constant (.Bool (n != 0)) .Bool, st)
      | _ => return (← mkCheckedIntConstExpr? n expectedTy, st)
    | none => throw s!"missing ConstVar {vid}"
  | .SizeOf pty =>
    let sz ← resolveConstInt? T bundle env (.SizeOf pty)
    return (← mkCheckedIntConstExpr? sz expectedTy, st)
  | .AlignOf pty =>
    let al ← resolveConstInt? T bundle env (.AlignOf pty)
    return (← mkCheckedIntConstExpr? al expectedTy, st)
  | .OffsetOf adtTy variantIdx? fieldIdx =>
    let off ← resolveConstInt? T bundle env (.OffsetOf adtTy variantIdx? fieldIdx)
    return (← mkCheckedIntConstExpr? off expectedTy, st)
  | .TypeId _ =>
    throw "out-of-scope: type-id: unsupported Const::TypeId (non-injective after type erasure)"
  | .FnPtr funId tArgs cArgs trArgs =>
    let (fnName, st') ← resolveCallee? T bundle env (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) st
    match expectedTy with
    | .Ptr .FnPtr => return (.Constant (.FnPointer fnName) expectedTy, st')
    | .PatternedPrim (.Ptr .FnPtr) _ =>
      return (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.FnPointer fnName) (.Ptr .FnPtr)), st')
    | _ => throw s!"FnPointer expected FnPtr type, got {repr expectedTy}"
  | .TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    let (fnName, st') ← resolveCallee? T bundle env (.Trait tr mid tArgs cArgs trArgs selfTy?) st
    match expectedTy with
    | .Ptr .FnPtr => return (.Constant (.FnPointer fnName) expectedTy, st')
    | .PatternedPrim (.Ptr .FnPtr) _ =>
      return (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.FnPointer fnName) (.Ptr .FnPtr)), st')
    | _ => throw s!"FnPointer expected FnPtr type, got {repr expectedTy}"
  | .PtrNoProvenance addr =>
    if !SpecInt.inBounds addr .Unsigned (Target.ptrSize T) then
      throw s!"PtrNoProvenance address {addr} out of target pointer bounds"
    match expectedTy with
    | .Ptr ptrTy =>
      if ptrTy.metaKind != .None then
        throw s!"PtrNoProvenance requires thin pointer type, got {repr expectedTy}"
      else
        return (.Constant (.PointerWithoutProvenance addr) expectedTy, st)
    | .PatternedPrim (.Ptr ptrTy) _ =>
      if ptrTy.metaKind != .None then
        throw s!"PtrNoProvenance requires thin pointer type, got {repr expectedTy}"
      else
        return (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.PointerWithoutProvenance addr) (.Ptr ptrTy)), st)
    | _ => throw s!"PtrNoProvenance expected pointer type, got {repr expectedTy}"
  | .GlobalRef declId _ _ =>
    if let some g := bundle.globals.find? (·.id == declId) then
      if g.isThreadLocal then
        throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
    if expectedTy.metaKind != .None then
      throw s!"cannot load unsized GlobalRef #{declId} at type {repr expectedTy}"
    let ptrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := ⟨mkName declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))
    return (.Load (.Deref ptrExpr expectedTy), markGlobalUsed st declId)
  | .VTablePtr globalId _ tArgs cArgs trArgs =>
    let rTys ← tArgs.mapM (resolvePoly? T bundle env · true)
    let mConsts ← cArgs.mapM (resolveConstInt? T bundle env)
    let rTrs ← trArgs.mapM (resolveTraitRef? T bundle env)
    let vtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }
    let (vtName, st') ← internVTable? T bundle globalId vtEnv st
    return (.Constant (.VTablePointer vtName) expectedTy, st')
  | .TraitVTablePtr trId _ =>
    let resolvedRef ← resolveTraitRef? T bundle env trId
    match resolvedRef with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      let (vtName, st') ←
        match timpl.vtableGlobalId with
        | some vtGid => internVTable? T bundle vtGid vtEnv st
        | none => internSynthesizedVTable? T bundle implId vtEnv st
      return (.Constant (.VTablePointer vtName) expectedTy, st')
    | .UnsupportedDynAssocBound tid =>
      throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
    | other => throw s!"cannot resolve TraitVTablePtr for non-concrete TraitRef {repr other}"
  | .TraitConst trId cid =>
    let resolvedRef ← resolveTraitRef? T bundle env trId
    match resolvedRef with
    | .Impl implId implTys _ _ =>
      let timpl ← findTraitImpl? bundle implId
      let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid)
        | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing associated const {cid}"
      let some g := bundle.globals.find? (·.id == gref.declId)
        | throw s!"missing TraitConst global {gref.declId}"
      if g.bytes.isNone then
        match if g.isLocal || !g.isStdSizedTypeProp then none else evalSizedTypePropInt? T g.name implTys expectedTy with
        | some n =>
          if expectedTy == .Bool then
            return (.Constant (.Bool (n != 0)) .Bool, st)
          else
            return (← mkCheckedIntConstExpr? n expectedTy, st)
        | none => throw s!"TraitConst global `{g.name}` (#{g.id}) has no static bytes"
      if expectedTy.metaKind != .None then
        throw s!"cannot load unsized TraitConst global `{g.name}` (#{g.id}) at type {repr expectedTy}"
      let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := ⟨mkName gref.declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))
      return (.Load (.Deref ptrExpr expectedTy), markGlobalUsed st gref.declId)
    | .UnsupportedDynAssocBound tid =>
      throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
    | other => throw s!"cannot resolve TraitConst for non-concrete TraitRef {repr other}"
  | .Unsupported msg => throw s!"unsupported PolyConst: {msg}"

/-- Context for field-sensitive, indirect-pointer-aware cyclic-static retag suppression (`R92-H1`). -/
structure CyclicEvalCtx where
  noRetagTrees : Std.HashMap Nat CyclicTaintTree := {}
  cyclicGids : List Nat := []
  extraCyclicStoreGids : List Nat := []
  localTys : Nat → Option Ty := fun _ => none

def CyclicEvalCtx.isActive (ctx : CyclicEvalCtx) : Bool :=
  !ctx.noRetagTrees.isEmpty || !ctx.cyclicGids.isEmpty || !ctx.extraCyclicStoreGids.isEmpty

def CyclicEvalCtx.isOrStoresCyclicGid (ctx : CyclicEvalCtx) (gid : Nat) : Bool :=
  ctx.cyclicGids.contains gid || ctx.extraCyclicStoreGids.contains gid

private def placeIsPureStackLocal : PlaceExpr → Bool
  | .Local _ => true
  | .Field r _ | .Index r _ | .Downcast r _ => placeIsPureStackLocal r
  | .Deref _ _ => false

private def placeRootGlobal? : PlaceExpr → Option GlobalName
  | .Local _ => none
  | .Deref (.Constant (.GlobalPointer r) _) _ => some r.name
  | .Deref (.BinOp (.ConstructWidePointer _) (.Constant (.GlobalPointer r) _) _) _ => some r.name
  | .Deref _ _ => none
  | .Field p _ | .Index p _ | .Downcast p _ => placeRootGlobal? p

private def lookupUnwrittenStaticBufs (T : Type) [Target T] (bundle : PolyBundle)
    (cyclicGids : List Nat) (staticInitData : List (Nat × GlobalName × GlobalName)) :
    List (GlobalName × Size) :=
  cyclicGids.filterMap fun gid => do
    let (_, bufName, _) ← staticInitData.find? (·.1 == gid)
    let g ← bundle.globals.find? (·.id == gid)
    let gTy ← (resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty).toOption
    match gTy.layout? T with
    | some (.Sized sz _) => if sz.bytes > 0 then some (bufName, sz) else none
    | _ => none

mutual
  private def evalPlaceCyclic (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (ctx : CyclicEvalCtx) (p : PolyPlaceExpr) (fuel : Nat := 128) : Bool × CyclicTaintTree :=
    match fuel with
    | 0 => (false, .clean)
    | fuel' + 1 =>
      if !ctx.isActive then (false, .clean)
      else match p with
      | .Local id => (false, ctx.noRetagTrees.getD id .clean)
      | .Global declId _ _ =>
        let cycSelf := ctx.cyclicGids.contains declId
        let hasReloc := cycSelf || (relocLazyStaticsOf bundle declId).any ctx.isOrStoresCyclicGid
        (cycSelf, if hasReloc then .leaf else .clean)
      | .Deref operand _ =>
        match evalValueCyclic T bundle env ctx operand fuel' with
        | .clean => (false, .clean)
        | .indPtr pt => (false, pt)
        | _ => (true, .leaf)
      | .Field root idx =>
        let (rc, rt) := evalPlaceCyclic T bundle env ctx root fuel'
        let rt' := match polyPlaceResolvedTy? T bundle env ctx.localTys root with
          | some (.Tuple ..) => rt.projectField idx
          | _ => if rt == .clean then .clean else .leaf
        (rc, rt')
      | .Downcast root adtId vIdx =>
        let (rc, rt) := evalPlaceCyclic T bundle env ctx root fuel'
        let disc := variantDiscOrIdx bundle adtId vIdx
        (rc, rt.projectVariant disc)
      | .Index root idxExpr =>
        let (rc, rt) := evalPlaceCyclic T bundle env ctx root fuel'
        let rt' := match polyPlaceResolvedTy? T bundle env ctx.localTys root, constArrayIndexNat? env idxExpr with
          | some (.Array ..), some k => rt.projectField k
          | _, _ =>
            match rt with
            | .clean => .clean
            | .fields fs => fs.foldl (fun acc (_, sub) => CyclicTaintTree.join acc sub) .clean
            | _ => .leaf
        (rc, rt')
  termination_by structural fuel

  private def evalTupleCyclic (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (ctx : CyclicEvalCtx) (vs : List PolyValueExpr) (idx : Nat) (fuel : Nat := 128) :
      List (Nat × CyclicTaintTree) :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match vs with
      | [] => []
      | v :: rest =>
        let vt := evalValueCyclic T bundle env ctx v fuel'
        let restFs := evalTupleCyclic T bundle env ctx rest (idx + 1) fuel'
        if vt == .clean then restFs else (idx, vt) :: restFs
  termination_by structural fuel

  private def evalValueCyclic (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (ctx : CyclicEvalCtx) (v : PolyValueExpr) (fuel : Nat := 128) : CyclicTaintTree :=
    match fuel with
    | 0 => .clean
    | fuel' + 1 =>
      if !ctx.isActive then .clean
      else match v with
      | .Constant c _ =>
        if (constRelocLazyStatics T bundle env c).any ctx.isOrStoresCyclicGid then .leaf else .clean
      | .SizeOf _ | .AlignOf _ | .GetDiscriminant _ _ => .clean
      | .Load p => (evalPlaceCyclic T bundle env ctx p fuel').2
      | .AddrOf p _ =>
        let (ac, vt) := evalPlaceCyclic T bundle env ctx p fuel'
        if ac then .leaf else CyclicTaintTree.mkIndPtr vt
      | .Tuple elems _ =>
        CyclicTaintTree.mkFields (evalTupleCyclic T bundle env ctx elems 0 fuel')
      | .Variant adtId vIdx data _ =>
        let disc := variantDiscOrIdx bundle adtId vIdx
        CyclicTaintTree.mkVariants [(disc, evalValueCyclic T bundle env ctx data fuel')]
      | .Repeat v' _ _ | .Union _ v' _ =>
        if evalValueCyclic T bundle env ctx v' fuel' == .clean then .clean else .leaf
      | .UnOp _ v' =>
        (evalValueCyclic T bundle env ctx v' fuel').collapseAggregate
      | .BinOp _ l r =>
        CyclicTaintTree.join
          (evalValueCyclic T bundle env ctx l fuel').collapseAggregate
          (evalValueCyclic T bundle env ctx r fuel').collapseAggregate
  termination_by structural fuel
end

private def evalArgCyclic (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (ctx : CyclicEvalCtx) : PolyArgumentExpr → CyclicTaintTree
  | .ByValue v => evalValueCyclic T bundle env ctx v
  | .InPlace p => (evalPlaceCyclic T bundle env ctx p).2


mutual
  /-- Lower a `PolyPlaceExpr`, checking on-demand `pointeeOnly` projection invariants whenever
      `bundle.hasPointeeOnly` is `true` (`Phase 2`). -/
  def lowerPlaceCore? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (st : MonoState)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (allowPointeeOnly : Bool := false)
      (localPolyTys : List (Nat × PolyTyId) := [])
      (cyclicCtx : CyclicEvalCtx := {}) :
      Except String (PlaceExpr × MonoState) := do
    match p with
    | .Local id =>
      match promotedSubs.find? (·.1 == id) with
      | some (_, bufName, pointeeTy) =>
        let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))
        return (.Deref ptrExpr pointeeTy, st)
      | none => return (.Local ⟨mkName id⟩, st)
    | .Global declId _ _ =>
      let some g := bundle.globals.find? (·.id == declId)
        | throw s!"missing global {declId}"
      if g.isThreadLocal then
        throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
      let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
      let gRes ← resolvePoly? T bundle emptyEnv g.ty false
      let gty := gRes.ty
      let thinPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := ⟨mkName declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))
      match gty.metaKind with
      | .None =>
        return (.Deref thinPtrExpr gty, markGlobalUsed st declId)
      | mk =>
        let some pm := g.ptrMetadata?
          | throw s!"unsized global `{g.name}` (#{declId}) missing ptr_metadata for {repr mk}"
        let metaTy := mk.ty T
        let (metaVal, st1) ← lowerConst? T bundle emptyEnv pm metaTy st
        let widePtr : ValueExpr :=
          .BinOp (.ConstructWidePointer (.Raw mk)) thinPtrExpr metaVal
        return (.Deref widePtr gty, markGlobalUsed st1 declId)
    | .Deref operand ty =>
      let (opExpr, st') ← lowerValue? T bundle env operand st promotedSubs noRetagLocals localPolyTys cyclicCtx
      let r ← resolvePoly? T bundle env ty allowPointeeOnly
      return (.Deref opExpr r.ty, st')
    | .Field root field =>
      let (mRoot, st') ← lowerPlaceCore? T bundle env root st promotedSubs noRetagLocals allowPointeeOnly localPolyTys cyclicCtx
      if bundle.hasPointeeOnly then
        if let some rnk := placeNominalKey? T bundle env localPolyTys root then
          if isPointeeOnlyNominalKey bundle rnk then
            throw "cannot project field of pointee-only placeholder"
        if !allowPointeeOnly then
          if let some nnk := placeNominalKey? T bundle env localPolyTys p then
            if isPointeeOnlyNominalKey bundle nnk then
              throw "cannot access pointee-only placeholder field by value"
      return (.Field mRoot (Int.ofNat field), st')
    | .Index root index =>
      let (mRoot, st1) ← lowerPlaceCore? T bundle env root st promotedSubs noRetagLocals allowPointeeOnly localPolyTys cyclicCtx
      let (mIdx, st2) ← lowerValue? T bundle env index st1 promotedSubs noRetagLocals localPolyTys cyclicCtx
      if bundle.hasPointeeOnly && !allowPointeeOnly then
        if let some nnk := placeNominalKey? T bundle env localPolyTys p then
          if isPointeeOnlyNominalKey bundle nnk then
            throw "cannot index into array/slice of pointee-only placeholder by value"
      return (.Index mRoot mIdx, st2)
    | .Downcast root adtId variantIdx =>
      let (mRoot, st') ← lowerPlaceCore? T bundle env root st promotedSubs noRetagLocals allowPointeeOnly localPolyTys cyclicCtx
      if bundle.hasPointeeOnly then
        if let some rnk := placeNominalKey? T bundle env localPolyTys root then
          if isPointeeOnlyNominalKey bundle rnk then
            throw "cannot downcast pointee-only placeholder"
      let disc ← variantDiscriminant? bundle adtId variantIdx
      return (.Downcast mRoot disc, st')
  termination_by structural p

  def lowerValueList? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (st : MonoState)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localPolyTys : List (Nat × PolyTyId) := [])
      (cyclicCtx : CyclicEvalCtx := {}) :
      Except String (List ValueExpr × MonoState) := do
    match vs with
    | [] => return ([], st)
    | v :: rest => do
      let (mv, st1) ← lowerValue? T bundle env v st promotedSubs noRetagLocals localPolyTys cyclicCtx
      let (mRest, st2) ← lowerValueList? T bundle env rest st1 promotedSubs noRetagLocals localPolyTys cyclicCtx
      return (mv :: mRest, st2)
  termination_by structural vs

  def lowerValue? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (st : MonoState)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localPolyTys : List (Nat × PolyTyId) := [])
      (cyclicCtx : CyclicEvalCtx := {}) :
      Except String (ValueExpr × MonoState) := do
    match v with
    | .Constant c pty =>
      let mTy ← resolvePolyTy? T bundle env pty
      match mTy, c with
      | .Enum variants _ _ _ _, .Int disc _ =>
        match variants.get disc with
        | some var => return (.Variant disc (.Tuple [] var.ty) mTy, st)
        | none => throw s!"invalid enum constant discriminant {disc} in {repr mTy}"
      | .Enum variants _ _ _ _, .Var depth vid =>
        if depth != 0 then throw s!"non-zero depth {depth} for ConstVar"
        match env.constArgs[vid]? with
        | some disc =>
          match variants.get disc with
          | some var => return (.Variant disc (.Tuple [] var.ty) mTy, st)
          | none => throw s!"invalid enum constant discriminant {disc} in {repr mTy}"
        | none => throw s!"missing ConstVar {vid}"
      | .Tuple [] _ _, .Int _ _ | .Tuple [] _ _, .Var _ _ =>
        return (.Tuple [] mTy, st)
      | _, _ => lowerConst? T bundle env c mTy st
    | .Tuple elems pty =>
      let mTy ← resolvePolyTy? T bundle env pty
      let (mElems, st') ← lowerValueList? T bundle env elems st promotedSubs noRetagLocals localPolyTys cyclicCtx
      return (.Tuple mElems mTy, st')
    | .Repeat val count pty =>
      let mTy ← resolvePolyTy? T bundle env pty
      let n ← resolveConstInt? T bundle env count
      if n < 0 then throw s!"negative Repeat count {n}"
      let (mVal, st') ← lowerValue? T bundle env val st promotedSubs noRetagLocals localPolyTys cyclicCtx
      return (.Tuple (List.replicate n.toNat mVal) mTy, st')
    | .Union field expr unionTy =>
      let mTy ← resolvePolyTy? T bundle env unionTy
      let (mExpr, st') ← lowerValue? T bundle env expr st promotedSubs noRetagLocals localPolyTys cyclicCtx
      return (.Union (Int.ofNat field) mExpr mTy, st')
    | .Variant adtId variantIdx data enumTy =>
      let mEnumTy ← resolvePolyTy? T bundle env enumTy
      let disc ← variantDiscriminant? bundle adtId variantIdx
      let variantTy ← match mEnumTy with
        | .Enum variants _ _ _ _ =>
          match variants.get disc with
          | some var => pure var.ty
          | none => throw s!"missing variant discriminant {disc} in lowered enum"
        | _ => throw s!"expected Enum type for Variant, got {repr mEnumTy}"
      let (mData, st') ← match data with
        | .Tuple elems _ =>
          let (mElems, st1) ← lowerValueList? T bundle env elems st promotedSubs noRetagLocals localPolyTys cyclicCtx
          pure (.Tuple mElems variantTy, st1)
        | other => lowerValue? T bundle env other st promotedSubs noRetagLocals localPolyTys cyclicCtx
      return (.Variant disc mData mEnumTy, st')
    | .GetDiscriminant place placeTy? =>
      let (mPlace, st') ← lowerPlaceCore? T bundle env place st promotedSubs noRetagLocals false localPolyTys cyclicCtx
      let isEnum : Bool ← match placeTy? with
        | some ptId =>
          let mPt ← resolvePolyTy? T bundle env ptId
          pure (match mPt with | .Enum .. => true | _ => false)
        | none => pure true
      if isEnum then
        return (.GetDiscriminant mPlace, st')
      else
        -- Rust MIR `Rvalue::Discriminant` on any non-enum `Sized` type yields `0u8` (`R18-H5`).
        return (.Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }), st')
    | .Load place =>
      let (mPlace, st') ← lowerPlaceCore? T bundle env place st promotedSubs noRetagLocals false localPolyTys cyclicCtx
      return (.Load mPlace, st')
    | .AddrOf target ptrTy =>
      let (mTarget, st') ← lowerPlaceCore? T bundle env target st promotedSubs noRetagLocals true localPolyTys cyclicCtx
      let mPtrTy ← resolvePolyTy? T bundle env ptrTy
      match mPtrTy with
      | .Ptr pt =>
        let skipRetag : Bool ←
          if cyclicCtx.isActive then
            if !pt.safePointee.isSome || placeIsPureStackLocal mTarget then
              pure false
            else
              let unwrittenBufs := lookupUnwrittenStaticBufs T bundle cyclicCtx.cyclicGids st'.staticInitData
              if unwrittenBufs.isEmpty then
                pure false
              else match placeRootGlobal? mTarget with
                | some gName => pure (unwrittenBufs.any (·.1 == gName))
                | none =>
                  if (evalPlaceCyclic T bundle env cyclicCtx target).1 then
                    throw "internal error: nested cyclic safe AddrOf without Global root must be lowered at top-level Assign"
                  else
                    pure false
          else
            pure (pt.safePointee.isSome && !noRetagLocals.isEmpty && polyPlaceMentionsAny noRetagLocals target)
        if skipRetag then
          return (.UnOp (.Cast (.Transmute (.Ptr pt))) (.AddrOf mTarget (.Raw pt.metaKind)), st')
        else
          return (.AddrOf mTarget pt, st')
      | _ => throw s!"AddrOf expected PtrType, got {repr mPtrTy}"
    | .UnOp op operand =>
      let (mOperand, st') ← lowerValue? T bundle env operand st promotedSubs noRetagLocals localPolyTys cyclicCtx
      let res ← lowerUnOpExpr? T bundle env op mOperand
      return (res, st')
    | .BinOp op left right =>
      let (mLeft, st1) ← lowerValue? T bundle env left st promotedSubs noRetagLocals localPolyTys cyclicCtx
      let (mRight, st2) ← lowerValue? T bundle env right st1 promotedSubs noRetagLocals localPolyTys cyclicCtx
      let res ← lowerBinOpExpr? T bundle env op mLeft mRight
      return (res, st2)
    | .SizeOf pty =>
      let sz ← resolveConstInt? T bundle env (.SizeOf pty)
      let usizeIt := IntType.usizeTy T
      if !usizeIt.canRepresent sz then
        throw s!"SizeOf value {sz} out of bounds for usize"
      return (.Constant (.Int sz) (.Int usizeIt), st)
    | .AlignOf pty =>
      let al ← resolveConstInt? T bundle env (.AlignOf pty)
      let usizeIt := IntType.usizeTy T
      if !usizeIt.canRepresent al then
        throw s!"AlignOf value {al} out of bounds for usize"
      return (.Constant (.Int al) (.Int usizeIt), st)
  termination_by structural v
end

def lowerPlace? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (p : PolyPlaceExpr) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localPolyTys : List (Nat × PolyTyId) := [])
    (cyclicCtx : CyclicEvalCtx := {}) :
    Except String (PlaceExpr × MonoState) :=
  lowerPlaceCore? T bundle env p st promotedSubs noRetagLocals false localPolyTys cyclicCtx

def lowerStmt? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (stmt : PolyStatement) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localPolyTys : List (Nat × PolyTyId) := [])
    (cyclicCtx : CyclicEvalCtx := {}) :
    Except String (Statement × MonoState) := do
  match stmt with
  | .Assign dest src =>
    let (mDest, st1) ← lowerPlace? T bundle env dest st promotedSubs noRetagLocals localPolyTys cyclicCtx
    let (mSrc, st2) ← lowerValue? T bundle env src st1 promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.Assign mDest mSrc, st2)
  | .PlaceMention p =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.PlaceMention mP, st')
  | .SetDiscriminant dest adtId variantIdx =>
    let (mDest, st') ← lowerPlace? T bundle env dest st promotedSubs noRetagLocals localPolyTys cyclicCtx
    let disc ← variantDiscriminant? bundle adtId variantIdx
    return (.SetDiscriminant mDest disc, st')
  | .Validate p fnEntry =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.Validate mP fnEntry, st')
  | .Deinit p =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.Deinit mP, st')
  | .StorageLive loc => return (.StorageLive ⟨mkName loc⟩, st)
  | .StorageDead loc => return (.StorageDead ⟨mkName loc⟩, st)

def lowerArg? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (arg : PolyArgumentExpr) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localPolyTys : List (Nat × PolyTyId) := [])
    (cyclicCtx : CyclicEvalCtx := {}) :
    Except String (ArgumentExpr × MonoState) := do
  match arg with
  | .ByValue v =>
    let (mv, st') ← lowerValue? T bundle env v st promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.ByValue mv, st')
  | .InPlace p =>
    let (mp, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.InPlace mp, st')

def lowerArgsAndRet? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (args : List PolyArgumentExpr) (ret : PolyPlaceExpr) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localPolyTys : List (Nat × PolyTyId) := [])
    (cyclicCtx : CyclicEvalCtx := {}) :
    Except String (List ArgumentExpr × PlaceExpr × MonoState) := do
  let mut cur := st
  let mut mArgs : List ArgumentExpr := []
  for a in args do
    let (ma, st') ← lowerArg? T bundle env a cur promotedSubs noRetagLocals localPolyTys cyclicCtx
    mArgs := mArgs ++ [ma]
    cur := st'
  let (mRet, st') ← lowerPlace? T bundle env ret cur promotedSubs noRetagLocals localPolyTys cyclicCtx
  return (mArgs, mRet, st')

private def placeExprTy? (locals : SpecMap LocalName Ty) : PlaceExpr → Option Ty
  | .Local name => locals.get name
  | .Deref _ ty => some ty
  | .Field root field =>
    match placeExprTy? locals root with
    | some (.Tuple sizedFields _ unsizedField) =>
      if field ≥ 0 then
        let idx := field.toNat
        if idx < sizedFields.length then
          (sizedFields[idx]?).map Prod.snd
        else if idx == sizedFields.length then
          unsizedField
        else none
      else none
    | some (.Union fields _ _ _) =>
      if field ≥ 0 then
        (fields[field.toNat]?).map Prod.snd
      else none
    | _ => none
  | .Index root _ =>
    match placeExprTy? locals root with
    | some (.Array elem _) | some (.Slice elem) => some elem
    | _ => none
  | .Downcast root disc =>
    match placeExprTy? locals root with
    | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
    | _ => none

mutual
  private def collectPlaceNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyPlaceExpr → Except String (List PolyPlaceExpr)
    | .Local _ | .Global _ _ _ => return []
    | .Deref operand _ => collectValueNonEnumDiscPlaces? T bundle env operand
    | .Field root _ | .Downcast root _ _ => collectPlaceNonEnumDiscPlaces? T bundle env root
    | .Index root index => do
      let ps1 ← collectPlaceNonEnumDiscPlaces? T bundle env root
      let ps2 ← collectValueNonEnumDiscPlaces? T bundle env index
      return ps1 ++ ps2

  private def collectValueListNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      List PolyValueExpr → Except String (List PolyPlaceExpr)
    | [] => return []
    | v :: rest => do
      let ps1 ← collectValueNonEnumDiscPlaces? T bundle env v
      let ps2 ← collectValueListNonEnumDiscPlaces? T bundle env rest
      return ps1 ++ ps2

  private def collectValueNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyValueExpr → Except String (List PolyPlaceExpr)
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => return []
    | .Tuple elems _ => collectValueListNonEnumDiscPlaces? T bundle env elems
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v =>
      collectValueNonEnumDiscPlaces? T bundle env v
    | .GetDiscriminant place placeTy? => do
      let inner ← collectPlaceNonEnumDiscPlaces? T bundle env place
      match placeTy? with
      | some ptId =>
        let mPt ← resolvePolyTy? T bundle env ptId
        match mPt with
        | .Enum .. => return inner
        | _ => return inner ++ [place]
      | none => return inner
    | .Load place | .AddrOf place _ => collectPlaceNonEnumDiscPlaces? T bundle env place
    | .BinOp _ l r => do
      let ps1 ← collectValueNonEnumDiscPlaces? T bundle env l
      let ps2 ← collectValueNonEnumDiscPlaces? T bundle env r
      return ps1 ++ ps2
end

private def collectStmtNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyStatement → Except String (List PolyPlaceExpr)
  | .Assign dest src => do
    let ps1 ← collectPlaceNonEnumDiscPlaces? T bundle env dest
    let ps2 ← collectValueNonEnumDiscPlaces? T bundle env src
    return ps1 ++ ps2
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
    collectPlaceNonEnumDiscPlaces? T bundle env p
  | .StorageLive _ | .StorageDead _ => return []

private def collectArgNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyArgumentExpr → Except String (List PolyPlaceExpr)
  | .ByValue v => collectValueNonEnumDiscPlaces? T bundle env v
  | .InPlace p => collectPlaceNonEnumDiscPlaces? T bundle env p

private def collectTermNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyTerminator → Except String (List PolyPlaceExpr)
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => return []
  | .Switch val _ _ | .StartUnwind val _ => collectValueNonEnumDiscPlaces? T bundle env val
  | .Intrinsic _ args ret _ => do
    let ps1 ← collectValueListNonEnumDiscPlaces? T bundle env args
    let ps2 ← collectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps1 ++ ps2
  | .Call _ _ args ret _ _ => do
    let mut ps : List PolyPlaceExpr := []
    for a in args do
      ps := ps ++ (← collectArgNonEnumDiscPlaces? T bundle env a)
    let pr ← collectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps ++ pr
  | .CallIndirect fnVal _ args ret _ _ => do
    let mut ps ← collectValueNonEnumDiscPlaces? T bundle env fnVal
    for a in args do
      ps := ps ++ (← collectArgNonEnumDiscPlaces? T bundle env a)
    let pr ← collectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps ++ pr
  | .Drop place _ _ _ _ _ packedSub? _ => do
    let ps1 ← collectPlaceNonEnumDiscPlaces? T bundle env place
    match packedSub? with
    | some (base, _, _) =>
      let ps2 ← collectPlaceNonEnumDiscPlaces? T bundle env base
      return ps1 ++ ps2
    | none => return ps1

@[nospecialize] def lowerResolvedCall? (T : Type) [Target T] (bundle : PolyBundle)
    (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (mArgs0 : List ArgumentExpr) (mRet : PlaceExpr)
    (nextOpt : Option BbName) (unwindOpt : Option BbName)
    (st : MonoState)
    (inStaticInit : Bool := false)
    (calleeCyclicArgs : List Nat := [])
    (cyclicGids : List Nat := [])
    (cyclicGraph? : Option StaticDepGraph := none)
    (calleeCyclicArgTrees : List (Nat × CyclicTaintTree) := []) :
    Except String (Terminator × MonoState) := do
  match resolvedCallee with
  | .noopDestruct =>
    match nextOpt with
    | some nb => return (.Goto nb, st)
    | none => return (.Unreachable, st)
  | .mono key =>
    let calleeCyclicGids : List Nat :=
      if cyclicGids.isEmpty then []
      else if !calleeCyclicArgs.isEmpty then
        sortNatsAsc cyclicGids
      else match cyclicGraph? with
        | some gr =>
          match gr.fns.findIdx? (fun (f, e, _) => f == key.funId && e == key.env) with
          | some cIdx =>
            let cAddrTrans := expandTransitiveAddrGids gr gr.fnAddrStatics[cIdx]!
            sortNatsAsc (cAddrTrans.filter (cyclicGids.contains ·))
          | none => sortNatsAsc cyclicGids
        | none => sortNatsAsc cyclicGids
    let effKey : MonoKey :=
      if inStaticInit then
        { key with
          inStaticInit := true
          cyclicGids := calleeCyclicGids
          cyclicNoRetagArgs := calleeCyclicArgs
          cyclicNoRetagArgTrees := calleeCyclicArgTrees }
      else key
    let (calleeName, st1) := internInst st effKey
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)
  | .dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey? =>
    let (calleeName, byValRawRecvTy?, st1) ← internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey? st
    let mArgs ← match byValRawRecvTy? with
      | none => pure mArgs0
      | some rawRecvTy =>
        match mArgs0 with
        | .InPlace recvPlace :: rest =>
          pure (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest)
        | other =>
          throw s!"by-value dyn dispatch expected InPlace receiver argument, got {repr other}"
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs mRet nextOpt unwindOpt, st1)
  | .builtinCopyClone isCloneFrom rSelf =>
    let (calleeName, st1) := internBuiltinCopyClone? isCloneFrom rSelf st
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)
  | .staticGlobalGetter gid gTy =>
    let (calleeName, st1) := internStaticGlobalGetter? gid gTy st
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)
  | .staticInitAddr gid =>
    let (calleeName, st1) ← internStaticInitAddr? T bundle gid inStaticInit st
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)

def lowerTerm? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (term : PolyTerminator) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (inStaticInit : Bool := false)
    (noRetagLocals : Std.HashSet Nat := {})
    (cyclicGids : List Nat := [])
    (cyclicGraph? : Option StaticDepGraph := none)
    (localPolyTys : List (Nat × PolyTyId) := [])
    (cyclicCtx : CyclicEvalCtx := {}) :
    Except String (Terminator × MonoState) := do
  match term with
  | .Goto bid => return (.Goto ⟨mkName bid⟩, st)
  | .Switch val cases fb =>
    let (mVal, st') ← lowerValue? T bundle env val st promotedSubs noRetagLocals localPolyTys cyclicCtx
    let mut cmap : SpecMap Int BbName := SpecMap.empty
    for (k, bid) in cases do
      cmap := (cmap.insert k ⟨mkName bid⟩).2
    return (.Switch mVal cmap ⟨mkName fb⟩, st')
  | .Unreachable => return (.Unreachable, st)
  | .Intrinsic intr args ret nextOpt =>
    let (mArgs, st1) ← lowerValueList? T bundle env args st promotedSubs noRetagLocals localPolyTys cyclicCtx
    let (mRet, st2) ← lowerPlace? T bundle env ret st1 promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.Intrinsic intr.toMini mArgs mRet (nextOpt.map (fun b => ⟨mkName b⟩)), st2)
  | .Call callee cc args ret nextOpt unwindOpt =>
    match ← resolveCalleeFull? T bundle env callee with
    | .noopDestruct =>
      match nextOpt with
      | some nb => return (.Goto ⟨mkName nb⟩, st)
      | none => return (.Unreachable, st)
    | resolvedCallee =>
      let (calleeCyclicArgs, calleeCyclicArgTrees) : List Nat × List (Nat × CyclicTaintTree) :=
        if cyclicCtx.isActive then
          let trees := args.zipIdx.filterMap fun (a, ci) =>
            let t := evalArgCyclic T bundle env cyclicCtx a
            if t != .clean then some (ci, t) else none
          (trees.map Prod.fst, trees)
        else if noRetagLocals.isEmpty then ([], [])
        else
          let idxs := args.zipIdx.filterMap fun (a, ci) =>
            if polyArgMentionsAny noRetagLocals a then some ci else none
          (idxs, [])
      let (mArgs0, mRet, st1) ← lowerArgsAndRet? T bundle env args ret st promotedSubs noRetagLocals localPolyTys cyclicCtx
      lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet
        (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩))
        st1 inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? calleeCyclicArgTrees
  | .CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    let (mFnVal, st1) ← lowerValue? T bundle env fnVal st promotedSubs noRetagLocals localPolyTys cyclicCtx
    let (mArgs, mRet, st2) ← lowerArgsAndRet? T bundle env args ret st1 promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.Call mFnVal cc mArgs mRet
      (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)), st2)
  | .Drop .. =>
    throw "internal error: PolyTerminator.Drop must be lowered in instantiatePolyFunction?"
  | .Return => return (.Return, st)
  | .StartUnwind payload ub =>
    let (mPay, st') ← lowerValue? T bundle env payload st promotedSubs noRetagLocals localPolyTys cyclicCtx
    return (.StartUnwind mPay ⟨mkName ub⟩, st')
  | .StopUnwind nb => return (.StopUnwind ⟨mkName nb⟩, st)
  | .ResumeUnwind => return (.ResumeUnwind, st)


mutual
  private def tyValidateDepth : Ty → Nat
    | .Tuple fs _ none => 1 + tyFieldListValidateDepth fs
    | .Enum ⟨entries⟩ _ _ _ _ => 1 + tyVariantListValidateDepth entries
    | .Array e _ => 1 + tyValidateDepth e
    | _ => 1
  termination_by t => sizeOf t

  private def tyFieldListValidateDepth : List (Offset × Ty) → Nat
    | [] => 0
    | (_, t) :: rest => max (tyValidateDepth t) (tyFieldListValidateDepth rest)
  termination_by fs => sizeOf fs

  private def tyVariantListValidateDepth : List (Int × Variant) → Nat
    | [] => 0
    | (_, ⟨vty, _⟩) :: rest => max (tyValidateDepth vty) (tyVariantListValidateDepth rest)
  termination_by vs => sizeOf vs
end

mutual
  private def tyLargeArrayDepth : Ty → Nat
    | .Tuple fs _ none => tyFieldListLargeArrayDepth fs
    | .Enum ⟨entries⟩ _ _ _ _ => tyVariantListLargeArrayDepth entries
    | .Array e c => (if c.toNat > 16 then 1 else 0) + tyLargeArrayDepth e
    | _ => 0
  termination_by t => sizeOf t

  private def tyFieldListLargeArrayDepth : List (Offset × Ty) → Nat
    | [] => 0
    | (_, t) :: rest => max (tyLargeArrayDepth t) (tyFieldListLargeArrayDepth rest)
  termination_by fs => sizeOf fs

  private def tyVariantListLargeArrayDepth : List (Int × Variant) → Nat
    | [] => 0
    | (_, ⟨vty, _⟩) :: rest => max (tyLargeArrayDepth vty) (tyVariantListLargeArrayDepth rest)
  termination_by vs => sizeOf vs
end

private def buildInUnwrittenBufsU8 (T : Type) [Target T]
    (thinPtr : ValueExpr) (unwrittenBufs : List (GlobalName × Size)) : ValueExpr :=
  let usizeTy : Ty := .Int (IntType.usizeTy T)
  let mkInBuf (bufName : GlobalName) (sz : Size) : ValueExpr :=
    let basePtr : ValueExpr :=
      .Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))
    let endPtr : ValueExpr :=
      .BinOp (.PtrOffset false) basePtr (.Constant (.Int sz.bytes) usizeTy)
    let geU8 : ValueExpr :=
      .UnOp (.Cast (.Transmute (.Int u8IntTy))) (.BinOp (.Rel .Ge) thinPtr basePtr)
    let ltU8 : ValueExpr :=
      .UnOp (.Cast (.Transmute (.Int u8IntTy))) (.BinOp (.Rel .Lt) thinPtr endPtr)
    .BinOp (.Int .BitAnd) geU8 ltU8
  match unwrittenBufs with
  | (b0, s0) :: rest =>
    rest.foldl (fun acc (b, s) => .BinOp (.Int .BitOr) acc (mkInBuf b s)) (mkInBuf b0 s0)
  | [] => .Constant (.Int 0) (.Int u8IntTy)

/-- Emit `Statement.Validate` selectively on clean sub-fields / array elements / enum variant
    payloads of an aggregate place (`R92-H1`, `R93`, `R94-3-M1`), preserving Tree Borrows retags
    and function-entry protectors on clean sub-values while skipping only unwritten cyclic-static
    back-edge pointers. Uses counted loops for large arrays (`count > 16`) and provenance-exact
    runtime buffer-range guards on `.leaf` safe pointers. -/
private def emitFilteredValidatesCFG (T : Type) [Target T]
    (mP : PlaceExpr) (mPTy : Ty) (tree : CyclicTaintTree) (fnEntry : Bool)
    (blkKind : BbKind) (curBb : BbName) (curStmts : List Statement)
    (nextBid : Nat) (blocksMap : SpecMap BbName BasicBlock)
    (fuel : Nat := 12)
    (unwrittenBufs : List (GlobalName × Size) := [])
    (loopIdxLocs : List LocalName := []) :
    BbName × List Statement × Nat × SpecMap BbName BasicBlock :=
  if (mPTy.layout? T).map (·.isSized) != some true || !(fnEntry || tyNeedsValidate mPTy) then
    (curBb, curStmts, nextBid, blocksMap)
  else
    match tree with
    | .clean | .indPtr _ =>
      (curBb, curStmts ++ [.Validate mP fnEntry], nextBid, blocksMap)
    | .fields _ | .variants _ | .leaf =>
      match fuel with
      | 0 => (curBb, curStmts, nextBid, blocksMap)
      | fuel' + 1 =>
        match mPTy with
        | .Tuple sizedFields _ none =>
          sizedFields.zipIdx.foldl (fun (cb, cs, nb, bm) ((_, fty), idx) =>
            emitFilteredValidatesCFG T (.Field mP (Int.ofNat idx)) fty (tree.projectField idx)
              fnEntry blkKind cb cs nb bm fuel' unwrittenBufs loopIdxLocs)
            (curBb, curStmts, nextBid, blocksMap)
        | .Enum variants discTy _ _ _ =>
          let joinBb : BbName := ⟨mkName nextBid⟩
          let unreachBb : BbName := ⟨mkName (nextBid + 1)⟩
          let bm0 := (blocksMap.insert unreachBb {
            statements := []
            terminator := .Unreachable
            kind := blkKind
          }).2
          let (nbFinal, bmFinal, casesFinal) := variants.entries.foldl
            (fun (nb, bm, cases) (vDisc, variant) =>
              if discTy.canRepresent vDisc then
                let armStartBb : BbName := ⟨mkName nb⟩
                let vTree := tree.projectVariant vDisc
                let (armEndBb, armEndStmts, nb', bm') : BbName × List Statement × Nat × SpecMap BbName BasicBlock :=
                  match variant.ty with
                  | .Tuple sizedFields _ none =>
                    sizedFields.zipIdx.foldl
                      (fun (cb, cs, nb0, bm0) ((_, fty), fIdx) =>
                        emitFilteredValidatesCFG T (.Field (.Downcast mP vDisc) (Int.ofNat fIdx)) fty
                          (vTree.projectField fIdx) fnEntry blkKind cb cs nb0 bm0 fuel' unwrittenBufs loopIdxLocs)
                      (armStartBb, [], nb + 1, bm)
                  | _ => (armStartBb, [], nb + 1, bm)
                let bm'' := (bm'.insert armEndBb {
                  statements := armEndStmts
                  terminator := .Goto joinBb
                  kind := blkKind
                }).2
                let cases' := (cases.insert vDisc armStartBb).2
                (nb', bm'', cases')
              else (nb, bm, cases))
            (nextBid + 2, bm0, (SpecMap.empty : SpecMap Int BbName))
          let bmWithSwitch := (bmFinal.insert curBb {
            statements := curStmts
            terminator := .Switch (.GetDiscriminant mP) casesFinal unreachBb
            kind := blkKind
          }).2
          (joinBb, [], nbFinal, bmWithSwitch)
        | .Array elem count =>
          if count <= 0 || !((elem.layout? T).map (·.isSized) == some true && (fnEntry || tyNeedsValidate elem)) then
            (curBb, curStmts, nextBid, blocksMap)
          else if count.toNat <= 16 then
            let usizeTy : Ty := .Int (IntType.usizeTy T)
            (List.range count.toNat).foldl (fun (cb, cs, nb, bm) idx =>
              emitFilteredValidatesCFG T (.Index mP (.Constant (.Int (Int.ofNat idx)) usizeTy)) elem
                (tree.projectField idx) fnEntry blkKind cb cs nb bm fuel' unwrittenBufs loopIdxLocs)
              (curBb, curStmts, nextBid, blocksMap)
          else
            match loopIdxLocs with
            | idxLoc :: restLoopLocs =>
              let usizeTy : Ty := .Int (IntType.usizeTy T)
              let hdrBb : BbName := ⟨mkName nextBid⟩
              let bodyStartBb : BbName := ⟨mkName (nextBid + 1)⟩
              let exitBb : BbName := ⟨mkName (nextBid + 2)⟩
              let joinBb : BbName := ⟨mkName (nextBid + 3)⟩
              let bm0 := (blocksMap.insert curBb {
                statements := curStmts ++ [
                  .StorageLive idxLoc,
                  .Assign (.Local idxLoc) (.Constant (.Int 0) usizeTy)
                ]
                terminator := .Goto hdrBb
                kind := blkKind
              }).2
              let ltU8 : ValueExpr :=
                .UnOp (.Cast (.Transmute (.Int u8IntTy)))
                  (.BinOp (.Rel .Lt) (.Load (.Local idxLoc)) (.Constant (.Int count) usizeTy))
              let bm1 := (bm0.insert hdrBb {
                statements := []
                terminator := .Switch ltU8 ((SpecMap.empty.insert 1 bodyStartBb).2) exitBb
                kind := blkKind
              }).2
              let elemTree : CyclicTaintTree := match tree with
                | .fields fs => fs.foldl (fun acc (_, sub) => CyclicTaintTree.join acc sub) .clean
                | other => other
              let (bodyEndBb, bodyEndStmts, nb', bm') :=
                emitFilteredValidatesCFG T (.Index mP (.Load (.Local idxLoc))) elem elemTree
                  fnEntry blkKind bodyStartBb [] (nextBid + 4) bm1 fuel' unwrittenBufs restLoopLocs
              let bm2 := (bm'.insert bodyEndBb {
                statements := bodyEndStmts ++ [
                  .Assign (.Local idxLoc)
                    (.BinOp (.Int .Add) (.Load (.Local idxLoc)) (.Constant (.Int 1) usizeTy))
                ]
                terminator := .Goto hdrBb
                kind := blkKind
              }).2
              let bm3 := (bm2.insert exitBb {
                statements := [.StorageDead idxLoc]
                terminator := .Goto joinBb
                kind := blkKind
              }).2
              (joinBb, [], nb', bm3)
            | [] =>
              (curBb, curStmts, nextBid, blocksMap)
        | _ =>
          let safePtr? : Option (PtrType × PointeeInfo × Bool) := match mPTy with
            | .Ptr pt => pt.safePointee.map fun pi => (pt, pi, false)
            | .PatternedPrim (.Ptr pt) _ => pt.safePointee.map fun pi => (pt, pi, true)
            | _ => none
          match safePtr? with
          | some (pt, pi, isPatterned) =>
            if match pi.layout with | .Sized sz _ => sz == Size.ZERO | _ => false then
              (curBb, curStmts ++ [.Validate mP fnEntry], nextBid, blocksMap)
            else if unwrittenBufs.isEmpty then
              (curBb, curStmts ++ [.Validate mP fnEntry], nextBid, blocksMap)
            else
              let rawVal : ValueExpr :=
                if isPatterned then
                  .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) (.Load mP)
                else
                  .Load mP
              let thinPtr : ValueExpr := .UnOp .GetThinPointer rawVal
              let inAnyBufU8 : ValueExpr := buildInUnwrittenBufsU8 T thinPtr unwrittenBufs
              let doValBb : BbName := ⟨mkName nextBid⟩
              let joinBb : BbName := ⟨mkName (nextBid + 1)⟩
              let bm0 := (blocksMap.insert curBb {
                statements := curStmts
                terminator := .Switch inAnyBufU8 ((SpecMap.empty.insert 0 doValBb).2) joinBb
                kind := blkKind
              }).2
              let bm1 := (bm0.insert doValBb {
                statements := [.Validate mP fnEntry]
                terminator := .Goto joinBb
                kind := blkKind
              }).2
              (joinBb, [], nextBid + 2, bm1)
          | none =>
            (curBb, curStmts ++ [.Validate mP fnEntry], nextBid, blocksMap)
termination_by structural fuel

private def checkUnsupportedSpecialOp? (pfun : PolyFunction) (sop : String) : Except String Unit := do
  if sop == "global-allocator:unsupported" then
    throw s!"out-of-scope: global-allocator: crate defines custom #[global_allocator]; MiniRust built-in allocator shims cannot model `{pfun.name}`"
  if sop == "const-heap:unsupported" then
    throw s!"out-of-scope: const-heap: CTFE-overridden intrinsic `{pfun.name}` is not modeled"
  if sop == "alloc-error-handler:unsupported" then
    throw s!"out-of-scope: alloc-error-handler: custom #[alloc_error_handler] is not modeled"
  if sop == "c-variadic:unsupported" then
    throw s!"out-of-scope: c-variadic: C-variadic function `{pfun.name}` is not modeled"
  if sop.startsWith "abi:unsupported:" then
    throw s!"out-of-scope: abi: unsupported calling convention `{sop.drop 16}` on `{pfun.name}`"

private def buildSpecialOpEntryValidates (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (argLocs : List LocalName) (argTys : List Ty) (bb0 : BbName) (st : MonoState) :
    SpecMap LocalName Ty × BbName × List Statement × SpecMap BbName BasicBlock :=
  if key.cyclicNoRetagArgTrees.isEmpty && key.cyclicNoRetagArgs.isEmpty then
    let vs := argLocs.map fun l => Statement.Validate (.Local l) true
    (localsMap, bb0, vs, SpecMap.empty)
  else
    let nLoops := argTys.foldl (fun m t => max m (tyLargeArrayDepth t)) 0
    let maxSpecLid := 1 + pfun.locals.foldl (fun m p => max m p.1) (pfun.args.foldl max pfun.ret)
    let specLoopLocs : List LocalName := (List.range nLoops).map (fun i => ⟨mkName (maxSpecLid + i)⟩)
    let usizeTy : Ty := .Int (IntType.usizeTy T)
    let localsMap' := specLoopLocs.foldl (fun acc loc => (acc.insert loc usizeTy).2) localsMap
    let unwrittenBufs := lookupUnwrittenStaticBufs T bundle key.cyclicGids st.staticInitData
    let (cb, cs, _, bm) := (argLocs.zip argTys).zipIdx.foldl
      (fun (cb, cs, nb, bm) ((l, ty), idx) =>
        let argTree : CyclicTaintTree :=
          match key.cyclicNoRetagArgTrees.find? (·.1 == idx) with
          | some (_, t) => t
          | none => if key.cyclicNoRetagArgs.contains idx then .leaf else .clean
        emitFilteredValidatesCFG T (.Local l) ty argTree true .Regular cb cs nb bm (tyValidateDepth ty + 1) unwrittenBufs specLoopLocs)
      (bb0, [], 16, SpecMap.empty)
    (localsMap', cb, cs, bm)

private def is1ZstMiniTy (ptrBytes : Int) (ty : Ty) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Int _ | .Bool | .Ptr _ | .Slice _ | .TraitObject _ => false
    | .PatternedPrim inner _ => is1ZstMiniTy ptrBytes inner fuel'
    | .Tuple _ head none => head.«end».bytes == 0 && head.align.bytes == 1
    | .Tuple _ _ (some _) => false
    | .Union _ _ sz al => sz.bytes == 0 && al.bytes == 1
    | .Enum _ _ _ sz al => sz.bytes == 0 && al.bytes == 1
    | .Array elem cnt =>
      let rec elemAlign1 (e : Ty) (af : Nat) : Bool :=
        match af with
        | 0 => false
        | af' + 1 =>
          match e with
          | .Bool => true
          | .Int it => it.size.bytes == 1
          | .Ptr _ => ptrBytes == 1
          | .PatternedPrim b _ => elemAlign1 b af'
          | .Tuple _ h none => h.align.bytes == 1
          | .Union _ _ _ al | .Enum _ _ _ _ al => al.bytes == 1
          | .Array inner _ => elemAlign1 inner af'
          | _ => false
      if cnt == 0 then elemAlign1 elem fuel'
      else is1ZstMiniTy ptrBytes elem fuel'

private def isAbsentVariantMiniTy (ptrBytes : Int) (vty : Ty) : Bool :=
  !tyLayoutInhabited vty &&
  match vty with
  | .Tuple flds _ none => flds.all fun (_, fty) => is1ZstMiniTy ptrBytes fty
  | _ => false

private def adtVariantFieldKeys? (T : Type) [Target T] (bundle : PolyBundle)
    (nk : NominalTyKey) (disc : Int) : Option (PolyAdtDecl × List NominalTyKey) := do
  let .adt declId subNoms subConsts := nk | none
  let adt ← bundle.adts.find? (·.id == declId)
  let .Enum vs := adt.kind | none
  let (_, _, vFields) ← vs.find? (fun (_, d, _) => d == disc)
  let trKeys := match bundle.oracle.entries.find? (fun e =>
      !e.isCycleStub && !e.isCycleScratch &&
      e.declId == declId && e.typeArgKeys == subNoms && e.constArgs == subConsts) with
    | some e => e.traitArgKeys.map (·.map (·, none))
    | none => []
  let kenv : KeyEnv := { tyKeys := subNoms, consts := subConsts, trKeys }
  let fNks := vFields.map fun fid =>
    (evalNominalTyKeyWithEnv? T bundle kenv none fid 32).toOption.getD .unknown
  return (adt, fNks)

private def reserveNicheIntervals (ptrBytes : Int) (monoTy : Ty)
    (orderedDiscs : List Int) (untaggedDisc : Int) (uWith : List (Int × Int)) :
    Option (List (Int × Int)) :=
  match monoTy with
  | .Enum vmap _ (.Branch _ tagIntTy _ _) _ _ =>
    let tagBytes := tagIntTy.size.bytes
    let bits := 8 * tagBytes.toNat
    if bits == 0 || bits > 128 then none
    else
      let modVal : Int := (2 : Int) ^ bits
      let maxVal : Int := modVal - 1
      let bounds? : Option (Int × Int) := match uWith with
        | [(lo, hi)] =>
          if 0 ≤ lo && lo < hi && hi ≤ modVal then some (lo, hi - 1) else none
        | [(0, end1), (start2, hi2)] =>
          if hi2 == modVal && 0 < end1 && end1 < start2 && start2 < modVal then
            some (start2, end1 - 1)
          else none
        | _ => none
      match bounds? with
      | none => none
      | some (vStart, vEnd) =>
        match (orderedDiscs.zipIdx).findSome? (fun (d, i) => if d == untaggedDisc then some i else none) with
        | none => none
        | some uIdx =>
          let nicheIdxs := (orderedDiscs.zipIdx).filterMap fun (d, i) =>
            if i == uIdx then none
            else match vmap.get d with
              | some var => if isAbsentVariantMiniTy ptrBytes var.ty then none else some i
              | none => none
          match nicheIdxs.head?, nicheIdxs.getLast? with
          | some firstIdx, some lastIdx =>
            let count : Int := Int.ofNat (lastIdx - firstIdx + 1)
            let available : Int := (((vStart - vEnd - 1) % modVal) + modVal) % modVal
            if count ≤ 0 || count > available then none
            else
              let moveStart : Int × Int := ((((vStart - count) % modVal) + modVal) % modVal, vEnd)
              let moveEnd : Int × Int := (vStart, (vEnd + count) % modVal)
              let halfMod : Int := modVal / 2
              let signedAbs (u : Int) : Int :=
                let u' := ((u % modVal) + modVal) % modVal
                if u' ≥ halfMod then modVal - u' else u'
              let (newStart, newEnd) :=
                if count == 1 && !(vStart == 0 && vEnd == 1) then
                  let nextUp := signedAbs (vEnd + 1)
                  let nextDown := signedAbs (vStart - 1)
                  if nextDown ≤ nextUp then moveStart else moveEnd
                else if vStart > vEnd then
                  moveEnd
                else if vStart ≤ maxVal - vEnd then
                  if count ≤ vStart then moveStart else moveEnd
                else
                  let end' := (vEnd + count) % modVal
                  if 1 ≤ end' && end' ≤ vEnd then moveStart else moveEnd
              if newStart ≤ newEnd then some [(newStart, newEnd + 1)]
              else some (mergeIntervals [(0, newEnd + 1), (newStart, modVal)])
          | _, _ => none
  | _ => none

private def reprCEnumTagIntervals? (ptrBytes : Int) (adt : PolyAdtDecl) (monoTy : Ty)
    (declaredDiscs : List Int) : Option (Int × Int × List (Int × Int)) :=
  if adt.repr.reprAlgo != .C || !tyLayoutInhabited monoTy then none
  else match monoTy with
  | .Enum vmap discTy disc _ _ =>
    let fallbackTagTy? := adt.repr.explicitDiscrType <|> adt.enumDiscrTy
    let tagInfo? : Option (Int × IntType) := match disc with
      | .Branch tOff it _ _ => some (tOff.bytes, it)
      | _ =>
        let inhabVars := vmap.entries.filter fun (_, v) => tyLayoutInhabited v.ty
        match inhabVars with
        | [(_, v)] =>
          match v.tagger.entries with
          | (tOff, (it, _)) :: _ => some (tOff.bytes, it)
          | [] => (fallbackTagTy? <|> some discTy).map fun it => (0, it)
        | _ => (fallbackTagTy? <|> some discTy).map fun it => (0, it)
    let _ := ptrBytes
    match tagInfo? with
    | none => none
    | some (tagOff, tagIntTy) =>
      let tagBytes := tagIntTy.size.bytes
      let bits := 8 * tagBytes.toNat
      if bits == 0 || bits > 128 then none
      else
        let modVal : Int := (2 : Int) ^ bits
        let declIvs := declaredDiscs.map fun tv =>
          let u := ((tv % modVal) + modVal) % modVal
          (u, u + 1)
        some (tagOff, tagBytes, wrappingRangeIntervals modVal declIvs)
  | _ => none

private def untaggedDiscOfEnum? (ptrBytes : Int) (orderedDiscs : List Int)
    (vmap : SpecMap Int Variant) (tagOff : Offset) (tagIntTy : IntType)
    (fb : Discriminator) (children : SpecMap (Int × Int) Discriminator)
    (plainRangeFn : Ty → Int → Int → Option (List (Int × Int))) : Option Int :=
  let tagBytes := tagIntTy.size.bytes
  let bits := 8 * tagBytes.toNat
  let modVal : Int := (2 : Int) ^ bits
  match fb with
  | .Known ud => some ud
  | .Invalid =>
    if bits == 0 || bits > 128 || !(children.entries.any fun (_, c) => c == .Invalid) then none
    else
      let cands : List (Int × Int) := orderedDiscs.filterMap fun d =>
        match vmap.get d with
        | some var =>
          if var.tagger.entries.isEmpty && !isAbsentVariantMiniTy ptrBytes var.ty then
            match plainRangeFn var.ty tagOff.bytes tagBytes with
            | some ivs =>
              let validCnt := ivs.foldl (fun acc (lo, hi) => acc + (hi - lo)) (0 : Int)
              if !ivs.isEmpty && ivs != [(0, modVal)] && 0 < validCnt && validCnt < modVal then
                some (d, validCnt)
              else none
            | none => none
          else none
        | none => none
      match cands with
      | [] => none
      | first :: rest =>
        some ((rest.foldl (fun (bestD, bestCnt) (d, cnt) =>
          if cnt < bestCnt then (d, cnt) else (bestD, bestCnt)) first).1)
  | _ => none

private def scalarRangeAtOffsetAux? (T : Type) [Target T] (bundle : PolyBundle)
    (nk : NominalTyKey) (fieldKeys? : Option (List NominalTyKey)) (ty : Ty)
    (off size : Int) (fuel : Nat := 64) : Option (List (Int × Int)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if size ≤ 0 || size > 16 then none
    else
      let ptrBytes := (Target.ptrSize T).bytes
      let bits : Nat := (8 * size).toNat
      let modVal : Int := (2 : Int) ^ bits
      match ty with
      | .Int it =>
        if off == 0 && it.size.bytes == size then some [(0, modVal)] else none
      | .Bool =>
        if off == 0 && size == 1 then some [(0, 2)] else none
      | .Ptr pt =>
        if off == 0 && size == ptrBytes then
          match pt with
          | .Raw .None | .Raw .ElementCount | .Raw (.VTablePointer _) => some [(0, modVal)]
          | .Ref _ _ | .Box _ | .FnPtr | .VTablePtr _ => some [(1, modVal)]
        else if off == ptrBytes && size == ptrBytes then
          match pt with
          | .Raw (.VTablePointer _)
          | .Ref _ { layout := .TraitObject _, .. }
          | .Box { layout := .TraitObject _, .. } => some [(1, modVal)]
          | .Raw .ElementCount | .Ref _ _ | .Box _ => some [(0, modVal)]
          | _ => none
        else none
      | .PatternedPrim inner pat =>
        let innerNk := match nk with | .pattern b _ => b | _ => .unknown
        match scalarRangeAtOffsetAux? T bundle innerNk none inner off size fuel' with
        | none => none
        | some baseIvs =>
          let after := match pat with
            | .PatternedPtrNonNull =>
              if off == 0 && size == ptrBytes then subtractInterval baseIvs 0 1 else baseIvs
            | .PatternedInt niches =>
              niches.foldl (fun acc (lo, hi) =>
                (normSignedRange modVal lo hi).foldl (fun a (nlo, nhi) => subtractInterval a nlo nhi) acc) baseIvs
          some (wrappingRangeIntervals modVal after)
      | .Union _ _ sz _ =>
        if 0 ≤ off && off + size ≤ sz.bytes then some [(0, modVal)] else none
      | .Tuple flds _ none =>
        (flds.zipIdx).findSome? fun ((foff, fty), idx) =>
          match tySizeBytes? ptrBytes fty with
          | some fsz =>
            if foff.bytes ≤ off && off + size ≤ foff.bytes + fsz then
              let fNk := match fieldKeys? with
                | some fks => fks.getD idx .unknown
                | none =>
                  match nk with
                  | .adt dId subNoms subConsts =>
                    (adtFieldNominalKey? T bundle dId subNoms subConsts none idx).getD .unknown
                  | _ => .unknown
              scalarRangeAtOffsetAux? T bundle fNk none fty (off - foff.bytes) size fuel'
            else none
          | none => none
      | .Array elem cnt =>
        match tySizeBytes? ptrBytes elem with
        | some esz =>
          if cnt > 0 && esz > 0 then
            let idx := off / esz
            let rem := off % esz
            if 0 ≤ off && idx < cnt && rem + size ≤ esz then
              let eNk := match nk with | .array e _ => e | _ => .unknown
              scalarRangeAtOffsetAux? T bundle eNk none elem rem size fuel'
            else none
          else none
        | none => none
      | .Enum vmap _ disc _ _ =>
        let adt? : Option PolyAdtDecl := match nk with
          | .adt dId _ _ => bundle.adts.find? (·.id == dId)
          | _ => none
        let reprCOverride? : Option (List (Int × Int)) := match adt? with
          | some adt =>
            match adt.kind with
            | .Enum vs =>
              match reprCEnumTagIntervals? ptrBytes adt ty (vs.map (·.2.1)) with
              | some (tOff, tSz, cIvs) =>
                if tOff == off && tSz == size then some cIvs else none
              | none => none
            | _ => none
          | none => none
        match reprCOverride? with
        | some ivs => some ivs
        | none =>
          let inhabVars? := vmap.entries.foldr (fun entry acc =>
            match acc, tyLayoutInhabited? entry.2.ty fuel' with
            | some rest, some true => some (entry :: rest)
            | some rest, some false => some rest
            | _, _ => none) (some [])
          match inhabVars? with
          | none => none
          | some inhabVars =>
            if inhabVars.isEmpty then
              match disc with
              | .Branch dOff dTy .Invalid _ =>
                if dOff.bytes == off && dTy.size.bytes == size then some [(0, 1)] else some []
              | _ => some []
            else if inhabVars.length == 1 && (disc matches .Known _) then
              match inhabVars with
              | [(liveDisc, v)] =>
                if v.tagger.entries.isEmpty then
                  let vFks? := (adtVariantFieldKeys? T bundle nk liveDisc).map Prod.snd
                  scalarRangeAtOffsetAux? T bundle .unknown vFks? v.ty off size fuel'
                else
                  match v.tagger.entries.find? fun (toff, (ity, _)) => toff.bytes == off && ity.size.bytes == size with
                  | some (_, (_, tv)) =>
                    let u := ((tv % modVal) + modVal) % modVal
                    some [(u, u + 1)]
                  | none =>
                    let vFks? := (adtVariantFieldKeys? T bundle nk liveDisc).map Prod.snd
                    scalarRangeAtOffsetAux? T bundle .unknown vFks? v.ty off size fuel'
              | _ => none
            else
              let evalBranchRange (dOff : Offset) (dTy : IntType) (fb : Discriminator)
                  (children : SpecMap (Int × Int) Discriminator) : Option (List (Int × Int)) :=
                if dOff.bytes == off && dTy.size.bytes == size then
                  let childIvs? := children.entries.foldlM (fun acc ((lo, hi), child) =>
                    match discTargetInhabited? vmap child fuel' with
                    | some true => some (acc ++ normSignedRange modVal lo hi)
                    | some false => some acc
                    | none => none) []
                  match childIvs? with
                  | none => none
                  | some childIvs =>
                    let orderedDiscs := match adt? with
                      | some adt => match adt.kind with | .Enum vs => vs.map (·.2.1) | _ => []
                      | none => []
                    let plainFn := fun t o s => scalarRangeAtOffsetAux? T bundle .unknown none t o s fuel'
                    let untaggedDisc? := untaggedDiscOfEnum? ptrBytes orderedDiscs vmap dOff dTy fb children plainFn
                    let reserved? := match untaggedDisc? with
                      | some ud =>
                        match vmap.get ud with
                        | some uvar =>
                          let uFks? := (adtVariantFieldKeys? T bundle nk ud).map Prod.snd
                          match scalarRangeAtOffsetAux? T bundle .unknown uFks? uvar.ty dOff.bytes dTy.size.bytes fuel' with
                          | some uWith =>
                            if !orderedDiscs.isEmpty then reserveNicheIntervals ptrBytes ty orderedDiscs ud uWith
                            else none
                          | none => none
                        | none => none
                      | none => none
                    match reserved? with
                    | some res => some res
                    | none =>
                      match fb with
                      | .Invalid => some (wrappingRangeIntervals modVal childIvs)
                      | .Known ud =>
                        match vmap.get ud with
                        | some uvar =>
                          match tyLayoutInhabited? uvar.ty fuel' with
                          | none => none
                          | some false => some (wrappingRangeIntervals modVal childIvs)
                          | some true =>
                            let uFks? := (adtVariantFieldKeys? T bundle nk ud).map Prod.snd
                            match scalarRangeAtOffsetAux? T bundle .unknown uFks? uvar.ty off size fuel' with
                            | some uIvs => some (wrappingRangeIntervals modVal (uIvs ++ childIvs))
                            | none => none
                        | none => some (wrappingRangeIntervals modVal childIvs)
                      | _ => none
                else none
              match inhabVars, disc with
              | [(liveDisc, v)], _ =>
                if !v.tagger.entries.isEmpty then
                  match v.tagger.entries.find? fun (toff, (ity, _)) => toff.bytes == off && ity.size.bytes == size with
                  | some (_, (_, tv)) =>
                    let u := ((tv % modVal) + modVal) % modVal
                    some [(u, u + 1)]
                  | none =>
                    let vFks? := (adtVariantFieldKeys? T bundle nk liveDisc).map Prod.snd
                    scalarRangeAtOffsetAux? T bundle .unknown vFks? v.ty off size fuel'
                else
                  match disc with
                  | .Branch dOff dTy fb children => evalBranchRange dOff dTy fb children
                  | _ => none
              | _, .Branch dOff dTy fb children => evalBranchRange dOff dTy fb children
              | _, _ => none
      | _ => none
termination_by structural fuel

private def tyMightPermitZeroInitAux? (T : Type) [Target T] (bundle : PolyBundle)
    (nk : NominalTyKey) (fieldKeys? : Option (List NominalTyKey)) (ty : Ty)
    (fuel : Nat := 64) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match tyLayoutInhabited? ty fuel with
    | none => none
    | some false => some false
    | some true =>
      let ptrBytes := (Target.ptrSize T).bytes
      match ty with
      | .Int _ | .Bool | .Union _ _ _ _ => some true
      | .Ptr pt =>
        match pt with
        | .Raw .None | .Raw .ElementCount => some true
        | .Raw (.VTablePointer _) | .Ref _ _ | .Box _ | .FnPtr | .VTablePtr _ => some false
      | .PatternedPrim inner pat =>
        let innerNk := match nk with | .pattern b _ => b | _ => .unknown
        match tyMightPermitZeroInitAux? T bundle innerNk none inner fuel' with
        | some false => some false
        | none => none
        | some true =>
          match pat with
          | .PatternedPtrNonNull => some false
          | .PatternedInt niches => some (!(niches.any fun (lo, hi) => lo ≤ 0 && 0 < hi))
      | .Array _ _ => some true
      | .Tuple fields _ unsized =>
        if unsized.isSome then none
        else
          (fields.zipIdx).foldl (fun acc ((_, fty), idx) =>
            match acc with
            | some false => some false
            | none => none
            | some true =>
              let fNk := match fieldKeys? with
                | some fks => fks.getD idx .unknown
                | none =>
                  match nk with
                  | .adt dId subNoms subConsts =>
                    (adtFieldNominalKey? T bundle dId subNoms subConsts none idx).getD .unknown
                  | _ => .unknown
              tyMightPermitZeroInitAux? T bundle fNk none fty fuel') (some true)
      | .Enum variants _ disc _ _ =>
        let adt? : Option PolyAdtDecl := match nk with
          | .adt dId _ _ => bundle.adts.find? (·.id == dId)
          | _ => none
        let reprCZero? : Option Bool := match adt? with
          | some adt =>
            match adt.kind with
            | .Enum vs =>
              (reprCEnumTagIntervals? ptrBytes adt ty (vs.map (·.2.1))).map fun (_, _, (ivs : List (Int × Int))) =>
                ivs.any fun (lo, hi) => lo == 0 && 0 < hi
            | _ => none
          | none => none
        match reprCZero? with
        | some b => some b
        | none =>
          let inhabVars? := variants.entries.foldr (fun entry acc =>
            match acc, tyLayoutInhabited? entry.2.ty fuel' with
            | some rest, some true => some (entry :: rest)
            | some rest, some false => some rest
            | _, _ => none) (some [])
          match inhabVars? with
          | none => none
          | some inhabVars =>
            if inhabVars.isEmpty then
              some false
            else if inhabVars.length == 1 && (disc matches .Known _) then
              match inhabVars with
              | [(liveDisc, v)] =>
                if v.tagger.entries.isEmpty then
                  let vFks? := (adtVariantFieldKeys? T bundle nk liveDisc).map Prod.snd
                  tyMightPermitZeroInitAux? T bundle .unknown vFks? v.ty fuel'
                else
                  some (v.tagger.entries.all fun (_, (_, tv)) => tv == 0)
              | _ => some false
            else
              let evalBranch (tagOff : Offset) (tagIntTy : IntType) (fb : Discriminator)
                  (children : SpecMap (Int × Int) Discriminator) : Option Bool :=
                let orderedDiscs := match adt? with
                  | some adt => match adt.kind with | .Enum vs => vs.map (·.2.1) | _ => []
                  | none => []
                let plainFn := fun t o s => scalarRangeAtOffsetAux? T bundle .unknown none t o s fuel'
                let untaggedDisc? := untaggedDiscOfEnum? ptrBytes orderedDiscs variants tagOff tagIntTy fb children plainFn
                let reservedPermitsZero? : Option Bool := match untaggedDisc? with
                  | some ud =>
                    match variants.get ud with
                    | some uvar =>
                      let uFks? := (adtVariantFieldKeys? T bundle nk ud).map Prod.snd
                      match scalarRangeAtOffsetAux? T bundle .unknown uFks? uvar.ty tagOff.bytes tagIntTy.size.bytes fuel' with
                      | some uWith =>
                        if !orderedDiscs.isEmpty then
                          (reserveNicheIntervals ptrBytes ty orderedDiscs ud uWith).map fun (ivs : List (Int × Int)) =>
                            ivs.any fun (lo, hi) => lo == 0 && 0 < hi
                        else none
                      | none => none
                    | none => none
                  | none => none
                match reservedPermitsZero? with
                | some b => some b
                | none =>
                  let explicitZeroInhab? : Option Bool :=
                    match children.entries.find? (fun ((lo, hi), _) => lo ≤ 0 && 0 < hi) with
                    | some (_, child) =>
                      match evalDiscZeroFuel? child fuel' with
                      | none => none
                      | some none => some false
                      | some (some d) =>
                        match variants.get d with
                        | some v => tyLayoutInhabited? v.ty fuel'
                        | none => some false
                    | none => some false
                  match explicitZeroInhab? with
                  | none => none
                  | some true => some true
                  | some false =>
                    let bits := 8 * tagIntTy.size.bytes.toNat
                    if bits == 0 || bits > 128 then some true
                    else
                      let modVal : Int := (2 : Int) ^ bits
                      let childIvs? := children.entries.foldlM (fun acc ((lo, hi), child) =>
                        match discTargetInhabited? variants child fuel' with
                        | some true => some (acc ++ normSignedRange modVal lo hi)
                        | some false => some acc
                        | none => none) []
                      match childIvs? with
                      | none => none
                      | some childIvs =>
                        match fb with
                        | .Invalid => some (wrappingRangeIntervalsPermitsZero tagIntTy childIvs)
                        | .Known untaggedDisc =>
                          match variants.get untaggedDisc with
                          | some uvar =>
                            match tyLayoutInhabited? uvar.ty fuel' with
                            | none => none
                            | some false => some (wrappingRangeIntervalsPermitsZero tagIntTy childIvs)
                            | some true =>
                              let uFks? := (adtVariantFieldKeys? T bundle nk untaggedDisc).map Prod.snd
                              match scalarRangeAtOffsetAux? T bundle .unknown uFks? uvar.ty tagOff.bytes tagIntTy.size.bytes fuel' with
                              | some uIvs => some (wrappingRangeIntervalsPermitsZero tagIntTy (uIvs ++ childIvs))
                              | none => some true
                          | none => some (wrappingRangeIntervalsPermitsZero tagIntTy childIvs)
                        | _ => some true
              let evalZeroDisc : Option Bool :=
                match evalDiscZeroFuel? disc fuel' with
                | none => none
                | some none => some false
                | some (some d) =>
                  match variants.get d with
                  | some v => tyLayoutInhabited? v.ty fuel'
                  | none => some false
              match inhabVars, disc with
              | [(_, v)], _ =>
                if !v.tagger.entries.isEmpty then
                  some (v.tagger.entries.all fun (_, (_, tv)) => tv == 0)
                else
                  match disc with
                  | .Branch tagOff tagIntTy fb children => evalBranch tagOff tagIntTy fb children
                  | _ => evalZeroDisc
              | _, .Branch tagOff tagIntTy fb children => evalBranch tagOff tagIntTy fb children
              | _, _ => evalZeroDisc
      | .Slice _ | .TraitObject _ => none
termination_by structural fuel

def tyMightPermitZeroInit? (T : Type) [Target T] (bundle : PolyBundle)
    (nk : NominalTyKey) (ty : Ty) (fuel : Nat := 64) : Option Bool :=
  tyMightPermitZeroInitAux? T bundle nk none ty fuel

def instantiateSpecialOp? (T : Type) [Target T] (bundle : PolyBundle) (pfun : PolyFunction)
    (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String) (st : MonoState) :
    Except String (Function × MonoState) := do
  checkUnsupportedSpecialOp? pfun sop
  let argLocs := pfun.args.map (fun l => ⟨mkName l⟩)
  let argTys ← argLocs.mapM fun loc =>
    match localsMap.get loc with
    | some ty => pure ty
    | none => throw s!"missing arg local in specialOp {sop}"
  let retLoc : LocalName := ⟨mkName pfun.ret⟩
  let some retTy := localsMap.get retLoc
    | throw s!"missing ret local in specialOp {sop}"
  let bb0 : BbName := ⟨mkName 0⟩
  let bb1 : BbName := ⟨mkName 1⟩
  let (localsMap, curBbName, valStmts, preBlks) :=
    buildSpecialOpEntryValidates T bundle pfun key localsMap argLocs argTys bb0 st
  let mkFn := fun (lmap : SpecMap LocalName Ty) (blks : SpecMap BbName BasicBlock) => ({
    locals := lmap
    args := argLocs
    ret := retLoc
    calling_convention := pfun.callingConvention
    blocks := blks
    start := bb0
    implicit_writes := pfun.implicitWrites
  } : Function)
  if sop == "is_val_statically_known" then
    let curSt := addWarning st "core::intrinsics::is_val_statically_known lowered deterministically to false (may miss UB on the true branch)"
    let blks := (preBlks.insert curBbName {
      statements := valStmts ++ [.Assign (.Local retLoc) (.Constant (.Bool false) .Bool)]
      terminator := .Return
      kind := .Regular
    }).2
    return (mkFn localsMap blks, curSt)
  if sop.startsWith "std::thread::spawn:" then
    let suffix := (sop.drop "std::thread::spawn:".length).toString
    let parts := suffix.splitOn ":"
    let some fnOnceIdx := (parts[0]?).bind String.toNat?
      | throw s!"std::thread::spawn: malformed specialOp `{sop}`"
    let some fArg := key.env.tyArgs[0]?
      | throw "std::thread::spawn: missing closure type arg F"
    let some tArg := key.env.tyArgs[1]?
      | throw "std::thread::spawn: missing return type arg T"
    if fArg.isPointeeOnly || tArg.isPointeeOnly then
      throw "std::thread::spawn: pointeeOnly type arg is not supported"
    let fTy := fArg.ty
    let tTy := tArg.ty
    let some fLoc := argLocs[0]?
      | throw "std::thread::spawn: missing arg 0"
    let ptrSize := Target.ptrSize T
    let ptrBytes := ptrSize.bytes.toNat
    let usizeIntTy : IntType := { signed := .Unsigned, size := ptrSize }
    let u8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let alignUp (n al : Nat) : Nat := if al == 0 then n else ((n + al - 1) / al) * al
    let some (.Sized fSz fAl) := fTy.layout? T
      | throw "std::thread::spawn: closure type F must be Sized"
    let some (.Sized tSz tAl) := tTy.layout? T
      | throw "std::thread::spawn: result type T must be Sized"
    let some (.Sized jhSz jhAl) := retTy.layout? T
      | throw "std::thread::spawn: JoinHandle<T> return type must be Sized"
    if jhSz.bytes.toNat < 2 * ptrBytes || jhAl.bytes.toNat < ptrBytes then
      throw s!"std::thread::spawn: JoinHandle<T> layout too small ({jhSz.bytes}/{jhAl.bytes})"
    let ptrOffNat := alignUp fSz.bytes.toNat ptrBytes
    let argAlNat := max fAl.bytes.toNat ptrBytes
    let argSzNat := alignUp (ptrOffNat + ptrBytes) argAlNat
    if !Target.validSize T ⟨argSzNat⟩ then
      throw s!"std::thread::spawn: argPkt size {argSzNat} exceeds target max"
    let some argAl := Align.fromBytes argAlNat
      | throw s!"std::thread::spawn: invalid argPkt align {argAlNat}"
    let argPktTy : Ty := .Tuple [
      (Size.ZERO, fTy),
      (⟨ptrOffNat⟩, rawPtrTy)
    ] { «end» := ⟨argSzNat⟩, align := argAl, packed_align := none } none
    let resAlNat := max ptrBytes tAl.bytes.toNat
    let resSzNat := alignUp (max ptrBytes (max 1 tSz.bytes.toNat)) resAlNat
    if !Target.validSize T ⟨resSzNat⟩ then
      throw s!"std::thread::spawn: resPkt size {resSzNat} exceeds target max"
    let nonNullRawPtrTy : Ty := .PatternedPrim rawPtrTy .PatternedPtrNonNull
    let padLenNat ← match retTy with
      | .Tuple [(_, f0Ty), (_, f1Ty), (_, .Array elemTy padLen)] _ none =>
        if f0Ty != nonNullRawPtrTy || f1Ty != .Int usizeIntTy || elemTy != .Int u8IntTy || padLen < 0 then
          throw s!"std::thread::spawn: unexpected JoinHandle<T> carrier fields {repr retTy}"
        else
          pure padLen.toNat
      | _ =>
        throw s!"std::thread::spawn: expected 3-field Tuple JoinHandle<T> carrier, got {repr retTy}"
    let padArrTy : Ty := .Array (.Int u8IntTy) (Int.ofNat padLenNat)
    let some fnOnceRef := key.env.traitArgs[fnOnceIdx]?
      | throw s!"std::thread::spawn: missing FnOnce trait arg #{fnOnceIdx}"
    let (callOnceKey, callOncePfun) ← match fnOnceRef with
      | .Impl implId implTys implConsts implTrs =>
        let timpl ← findTraitImpl? bundle implId
        let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == 0)
          | throw s!"std::thread::spawn: FnOnce TraitImpl `{timpl.name}` missing method #0 (call_once)"
        let combinedEnv : MonoEnv := {
          tyArgs := implTys
          constArgs := implConsts
          traitArgs := implTrs
        }
        let fTys ← methodFun.typeArgs.mapM (resolvePoly? T bundle combinedEnv · true)
        let fConsts ← methodFun.constArgs.mapM (resolveConstInt? T bundle combinedEnv)
        let fTrs ← methodFun.traitRefs.mapM (resolveTraitRef? T bundle combinedEnv)
        let cKey : MonoKey := {
          funId := methodFun.funId
          env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs }
        }
        let cPfun ← findFun? bundle methodFun.funId
        pure (cKey, cPfun)
      | other =>
        throw s!"std::thread::spawn: unsupported FnOnce TraitRef {repr other}"
    let (callOnceFnName, st1) := internInst st callOnceKey
    let trampName : FnName := ⟨mkName st1.nextFnId⟩
    let tLRet : LocalName := ⟨mkName 0⟩
    let tLData : LocalName := ⟨mkName 1⟩
    let tLF : LocalName := ⟨mkName 2⟩
    let tLResPtr : LocalName := ⟨mkName 3⟩
    let tLRes : LocalName := ⟨mkName 4⟩
    let tLDeallocRet : LocalName := ⟨mkName 5⟩
    let tLocals : SpecMap LocalName Ty :=
      ((((((SpecMap.empty.insert tLRet unitTy).2.insert tLData rawPtrTy).2.insert tLF fTy).2.insert tLResPtr rawPtrTy).2.insert tLRes tTy).2.insert tLDeallocRet unitTy).2
    let tBb0 : BbName := ⟨mkName 0⟩
    let tBb1 : BbName := ⟨mkName 1⟩
    let tBb2 : BbName := ⟨mkName 2⟩
    let callOnceArgs : List ArgumentExpr :=
      if callOncePfun.args.length == 2 then
        [.ByValue (.Load (.Local tLF)), .ByValue (.Tuple [] unitTy)]
      else
        [.ByValue (.Load (.Local tLF))]
    let tBlks : SpecMap BbName BasicBlock :=
      (((SpecMap.empty.insert tBb0 {
        statements := [
          .StorageLive tLF,
          .StorageLive tLResPtr,
          .Assign (.Local tLF) (.Load (.Field (.Deref (.Load (.Local tLData)) argPktTy) 0)),
          .Assign (.Local tLResPtr) (.Load (.Field (.Deref (.Load (.Local tLData)) argPktTy) 1)),
          .StorageLive tLDeallocRet
        ]
        terminator := .Intrinsic .Deallocate [
          .Load (.Local tLData),
          .Constant (.Int (Int.ofNat argSzNat)) (.Int usizeIntTy),
          .Constant (.Int (Int.ofNat argAlNat)) (.Int usizeIntTy)
        ] (.Local tLDeallocRet) (some tBb1)
        kind := .Regular
      }).2.insert tBb1 {
        statements := [.StorageDead tLDeallocRet, .StorageLive tLRes]
        terminator := .Call (.Constant (.FnPointer callOnceFnName) (.Ptr .FnPtr))
          callOncePfun.callingConvention callOnceArgs (.Local tLRes) (some tBb2) none
        kind := .Regular
      }).2.insert tBb2 {
        statements := [
          .Assign (.Deref (.Load (.Local tLResPtr)) tTy) (.Load (.Local tLRes)),
          .StorageDead tLRes,
          .StorageDead tLResPtr,
          .StorageDead tLF,
          .Assign (.Local tLRet) (.Tuple [] unitTy)
        ]
        terminator := .Return
        kind := .Regular
      }).2
    let trampFn : Function := {
      locals := tLocals
      args := [tLData]
      ret := tLRet
      calling_convention := .C
      blocks := tBlks
      start := tBb0
      implicit_writes := false
    }
    let st2 : MonoState := {
      st1 with
      nextFnId := st1.nextFnId + 1
      functions := (st1.functions.insert trampName trampFn).2
    }
    let baseLocId := 100 + pfun.locals.foldl (fun m p => max m p.1) (pfun.args.foldl max pfun.ret)
    let lArgPtr : LocalName := ⟨mkName baseLocId⟩
    let lResPtr : LocalName := ⟨mkName (baseLocId + 1)⟩
    let lTid : LocalName := ⟨mkName (baseLocId + 2)⟩
    let lmap' := (((localsMap.insert lArgPtr rawPtrTy).2.insert lResPtr rawPtrTy).2.insert lTid (.Int usizeIntTy)).2
    let bbAllocRes : BbName := ⟨mkName 1000⟩
    let bbSpawn : BbName := ⟨mkName 1001⟩
    let bbDone : BbName := ⟨mkName 1002⟩
    let padVal := ValueExpr.Tuple (List.replicate padLenNat (.Constant (.Int 0) (.Int u8IntTy))) padArrTy
    let retVal := ValueExpr.Tuple [
      .UnOp (.Cast (.Transmute nonNullRawPtrTy)) (.Load (.Local lResPtr)),
      .Load (.Local lTid),
      padVal
    ] retTy
    let blks :=
      ((((preBlks.insert curBbName {
        statements := valStmts ++ [.StorageLive lArgPtr]
        terminator := .Intrinsic .Allocate [
          .Constant (.Int (Int.ofNat argSzNat)) (.Int usizeIntTy),
          .Constant (.Int (Int.ofNat argAlNat)) (.Int usizeIntTy)
        ] (.Local lArgPtr) (some bbAllocRes)
        kind := .Regular
      }).2.insert bbAllocRes {
        statements := [.StorageLive lResPtr]
        terminator := .Intrinsic .Allocate [
          .Constant (.Int (Int.ofNat resSzNat)) (.Int usizeIntTy),
          .Constant (.Int (Int.ofNat resAlNat)) (.Int usizeIntTy)
        ] (.Local lResPtr) (some bbSpawn)
        kind := .Regular
      }).2.insert bbSpawn {
        statements := [
          .Assign (.Deref (.Load (.Local lArgPtr)) argPktTy) (.Tuple [.Load (.Local fLoc), .Load (.Local lResPtr)] argPktTy),
          .StorageLive lTid
        ]
        terminator := .Intrinsic .Spawn [
          .Constant (.FnPointer trampName) (.Ptr .FnPtr),
          .Load (.Local lArgPtr)
        ] (.Local lTid) (some bbDone)
        kind := .Regular
      }).2.insert bbDone {
        statements := [
          .Assign (.Local retLoc) retVal,
          .StorageDead lTid,
          .StorageDead lResPtr,
          .StorageDead lArgPtr
        ]
        terminator := .Return
        kind := .Regular
      }).2
    return (mkFn lmap' blks, st2)
  if sop == "std::thread::join" then
    let some tArg := key.env.tyArgs[0]?
      | throw "std::thread::join: missing return type arg T"
    if tArg.isPointeeOnly then
      throw "std::thread::join: pointeeOnly type arg is not supported"
    let tTy := tArg.ty
    let some jhLoc := argLocs[0]?
      | throw "std::thread::join: missing arg 0"
    let some jhTy := argTys[0]?
      | throw "std::thread::join: missing arg 0 type"
    let ptrSize := Target.ptrSize T
    let ptrBytes := ptrSize.bytes.toNat
    let usizeIntTy : IntType := { signed := .Unsigned, size := ptrSize }
    let u8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let alignUp (n al : Nat) : Nat := if al == 0 then n else ((n + al - 1) / al) * al
    let some (.Sized tSz tAl) := tTy.layout? T
      | throw "std::thread::join: result type T must be Sized"
    let some (.Sized jhSz jhAl) := jhTy.layout? T
      | throw "std::thread::join: JoinHandle<T> must be Sized"
    if jhSz.bytes.toNat < 2 * ptrBytes || jhAl.bytes.toNat < ptrBytes then
      throw s!"std::thread::join: JoinHandle<T> layout too small ({jhSz.bytes}/{jhAl.bytes})"
    let resAlNat := max ptrBytes tAl.bytes.toNat
    let resSzNat := alignUp (max ptrBytes (max 1 tSz.bytes.toNat)) resAlNat
    if !Target.validSize T ⟨resSzNat⟩ then
      throw s!"std::thread::join: resPkt size {resSzNat} exceeds target max"
    let nonNullRawPtrTy : Ty := .PatternedPrim rawPtrTy .PatternedPtrNonNull
    match jhTy with
    | .Tuple [(_, f0Ty), (_, f1Ty), (_, .Array elemTy padLen)] _ none =>
      if f0Ty != nonNullRawPtrTy || f1Ty != .Int usizeIntTy || elemTy != .Int u8IntTy || padLen < 0 then
        throw s!"std::thread::join: unexpected JoinHandle<T> carrier fields {repr jhTy}"
    | _ =>
      throw s!"std::thread::join: expected 3-field Tuple JoinHandle<T> carrier, got {repr jhTy}"
    let .Enum variants _ _ _ _ := retTy
      | throw s!"std::thread::join: expected Result Enum return type, got {repr retTy}"
    let some okVar := variants.get 0
      | throw "std::thread::join: Result Enum missing Ok variant (discriminant 0)"
    let baseLocId := 100 + pfun.locals.foldl (fun m p => max m p.1) (pfun.args.foldl max pfun.ret)
    let lTid : LocalName := ⟨mkName (baseLocId + 1)⟩
    let lResPtr : LocalName := ⟨mkName (baseLocId + 2)⟩
    let lJoinRet : LocalName := ⟨mkName (baseLocId + 3)⟩
    let lRes : LocalName := ⟨mkName (baseLocId + 4)⟩
    let lDeallocRet : LocalName := ⟨mkName (baseLocId + 5)⟩
    let lmap' :=
      (((((localsMap.insert lTid (.Int usizeIntTy)).2.insert lResPtr rawPtrTy).2.insert lJoinRet unitTy).2.insert lRes tTy).2.insert lDeallocRet unitTy).2
    let bbAfterJoin : BbName := ⟨mkName 1000⟩
    let bbRet : BbName := ⟨mkName 1001⟩
    let blks :=
      (((preBlks.insert curBbName {
        statements := valStmts ++ [
          .StorageLive lResPtr,
          .Assign (.Local lResPtr) (.UnOp (.Cast (.Transmute rawPtrTy)) (.Load (.Field (.Local jhLoc) 0))),
          .StorageLive lTid,
          .Assign (.Local lTid) (.Load (.Field (.Local jhLoc) 1)),
          .StorageLive lJoinRet
        ]
        terminator := .Intrinsic .Join [.Load (.Local lTid)] (.Local lJoinRet) (some bbAfterJoin)
        kind := .Regular
      }).2.insert bbAfterJoin {
        statements := [
          .StorageDead lJoinRet,
          .StorageDead lTid,
          .StorageLive lRes,
          .Assign (.Local lRes) (.Load (.Deref (.Load (.Local lResPtr)) tTy)),
          .StorageLive lDeallocRet
        ]
        terminator := .Intrinsic .Deallocate [
          .Load (.Local lResPtr),
          .Constant (.Int (Int.ofNat resSzNat)) (.Int usizeIntTy),
          .Constant (.Int (Int.ofNat resAlNat)) (.Int usizeIntTy)
        ] (.Local lDeallocRet) (some bbRet)
        kind := .Regular
      }).2.insert bbRet {
        statements := [
          .StorageDead lDeallocRet,
          .StorageDead lResPtr,
          .Assign (.Local retLoc) (.Variant 0 (.Tuple [.Load (.Local lRes)] okVar.ty) retTy),
          .StorageDead lRes
        ]
        terminator := .Return
        kind := .Regular
      }).2
    return (mkFn lmap' blks, st)
  if sop == "std::thread::join_handle_drop" then
    if retTy != unitTy then
      throw s!"std::thread::join_handle_drop: expected unit return type, got {repr retTy}"
    let blks := (preBlks.insert curBbName {
      statements := valStmts ++ [.Assign (.Local retLoc) (.Tuple [] unitTy)]
      terminator := .Return
      kind := .Regular
    }).2
    return (mkFn localsMap blks, st)
  if sop == "needs_drop" || sop.startsWith "needs_drop:" then
    let some tyArg := key.env.tyArgs.head?
      | throw "out-of-scope: unmodelled-intrinsic: core::mem::needs_drop missing type arg"
    let destructIdx? : Option Nat :=
      if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
    let needsDropVal ← match destructIdx?.bind fun dIdx => key.env.traitArgs[dIdx]? with
      | some dRef =>
        match destructRefNeedsDrop? T bundle dRef 32 with
        | .ok b => pure b
        | .error err =>
          match dRef with
          | .Builtin _ _ _ =>
            if !tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty then pure false
            else throw err
          | _ => throw err
      | none =>
        if !tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty then pure false
        else throw s!"out-of-scope: unmodelled-intrinsic: core::mem::needs_drop on non-primitive type {repr tyArg.ty}"
    let b0 : BasicBlock := {
      statements := valStmts ++ [.Assign (.Local retLoc) (.Constant (.Bool needsDropVal) .Bool)]
      terminator := .Return
      kind := .Regular
    }
    return (mkFn localsMap (preBlks.insert curBbName b0).2, st)
  match sop with
  | "assert_zero_valid" =>
    let some tyArg := key.env.tyArgs.head?
      | throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_zero_valid missing type arg"
    if tyArg.isPointeeOnly then
      throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_zero_valid on pointee-only type"
    let some zeroValid := tyMightPermitZeroInit? T bundle tyArg.nominalKey tyArg.ty
      | throw s!"out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_zero_valid on unsupported type {repr tyArg.ty}"
    let b0 : BasicBlock :=
      if zeroValid then
        { statements := valStmts ++ [.Assign (.Local retLoc) (.Tuple [] retTy)]
          terminator := .Return
          kind := .Regular }
      else
        { statements := valStmts
          terminator := .Intrinsic .Abort [] (.Local retLoc) none
          kind := .Regular }
    return (mkFn localsMap (preBlks.insert curBbName b0).2, st)
  | "assert_inhabited" =>
    let some tyArg := key.env.tyArgs.head?
      | throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_inhabited missing type arg"
    if tyArg.isPointeeOnly then
      throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_inhabited on pointee-only type"
    -- Follow rustc / minimize (`check_validity_requirement(Inhabited, ty)`):
    -- use layout-level `tyLayoutInhabited tyArg.ty` (no-op on `&Void`, `Struct(&Void)`,
    -- and `Box<Void>` so subsequent UB is preserved, while `!`, `(u32, !)`, and empty
    -- `PatternedPrim` abort, `R26-H4`).
    let inhabited := tyLayoutInhabited tyArg.ty
    let b0 : BasicBlock :=
      if inhabited then
        { statements := valStmts ++ [.Assign (.Local retLoc) (.Tuple [] retTy)]
          terminator := .Return
          kind := .Regular }
      else
        { statements := valStmts
          terminator := .Intrinsic .Abort [] (.Local retLoc) none
          kind := .Regular }
    return (mkFn localsMap (preBlks.insert curBbName b0).2, st)
  | "atomic:fence" =>
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(ord == 1 || ord == 2 || ord == 3 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_fence ordering {ord}"
    | _ => throw "out-of-scope: atomic-unsupported: unexpected const args in atomic_fence"
    let curSt := addWarning st "atomic_fence lowered to no-op (SC-DRF model)"
    let b0 : BasicBlock := {
      statements := valStmts ++ [.Assign (.Local retLoc) (.Tuple [] retTy)]
      terminator := .Return
      kind := .Regular
    }
    return (mkFn localsMap (preBlks.insert curBbName b0).2, curSt)
  | "atomic:load" =>
    let [ptrLoc] := argLocs | throw "expected 1 arg for atomic_load"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(ord == 0 || ord == 2 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_load ordering {ord}"
      if ord != 4 then isWeakOrd := true
    | [ord, vol] =>
      if !(ord == 0 || ord == 2 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_load ordering {ord}"
      if vol != 0 then
        throw "out-of-scope: volatile: volatile atomic_load"
      if ord != 4 then isWeakOrd := true
    | _ => throw "out-of-scope: atomic-unsupported: unexpected const args in atomic_load"
    if !isAtomicScalarOrThinPtrTy retTy then
      throw s!"out-of-scope: atomic-unsupported: unsupported atomic_load type {repr retTy}"
    checkAtomicSize? T retTy "atomic_load"
    let curSt := if isWeakOrd then
      addWarning st "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    else st
    let blks := ((preBlks.insert curBbName {
      statements := valStmts
      terminator := .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local retLoc) (some bb1)
      kind := .Regular
    }).2.insert bb1 { statements := [], terminator := .Return, kind := .Regular }).2
    return (mkFn localsMap blks, curSt)
  | "atomic:store" =>
    let [ptrLoc, valLoc] := argLocs | throw "expected 2 args for atomic_store"
    let [_, valTy] := argTys | throw "expected 2 arg types for atomic_store"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(ord == 0 || ord == 1 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_store ordering {ord}"
      if ord != 4 then isWeakOrd := true
    | [ord, vol] =>
      if !(ord == 0 || ord == 1 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_store ordering {ord}"
      if vol != 0 then
        throw "out-of-scope: volatile: volatile atomic_store"
      if ord != 4 then isWeakOrd := true
    | _ => throw "out-of-scope: atomic-unsupported: unexpected const args in atomic_store"
    if !isAtomicScalarOrThinPtrTy valTy then
      throw s!"out-of-scope: atomic-unsupported: unsupported atomic_store type {repr valTy}"
    checkAtomicSize? T valTy "atomic_store"
    let curSt := if isWeakOrd then
      addWarning st "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    else st
    let blks := ((preBlks.insert curBbName {
      statements := valStmts
      terminator := .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local retLoc) (some bb1)
      kind := .Regular
    }).2.insert bb1 { statements := [], terminator := .Return, kind := .Regular }).2
    return (mkFn localsMap blks, curSt)
  -- `R29-H2`: Route `atomic:xadd` / `atomic:xsub` through the SC-DRF CAS loop below instead of
  -- emitting `.Intrinsic (.AtomicFetchAndOp _)`, because unmodified upstream
  -- `tcb/MiniRustSpec/Lang/LangStep.lean:779-782` omits `int_ty.bringInBounds` and triggers an
  -- internal spec panic on wrapping overflow/underflow.
  | "atomic:xadd" | "atomic:xsub" | "atomic:xchg" | "atomic:or" | "atomic:and" | "atomic:xor"
  | "atomic:max" | "atomic:umax" | "atomic:min" | "atomic:umin" | "atomic:nand" =>
    let [ptrLoc, valLoc] := argLocs | throw s!"expected 2 args for {sop}"
    let [_, valTy] := argTys | throw s!"expected 2 arg types for {sop}"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(0 ≤ ord && ord ≤ 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid ordering {ord} in {sop}"
      if ord != 4 then isWeakOrd := true
    | _ => throw s!"out-of-scope: atomic-unsupported: unexpected const args in {sop}"
    match retTy with
    | .Ptr _ => throw s!"out-of-scope: atomic-ptr: pointer type in {sop}"
    | _ => pure ()
    let valIntTy ← match valTy with
      | .Int it =>
        checkAtomicSize? T valTy sop
        pure it
      | .Ptr _ => throw s!"out-of-scope: atomic-ptr: pointer type in {sop}"
      | _ => throw s!"out-of-scope: atomic-unsupported: non-integer type {repr valTy} in {sop}"
    if retTy != valTy then
      throw s!"out-of-scope: atomic-unsupported: mismatched return type {repr retTy} vs {repr valTy} in {sop}"
    let mut curSt := st
    if isWeakOrd then
      curSt := addWarning curSt "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    curSt := addWarning curSt s!"{sop} lowered to CAS loop (linearizable under SC-DRF; no lock-free progress guarantee)"
    let maxLid := pfun.locals.foldl (fun m p => max m p.1) 0
    let curLoc : LocalName := ⟨mkName (maxLid + 1)⟩
    let prevLoc : LocalName := ⟨mkName (maxLid + 2)⟩
    let nextLoc : LocalName := ⟨mkName (maxLid + 3)⟩
    let lmap := (((localsMap.insert curLoc valTy).2.insert prevLoc valTy).2.insert nextLoc valTy).2
    let bb2 : BbName := ⟨mkName 2⟩
    let bb3 : BbName := ⟨mkName 3⟩
    let bb4 : BbName := ⟨mkName 4⟩
    let eqU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy)))
      (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))
    let isMinMax := sop == "atomic:max" || sop == "atomic:umax" ||
                    sop == "atomic:min" || sop == "atomic:umin"
    let blks :=
      if isMinMax then
        let bb5 : BbName := ⟨mkName 5⟩
        let bb6 : BbName := ⟨mkName 6⟩
        let bb7 : BbName := ⟨mkName 7⟩
        let cmpIt : IntType := {
          signed := if sop == "atomic:umax" || sop == "atomic:umin" then .Unsigned else .Signed
          size := valIntTy.size
        }
        let curCmp : ValueExpr :=
          if valIntTy.signed == cmpIt.signed then .Load (.Local curLoc)
          else .UnOp (.Cast (.IntToInt cmpIt)) (.Load (.Local curLoc))
        let valCmp : ValueExpr :=
          if valIntTy.signed == cmpIt.signed then .Load (.Local valLoc)
          else .UnOp (.Cast (.IntToInt cmpIt)) (.Load (.Local valLoc))
        let cmpExpr : ValueExpr :=
          if sop == "atomic:max" || sop == "atomic:umax" then .BinOp (.Rel .Lt) curCmp valCmp
          else .BinOp (.Rel .Lt) valCmp curCmp
        let condU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy))) cmpExpr
        ((((((((preBlks.insert curBbName {
          statements := valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc]
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1)
          kind := .Regular
        }).2.insert bb1 {
          statements := []
          terminator := .Switch condU8 ((SpecMap.empty.insert 1 bb5).2) bb6
          kind := .Regular
        }).2.insert bb5 {
          statements := [.Assign (.Local nextLoc) (.Load (.Local valLoc))]
          terminator := .Goto bb7
          kind := .Regular
        }).2.insert bb6 {
          statements := [.Assign (.Local nextLoc) (.Load (.Local curLoc))]
          terminator := .Goto bb7
          kind := .Regular
        }).2.insert bb7 {
          statements := []
          terminator := .Intrinsic .AtomicCompareExchange
            [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)]
            (.Local prevLoc) (some bb2)
          kind := .Regular
        }).2.insert bb2 {
          statements := []
          terminator := .Switch eqU8 ((SpecMap.empty.insert 1 bb4).2) bb3
          kind := .Regular
        }).2.insert bb3 {
          statements := [.Assign (.Local curLoc) (.Load (.Local prevLoc))]
          terminator := .Goto bb1
          kind := .Regular
        }).2.insert bb4 {
          statements := [
            .Assign (.Local retLoc) (.Load (.Local prevLoc)),
            .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc
          ]
          terminator := .Return
          kind := .Regular
        }).2
      else
        let nextVal : ValueExpr := match sop with
          | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local curLoc)) (.Load (.Local valLoc))
          | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local curLoc)) (.Load (.Local valLoc))
          | "atomic:xchg" => .Load (.Local valLoc)
          | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local curLoc)) (.Load (.Local valLoc))
          | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local curLoc)) (.Load (.Local valLoc))
          | "atomic:nand" =>
            let uIt : IntType := { signed := .Unsigned, size := valIntTy.size }
            if valIntTy.signed == .Signed then
              let curU := ValueExpr.UnOp (.Cast (.IntToInt uIt)) (.Load (.Local curLoc))
              let valU := ValueExpr.UnOp (.Cast (.IntToInt uIt)) (.Load (.Local valLoc))
              .UnOp (.Cast (.IntToInt valIntTy))
                (.UnOp (.Int .BitNot) (.BinOp (.Int .BitAnd) curU valU))
            else
              .UnOp (.Int .BitNot) (.BinOp (.Int .BitAnd) (.Load (.Local curLoc)) (.Load (.Local valLoc)))
          | _ => .BinOp (.Int .BitXor) (.Load (.Local curLoc)) (.Load (.Local valLoc))
        (((((preBlks.insert curBbName {
          statements := valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc]
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1)
          kind := .Regular
        }).2.insert bb1 {
          statements := [.Assign (.Local nextLoc) nextVal]
          terminator := .Intrinsic .AtomicCompareExchange
            [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)]
            (.Local prevLoc) (some bb2)
          kind := .Regular
        }).2.insert bb2 {
          statements := []
          terminator := .Switch eqU8 ((SpecMap.empty.insert 1 bb4).2) bb3
          kind := .Regular
        }).2.insert bb3 {
          statements := [.Assign (.Local curLoc) (.Load (.Local prevLoc))]
          terminator := .Goto bb1
          kind := .Regular
        }).2.insert bb4 {
          statements := [
            .Assign (.Local retLoc) (.Load (.Local prevLoc)),
            .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc
          ]
          terminator := .Return
          kind := .Regular
        }).2
    return (mkFn lmap blks, curSt)
  | "atomic:cxchg" | "atomic:cxchgweak" =>
    let [ptrLoc, oldLoc, newLoc] := argLocs | throw s!"expected 3 args for {sop}"
    let [_, valTy, _] := argTys | throw s!"expected 3 arg types for {sop}"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [succ, fail] =>
      if !(0 ≤ succ && succ ≤ 4) || !(fail == 0 || fail == 2 || fail == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid ordering ({succ}, {fail}) in {sop}"
      if succ != 4 || fail != 4 then isWeakOrd := true
    | _ => throw s!"out-of-scope: atomic-unsupported: unexpected const args in {sop}"
    let mut curSt := st
    if isWeakOrd then
      curSt := addWarning curSt "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    if sop == "atomic:cxchgweak" then
      curSt := addWarning curSt "atomic_cxchgweak lowered to strong CAS (no spurious failure)"
    match valTy with
    | .Int _ => checkAtomicSize? T valTy sop
    | .Ptr _ => throw s!"out-of-scope: atomic-ptr: pointer type in {sop}"
    | _ => throw s!"out-of-scope: atomic-unsupported: non-integer type {repr valTy} in {sop}"
    let maxLid := pfun.locals.foldl (fun m p => max m p.1) 0
    let prevLoc : LocalName := ⟨mkName (maxLid + 1)⟩
    let lmap := (localsMap.insert prevLoc valTy).2
    let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local oldLoc))
    let tupElems := match retTy with
      | .Tuple [(_, .Bool), _] _ none => [okExpr, .Load (.Local prevLoc)]
      | _ => [.Load (.Local prevLoc), okExpr]
    let blks := ((preBlks.insert curBbName {
      statements := valStmts ++ [.StorageLive prevLoc]
      terminator := .Intrinsic .AtomicCompareExchange
        [.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)]
        (.Local prevLoc) (some bb1)
      kind := .Regular
    }).2.insert bb1 {
      statements := [
        .Assign (.Local retLoc) (.Tuple tupElems retTy),
        .StorageDead prevLoc
      ]
      terminator := .Return
      kind := .Regular
    }).2
    return (mkFn lmap blks, curSt)
  | _ => throw s!"out-of-scope: unmodelled-intrinsic: unsupported specialOp `{sop}`"

private def warnInexactOpaquesInPolyTy (bundle : PolyBundle) (id : PolyTyId)
    (st : MonoState) (fuel : Nat := 12) (visitedAdts : List Nat := []) : MonoState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    match getPolyTy? bundle id with
    | .error _ => st
    | .ok d =>
      match d with
      | .Ref _ pt | .RawPtr _ pt | .Array pt _ | .Slice pt | .PtrMetadata pt | .DynMetadata pt | .Pattern pt _ =>
        warnInexactOpaquesInPolyTy bundle pt st fuel' visitedAdts
      | .Box pt alloc? =>
        let st1 := warnInexactOpaquesInPolyTy bundle pt st fuel' visitedAdts
        match alloc? with
        | some a => warnInexactOpaquesInPolyTy bundle a st1 fuel' visitedAdts
        | none => st1
      | .Adt declId tArgs _ _ =>
        let st1 := match findAdt? bundle declId with
          | .ok adt =>
            let st0 :=
              if adt.kind == .Opaque && !adt.isUnsafeCell && !adt.isUnsafePinned &&
                  bundle.oracle.entries.any (fun e => e.declId == declId &&
                    (!e.markerTraitsExact || !e.isFreezeExact || !e.isUnpinExact || !e.isUnsafeUnpinExact)) then
                addWarning st s!"opaque type `{adt.name}` has unknown Freeze/Unpin marker traits: falling back to !Freeze, !Unpin, all-UnsafeCell (may miss Tree Borrows aliasing/protector UB; pass --extract-opaque-bodies / --extract-foreign-types)"
              else st
            if visitedAdts.contains declId then st0
            else
              let visited' := declId :: visitedAdts
              match adt.kind with
              | .Struct fs | .Union fs =>
                fs.foldl (fun acc fid => warnInexactOpaquesInPolyTy bundle fid acc fuel' visited') st0
              | .Enum vs =>
                vs.foldl (fun acc (_, _, fs) =>
                  fs.foldl (fun a fid => warnInexactOpaquesInPolyTy bundle fid a fuel' visited') acc) st0
              | .Alias inner =>
                warnInexactOpaquesInPolyTy bundle inner st0 fuel' visited'
              | .Opaque => st0
          | .error _ => st
        tArgs.foldl (fun acc t => warnInexactOpaquesInPolyTy bundle t acc fuel' visitedAdts) st1
      | _ => st
termination_by structural fuel

def ensureConstInitCache? (T : Type) [Target T] (pfun : PolyFunction) (key : MonoKey)
    (retTy : Ty) (st : MonoState) : Except String (GlobalName × GlobalName × GlobalName × MonoState) := do
  if !pfun.args.isEmpty then
    throw s!"const/promoted initializer `{pfun.name}` expects {pfun.args.length} arguments"
  let some (.Sized sz al) := retTy.layout? T
    | throw s!"const/promoted initializer `{pfun.name}` return type is not sized: {repr retTy}"
  match retTy with
  | .Ptr (.Ref .Mutable pi) =>
    match pi.layout with
    | .Sized psz _ =>
      if psz.bytes != 0 then
        throw s!"const/promoted initializer `{pfun.name}` returns non-ZST `&mut` reference (size {psz.bytes})"
    | _ => pure ()
  | _ => pure ()
  let (lockName, stLock) := ensureStaticInitLock st
  let cacheKey := (key.funId, key.env)
  match stLock.constInitCaches.find? (fun p => p.1 == cacheKey) with
  | some (_, retBufName, flagName) => return (retBufName, flagName, lockName, stLock)
  | none =>
    let retBufId := stLock.nextPromotedGlobalId
    let flagId := retBufId + 1
    let retBufName : GlobalName := ⟨mkName retBufId⟩
    let flagName : GlobalName := ⟨mkName flagId⟩
    let retBufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
    let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
    return (retBufName, flagName, lockName, { stLock with
      nextPromotedGlobalId := flagId + 1
      constInitCaches := (cacheKey, retBufName, flagName) :: stLock.constInitCaches
      promotedGlobals := (retBufName, retBufGlobal) :: (flagName, flagGlobal) :: stLock.promotedGlobals
    })

private def polyTyIdsInConst (c : PolyConst) (fuel : Nat := 32) : List PolyTyId :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match c with
    | .SizeOf ty | .AlignOf ty | .OffsetOf ty _ _ | .TypeId ty => [ty]
    | .FnPtr _ ts cs _ => ts ++ cs.flatMap (polyTyIdsInConst · fuel')
    | .TraitFnPtr _ _ ts cs _ selfTy? => ts ++ selfTy?.toList ++ cs.flatMap (polyTyIdsInConst · fuel')
    | .GlobalRef _ ts cs => ts ++ cs.flatMap (polyTyIdsInConst · fuel')
    | .VTablePtr _ _ ts cs _ => ts ++ cs.flatMap (polyTyIdsInConst · fuel')
    | _ => []
termination_by structural fuel

private def polyTyIdsInUnOp : PolyUnOp → List PolyTyId
  | .Cast (.Transmute ty) => [ty]
  | .Cast (.RawPtrCast src dest) => [src, dest]
  | .GetUserMetadata dest => [dest]
  | .ComputeSize ty | .ComputeAlign ty => [ty]
  | _ => []

private def polyTyIdsInBinOp : PolyBinOp → List PolyTyId
  | .ConstructWidePointer ptrTy _ => [ptrTy]
  | _ => []

private def polyTyIdsInCallee : PolyCallee → List PolyTyId
  | .Fun fref => fref.typeArgs ++ fref.constArgs.flatMap polyTyIdsInConst
  | .Trait _ _ tArgs cArgs _ selfTy? => tArgs ++ selfTy?.toList ++ cArgs.flatMap polyTyIdsInConst
  | .TraitConstInit _ _ | .StaticInitAddr _ => []

mutual
  private def polyTyIdsInPlace (p : PolyPlaceExpr) (fuel : Nat := 64) : List PolyTyId :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match p with
      | .Local _ => []
      | .Global _ tArgs cArgs => tArgs ++ cArgs.flatMap polyTyIdsInConst
      | .Deref op ty => ty :: polyTyIdsInVal op fuel'
      | .Field root _ | .Downcast root _ _ => polyTyIdsInPlace root fuel'
      | .Index root idx => polyTyIdsInPlace root fuel' ++ polyTyIdsInVal idx fuel'
  termination_by structural fuel

  private def polyTyIdsInVal (v : PolyValueExpr) (fuel : Nat := 64) : List PolyTyId :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match v with
      | .Constant c ty => ty :: polyTyIdsInConst c
      | .SizeOf ty | .AlignOf ty => [ty]
      | .Tuple elems ty => ty :: (elems.flatMap (polyTyIdsInVal · fuel'))
      | .Repeat val cnt ty => ty :: polyTyIdsInConst cnt ++ polyTyIdsInVal val fuel'
      | .Union _ e ty | .Variant _ _ e ty => ty :: polyTyIdsInVal e fuel'
      | .GetDiscriminant p ty? => ty?.toList ++ polyTyIdsInPlace p fuel'
      | .Load p => polyTyIdsInPlace p fuel'
      | .AddrOf p ty => ty :: polyTyIdsInPlace p fuel'
      | .UnOp op e => polyTyIdsInUnOp op ++ polyTyIdsInVal e fuel'
      | .BinOp op l r => polyTyIdsInBinOp op ++ polyTyIdsInVal l fuel' ++ polyTyIdsInVal r fuel'
  termination_by structural fuel
end

private def polyTyIdsInArg : PolyArgumentExpr → List PolyTyId
  | .ByValue v => polyTyIdsInVal v
  | .InPlace p => polyTyIdsInPlace p

private def polyTyIdsInStmt : PolyStatement → List PolyTyId
  | .Assign dst src => polyTyIdsInPlace dst ++ polyTyIdsInVal src
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p => polyTyIdsInPlace p
  | .StorageLive _ | .StorageDead _ => []

private def polyTyIdsInTerm : PolyTerminator → List PolyTyId
  | .Switch v _ _ => polyTyIdsInVal v
  | .Intrinsic _ args ret _ => (args.flatMap polyTyIdsInVal) ++ polyTyIdsInPlace ret
  | .Call callee _ args ret _ _ =>
    polyTyIdsInCallee callee ++ (args.flatMap polyTyIdsInArg) ++ polyTyIdsInPlace ret
  | .CallIndirect fnVal _ args ret _ _ =>
    polyTyIdsInVal fnVal ++ (args.flatMap polyTyIdsInArg) ++ polyTyIdsInPlace ret
  | .Drop p ty callee _ _ _ packedSub? _ =>
    ty :: (polyTyIdsInPlace p ++ polyTyIdsInCallee callee ++
      match packedSub? with | some (ps, _, _) => polyTyIdsInPlace ps | none => [])
  | .StartUnwind v _ => polyTyIdsInVal v
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => []

private def polyConstsInCallee : PolyCallee → List PolyConst
  | .Fun fref => fref.constArgs
  | .Trait _ _ _ cArgs _ _ => cArgs
  | .TraitConstInit _ _ | .StaticInitAddr _ => []

mutual
  private def polyConstsInPlace (p : PolyPlaceExpr) (fuel : Nat := 64) : List PolyConst :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match p with
      | .Local _ => []
      | .Global _ _ cArgs => cArgs
      | .Deref op _ => polyConstsInVal op fuel'
      | .Field root _ | .Downcast root _ _ => polyConstsInPlace root fuel'
      | .Index root idx => polyConstsInPlace root fuel' ++ polyConstsInVal idx fuel'
  termination_by structural fuel

  private def polyConstsInVal (v : PolyValueExpr) (fuel : Nat := 64) : List PolyConst :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match v with
      | .Constant c _ => [c]
      | .SizeOf _ | .AlignOf _ => []
      | .Tuple elems _ => elems.flatMap (polyConstsInVal · fuel')
      | .Repeat val cnt _ => cnt :: polyConstsInVal val fuel'
      | .Union _ e _ | .Variant _ _ e _ => polyConstsInVal e fuel'
      | .GetDiscriminant p _ | .Load p | .AddrOf p _ => polyConstsInPlace p fuel'
      | .UnOp _ e => polyConstsInVal e fuel'
      | .BinOp _ l r => polyConstsInVal l fuel' ++ polyConstsInVal r fuel'
  termination_by structural fuel
end

private def polyConstsInArg : PolyArgumentExpr → List PolyConst
  | .ByValue v => polyConstsInVal v
  | .InPlace p => polyConstsInPlace p

private def polyConstsInStmt : PolyStatement → List PolyConst
  | .Assign dst src => polyConstsInPlace dst ++ polyConstsInVal src
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p => polyConstsInPlace p
  | .StorageLive _ | .StorageDead _ => []

private def polyConstsInTerm : PolyTerminator → List PolyConst
  | .Switch v _ _ => polyConstsInVal v
  | .Intrinsic _ args ret _ => (args.flatMap polyConstsInVal) ++ polyConstsInPlace ret
  | .Call callee _ args ret _ _ =>
    polyConstsInCallee callee ++ (args.flatMap polyConstsInArg) ++ polyConstsInPlace ret
  | .CallIndirect fnVal _ args ret _ _ =>
    polyConstsInVal fnVal ++ (args.flatMap polyConstsInArg) ++ polyConstsInPlace ret
  | .Drop p _ callee _ _ _ packedSub? _ =>
    polyConstsInPlace p ++ polyConstsInCallee callee ++
      (match packedSub? with | some (ps, _, _) => polyConstsInPlace ps | none => [])
  | .StartUnwind v _ => polyConstsInVal v
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => []

mutual
  private def polyConstUsesRawMemTraitConst (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (c : PolyConst) (fuel : Nat := 32) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match c with
      | .TraitConst trId cid =>
        let directRawMem : Bool :=
          match resolveTraitRef? T bundle env trId fuel' with
          | .ok (.Impl implId iTys iConsts iTrs) =>
            let implEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
            match bundle.traitImpls.find? (·.id == implId) with
            | some timpl =>
              match timpl.consts.find? (·.1 == cid) with
              | some (_, gref) =>
                let grefUses :=
                  gref.typeArgs.any (polyTyUsesRawMemTraitConst T bundle implEnv · fuel') ||
                  gref.constArgs.any (polyConstUsesRawMemTraitConst T bundle implEnv · fuel') ||
                  gref.traitRefs.any (polyTraitRefUsesRawMemTraitConst T bundle implEnv · fuel')
                let globalUses :=
                  match bundle.globals.find? (·.id == gref.declId) with
                  | some g =>
                    (g.isTypeErasedRawMem && g.bytes.isSome) ||
                    polyTyUsesRawMemTraitConst T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty fuel'
                  | none => false
                grefUses || globalUses
              | none => false
            | none => false
          | _ => false
        directRawMem || polyTraitRefUsesRawMemTraitConst T bundle env trId fuel'
      | .SizeOf ty | .AlignOf ty | .OffsetOf ty _ _ | .TypeId ty =>
        polyTyUsesRawMemTraitConst T bundle env ty fuel'
      | .FnPtr _ ts cs trs =>
        ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
        cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel') ||
        trs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel')
      | .TraitFnPtr tr _ ts cs trs selfTy? =>
        polyTraitRefUsesRawMemTraitConst T bundle env tr fuel' ||
        ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
        cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel') ||
        trs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel') ||
        (selfTy?.map (polyTyUsesRawMemTraitConst T bundle env · fuel')).getD false
      | .GlobalRef _ ts cs =>
        ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
        cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel')
      | .VTablePtr _ _ ts cs trs =>
        ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
        cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel') ||
        trs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel')
      | .TraitVTablePtr tr _ =>
        polyTraitRefUsesRawMemTraitConst T bundle env tr fuel'
      | _ => false
  termination_by structural fuel

  def polyTyUsesRawMemTraitConst (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (tid : PolyTyId) (fuel : Nat := 32) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.polyTypes[tid]? with
      | none => false
      | some def_ =>
        match def_ with
        | .Array elem cnt =>
          polyTyUsesRawMemTraitConst T bundle env elem fuel' ||
          polyConstUsesRawMemTraitConst T bundle env cnt fuel'
        | .Adt declId ts cs trs =>
          let argsUse :=
            ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
            cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel') ||
            trs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel')
          let aliasUses :=
            match bundle.adts.find? (·.id == declId) with
            | some adt =>
              match adt.kind with
              | .Alias inner =>
                let rTys := ts.filterMap fun t => match resolvePoly? T bundle env t true fuel' with | .ok r => some r | .error _ => none
                let mConsts := cs.filterMap fun c => match resolveConstInt? T bundle env c fuel' with | .ok n => some n | .error _ => none
                let rTrs := trs.filterMap fun tr => match resolveTraitRef? T bundle env tr fuel' with | .ok r => some r | .error _ => none
                if rTys.length == ts.length && mConsts.length == cs.length && rTrs.length == trs.length then
                  let aliasEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }
                  polyTyUsesRawMemTraitConst T bundle aliasEnv inner fuel'
                else false
              | _ => false
            | none => false
          argsUse || aliasUses
        | .TraitType tr assocId ts cs trs =>
          let argsUse :=
            polyTraitRefUsesRawMemTraitConst T bundle env tr fuel' ||
            ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
            cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel') ||
            trs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel')
          let assocUses :=
            match resolveTraitRef? T bundle env tr fuel' with
            | .ok (.Impl implId iTys iConsts iTrs) =>
              match bundle.traitImpls.find? (·.id == implId) with
              | some timpl =>
                match timpl.types.find? (·.1 == assocId) with
                | some (_, assocPolyTy) =>
                  let gatTys := ts.filterMap fun t => match resolvePoly? T bundle env t true fuel' with | .ok r => some r | .error _ => none
                  let gatCs := cs.filterMap fun c => match resolveConstInt? T bundle env c fuel' with | .ok n => some n | .error _ => none
                  let gatTrs := trs.filterMap fun tr' => match resolveTraitRef? T bundle env tr' fuel' with | .ok r => some r | .error _ => none
                  let implEnv : MonoEnv := {
                    tyArgs := iTys ++ gatTys
                    constArgs := iConsts ++ gatCs
                    traitArgs := iTrs ++ gatTrs
                  }
                  polyTyUsesRawMemTraitConst T bundle implEnv assocPolyTy fuel'
                | none => false
              | none => false
            | _ => false
          argsUse || assocUses
        | .Ref _ pt | .RawPtr _ pt | .Slice pt | .Pattern pt _ | .PtrMetadata pt | .DynMetadata pt =>
          polyTyUsesRawMemTraitConst T bundle env pt fuel'
        | .Box pt alloc? =>
          polyTyUsesRawMemTraitConst T bundle env pt fuel' ||
          (alloc?.map (polyTyUsesRawMemTraitConst T bundle env · fuel')).getD false
        | .DynTrait _ assocs _ _ assocArgs _ _ _ =>
          assocs.any (fun a => (a.2.2.2.map (polyTyUsesRawMemTraitConst T bundle env · fuel')).getD false) ||
          assocArgs.any (fun oa => match oa with
            | some (ts, cs) =>
              ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
              cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel')
            | none => false)
        | _ => false
  termination_by structural fuel

  private def polyTraitRefUsesRawMemTraitConst (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (trId : TraitRefId) (fuel : Nat := 32) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.traitRefs[trId]? with
      | none => false
      | some def_ =>
        match def_ with
        | .TraitImpl _ _ ts cs trs =>
          ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
          cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel') ||
          trs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel')
        | .ParentClause base _ _ ts cs =>
          polyTraitRefUsesRawMemTraitConst T bundle env base fuel' ||
          ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
          cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel')
        | .ItemClause base _ _ _ ts cs trs tTs tCs =>
          polyTraitRefUsesRawMemTraitConst T bundle env base fuel' ||
          ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
          cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel') ||
          trs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel') ||
          tTs.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
          tCs.any (polyConstUsesRawMemTraitConst T bundle env · fuel')
        | .BuiltinOrAuto _ _ pTrs assocs selfTy? _ =>
          pTrs.any (polyTraitRefUsesRawMemTraitConst T bundle env · fuel') ||
          assocs.any (fun a => polyTyUsesRawMemTraitConst T bundle env a.2 fuel') ||
          (selfTy?.map (polyTyUsesRawMemTraitConst T bundle env · fuel')).getD false
        | .Dyn _ ts cs =>
          ts.any (polyTyUsesRawMemTraitConst T bundle env · fuel') ||
          cs.any (polyConstUsesRawMemTraitConst T bundle env · fuel')
        | _ => false
  termination_by structural fuel
end

def instantiatePolyFunction? (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st : MonoState) : Except String (Function × MonoState) := do
  -- `R33-H2` / `R35D-M1`: Reject reachable functions requiring `#[target_feature]` outside the
  -- verified target baseline (failing closed to `[]` on empty or unknown target triples) so
  -- calling unavailable CPU features never silently misses UB while dead/uncalled fast paths stay benign.
  if !pfun.targetFeatures.isEmpty then
    let baselineFeats : List String :=
      match bundle.targetTriple with
      | "x86_64-unknown-linux-gnu" | "x86_64-unknown-linux-musl" | "x86_64-unknown-linux-gnux32"
      | "x86_64-apple-darwin" | "x86_64-pc-windows-msvc" | "x86_64-pc-windows-gnu"
      | "x86_64-unknown-freebsd" | "x86_64-unknown-netbsd" | "x86_64-unknown-openbsd"
      | "x86_64-unknown-dragonfly" | "x86_64-unknown-illumos" | "x86_64-linux-android" =>
        ["fxsr", "sse", "sse2", "x87"]
      | "x86_64-unknown-trusty" =>
        ["sse", "sse2", "x87"]
      | "x86_64-unknown-none" | "x86_64-unknown-uefi" =>
        ["fxsr", "x87"]
      | "aarch64-unknown-linux-gnu" | "aarch64-unknown-linux-musl" | "aarch64-apple-darwin"
      | "aarch64-pc-windows-msvc" | "aarch64-pc-windows-gnullvm" | "aarch64-linux-android"
      | "aarch64-unknown-freebsd" | "aarch64-unknown-netbsd" | "aarch64-unknown-openbsd" =>
        ["neon"]
      | _ => []
    let unsupportedFeats := pfun.targetFeatures.filter fun f => !baselineFeats.contains f
    if !unsupportedFeats.isEmpty then
      throw s!"out-of-scope: target-feature: function `{pfun.name}` requires unavailable target feature(s): {String.intercalate ", " unsupportedFeats}"
  if let some sop := pfun.specialOp? then
    checkUnsupportedSpecialOp? pfun sop
  let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
  let localTrees := pfun.locals
  let mut cur := st
  for (lid, pty) in pfun.locals do
    let r ← resolvePoly? T bundle key.env pty
    localsMap := (localsMap.insert ⟨mkName lid⟩ r.ty).2
    cur := warnInexactOpaquesInPolyTy bundle pty cur
  if !cur.checkedRustcCompat then
    let usesRawMemTC :=
      pfun.locals.any (fun (_, pty) => polyTyUsesRawMemTraitConst T bundle key.env pty 32) ||
      pfun.blocks.any fun (_, blk) =>
        blk.statements.any (fun s =>
          (polyTyIdsInStmt s).any (polyTyUsesRawMemTraitConst T bundle key.env · 32) ||
          (polyConstsInStmt s).any (polyConstUsesRawMemTraitConst T bundle key.env · 32)) ||
        (polyTyIdsInTerm blk.terminator).any (polyTyUsesRawMemTraitConst T bundle key.env · 32) ||
        (polyConstsInTerm blk.terminator).any (polyConstUsesRawMemTraitConst T bundle key.env · 32)
    if usesRawMemTC then
      cur := { cur with checkedRustcCompat := true }
  if let some sop := pfun.specialOp? then
    return (← instantiateSpecialOp? T bundle pfun key localsMap sop cur)

  if pfun.constInitKind == .ConstOrPromoted then
    if let some g := bundle.globals.find? (fun g => g.initFun? == some pfun.id && g.isTypeErasedRawMem) then
      checkRustcLayoutsCompat? T bundle s!"CTFE-evaluated const `{g.name}` (#{g.id})"
      cur := { cur with checkedRustcCompat := true }

  -- Outer runtime entry for `ConstOrPromoted` initializers: lock-free fast path on `done == 2`;
  -- slow path acquires `STATIC_INIT_LOCK`, initializes any statics read by `C` in topological
  -- order, runs `C<true>` if `done_C == 0`, initializes any remaining statics referenced by `C`
  -- in topological order, publishes `done = 2` on all of them + `C`, and releases the lock.
  if pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit then
    let retLocal : LocalName := ⟨mkName pfun.ret⟩
    let some retTy := localsMap.get retLocal
      | throw s!"const/promoted initializer `{pfun.name}` missing return local #{pfun.ret}"
    let (retBufName, flagName, lockName, cur1) ← ensureConstInitCache? T pfun key retTy cur
    let graph ← analyzeStaticDepGraph? T bundle [(key.funId, key.env)] []
    let allReachGids := graph.staticInitFn.map Prod.fst
    let orderedAll ← topoSortStatics? graph allReachGids
    -- `preGids`: statics read by `C` (transitively) plus acyclic statics that do NOT depend on `C`
    -- (so `B` is written before `C` takes `&B`, preserving full Tree Borrows `Frozen` tags).
    -- `postGids`: statics that transitively call `C` (and statics depending on them), which run
    -- AFTER `C<true>` so `C <-> static` cycles observe `C`'s initialized `retBuf`.
    let rootReadGids := if 0 < graph.fnReadStatics.size then graph.fnReadStatics[0]! else []
    let rootAddrGids := if 0 < graph.fnAddrStatics.size then graph.fnAddrStatics[0]! else []
    let preReadSet : List Nat := Id.run do
      let mut closure := rootReadGids
      for _ in [0:orderedAll.length + 1] do
        let prevLen := closure.length
        for gid in closure do
          if let some (_, fnIdx) := graph.staticInitFn.find? (·.1 == gid) then
            closure := listUnionNat closure graph.fnReadStatics[fnIdx]!
        if closure.length == prevLen then break
      return closure
    -- Determine which functions in `graph.fns` transitively call `fnIdx == 0` (this `ConstOrPromoted`).
    let fnCallsRoot : Std.HashSet Nat := Id.run do
      let mut revAdj : Array (List Nat) := Array.replicate graph.fns.size []
      for fnIdx in [0:graph.fns.size] do
        if let some (_, fEnv, fPf) := graph.fns[fnIdx]? then
          for (_, blk) in fPf.blocks do
            let calleeOpt : Option PolyCallee := match blk.terminator with
              | .Call callee _ _ _ _ _ => some callee
              | .Drop _ _ callee _ _ _ _ _ => some callee
              | _ => none
            if let some callee := calleeOpt then
              if let .ok rc := resolveCalleeFull? T bundle fEnv callee then
                let keep := match blk.terminator with
                  | .Drop .. => (dropCalleeNeedsDrop? T bundle fEnv callee rc).toOption.getD true
                  | _ => true
                if keep then
                  if let .mono ck := rc then
                    if let some cIdx := graph.fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) then
                      revAdj := revAdj.set! cIdx (fnIdx :: revAdj[cIdx]!)
      let mut seen : Std.HashSet Nat := {}
      let mut q : List Nat := if graph.fns.size > 0 then revAdj[0]! else []
      for c in q do seen := seen.insert c
      for _ in [0:graph.fns.size + 1] do
        let cur :: rest := q | break
        q := rest
        for parent in revAdj[cur]! do
          if !seen.contains parent then
            seen := seen.insert parent
            q := parent :: q
      return seen
    let postSet : List Nat := Id.run do
      let mut ps : List Nat := orderedAll.filter fun gid =>
        if preReadSet.contains gid then false
        else match graph.staticInitFn.find? (·.1 == gid) with
          | some (_, fnIdx) => fnCallsRoot.contains fnIdx
          | none => false
      for _ in [0:orderedAll.length + 1] do
        let prevLen := ps.length
        for gid in orderedAll do
          if !ps.contains gid && !preReadSet.contains gid then
            if let some (_, fnIdx) := graph.staticInitFn.find? (·.1 == gid) then
              if graph.fnReadStatics[fnIdx]!.any (ps.contains ·) then
                ps := gid :: ps
        if ps.length == prevLen then break
      return ps
    let preGids := orderedAll.filter fun g => !postSet.contains g
    let postGids := orderedAll.filter (postSet.contains ·)
    let addrOfGid (gid : Nat) : List Nat :=
      match graph.staticInitFn.find? (·.1 == gid) with
      | some (_, fnIdx) => expandTransitiveAddrGids graph graph.fnAddrStatics[fnIdx]!
      | none => []
    let mut curSt := cur1
    let mut preEntries : List StaticInitEntry := []
    let mut preSpec : List (Nat × List Nat) := []
    for (sgid, idx) in preGids.zipIdx do
      let rem := preGids.drop idx ++ postGids
      let unwritten := sortNatsAsc (rem.filter (addrOfGid sgid |>.contains ·))
      let (e, curSt') ← ensureStaticInitEntry? T bundle sgid curSt unwritten
      preEntries := preEntries ++ [e]
      preSpec := preSpec ++ [(sgid, unwritten)]
      curSt := curSt'
    let mut postEntries : List StaticInitEntry := []
    let mut postSpec : List (Nat × List Nat) := []
    for (sgid, idx) in postGids.zipIdx do
      let rem := postGids.drop idx
      let unwritten := sortNatsAsc (rem.filter (addrOfGid sgid |>.contains ·))
      let (e, curSt') ← ensureStaticInitEntry? T bundle sgid curSt unwritten
      postEntries := postEntries ++ [e]
      postSpec := postSpec ++ [(sgid, unwritten)]
      curSt := curSt'
    let rootAddrTrans := expandTransitiveAddrGids graph rootAddrGids
    let innerCyclicGids := sortNatsAsc (postGids.filter (rootAddrTrans.contains ·))
    let innerKey : MonoKey := {
      key with
        inStaticInit := true
        cyclicGids := innerCyclicGids
        cyclicNoRetagArgs := []
    }
    let (innerFnName, cur2) := internInst curSt innerKey
    let cur2 := { cur2 with constOuterChains := (key, preSpec, postSpec, innerKey) :: cur2.constOuterChains }
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let flagTmpLoc : LocalName := ⟨mkName (pfun.ret + 1)⟩
    let unitTmpLoc : LocalName := ⟨mkName (pfun.ret + 2)⟩
    let wrapLocals : SpecMap LocalName Ty :=
      (((SpecMap.empty.insert retLocal retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
    let retBufPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
    let flagPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
    let lockPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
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
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 2 fastRetBb).2) ⟨mkName 2⟩
        kind := .Regular
      }),
      (⟨mkName 2⟩, {
        statements := []
        terminator := .Intrinsic .AtomicCompareExchange [lockPtrExpr, constU8 0, constU8 1]
          (.Local flagTmpLoc) (some ⟨mkName 3⟩)
        kind := .Regular
      }),
      (⟨mkName 3⟩, {
        statements := []
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 0 preStartBb).2) ⟨mkName 2⟩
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
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 0 constCallBb).2) postStartBb
        kind := .Regular
      }),
      (constCallBb, {
        statements := []
        terminator := .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr))
          pfun.callingConvention [] (.Local retLocal) (some postStartBb) none
        kind := .Regular
      })
    ]
    let wrapBlocks := (headerBlks ++ preBlks ++ postBlks ++ pubBlks).foldl
      (fun acc (k, v) => (acc.insert k v).2) SpecMap.empty
    return ({
      locals := wrapLocals
      args := []
      ret := retLocal
      calling_convention := pfun.callingConvention
      blocks := wrapBlocks
      start := ⟨mkName 0⟩
      implicit_writes := pfun.implicitWrites
    }, cur2)

  let effInStaticInit := key.inStaticInit || pfun.constInitKind != .None
  let mut promotedSubs : List (Nat × GlobalName × Ty) := []
  if pfun.constInitKind != .None then
    for (targetLoc, ptPolyId) in pfun.promotedLocals do
      let rPt ← resolvePoly? T bundle key.env ptPolyId
      let some (.Sized sz al) := rPt.ty.layout? T
        | throw s!"promoted local #{targetLoc} in `{pfun.name}` is not sized: {repr rPt.ty}"
      let bufId := cur.nextPromotedGlobalId
      let bufName : GlobalName := ⟨mkName bufId⟩
      let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
      cur := {
        cur with
          nextPromotedGlobalId := bufId + 1
          promotedGlobals := (bufName, bufGlobal) :: cur.promotedGlobals
      }
      promotedSubs := (targetLoc, bufName, rPt.ty) :: promotedSubs
    if !promotedSubs.isEmpty then
      cur := { cur with fnPromotedSubs := (key, promotedSubs) :: cur.fnPromotedSubs }

  -- `R8-H4`, `R92-H1`: Preserve ALL Tree Borrows `Validate` & safe `AddrOf` retags across `const fn`s,
  -- `ConstOrPromoted`, and acyclic statics. ONLY when this instantiation participates in a genuine
  -- cyclic static-reference SCC (`cyclicGids` or `cyclicNoRetagArgs` non-empty), compute field-sensitive,
  -- indirect-pointer-aware taint trees (`noRetagTrees`) and suppress retags only on unwritten
  -- cyclic-static back-edge pointers (emitting an explicit audit warning).
  let cyclicGraph? : Option StaticDepGraph ←
    if !key.cyclicGids.isEmpty || !key.cyclicNoRetagArgs.isEmpty then
      some <$> analyzeStaticDepGraph? T bundle [(key.funId, key.env)] []
    else
      pure none
  let mut noRetagTrees : Std.HashMap Nat CyclicTaintTree := {}
  let mut extraCyclicStoreGids : List Nat := []
  let localTysLookup : Nat → Option Ty := fun lid => localsMap.get ⟨mkName lid⟩
  if !key.cyclicGids.isEmpty || !key.cyclicNoRetagArgs.isEmpty then
    if let some gr := cyclicGraph? then
      for (gid, _) in gr.staticInitFn do
        if !key.cyclicGids.contains gid &&
            (staticTransitiveAddrGids gr gid).any (key.cyclicGids.contains ·) then
          extraCyclicStoreGids := listUnionNat extraCyclicStoreGids [gid]
    let outPtrTargets := computeLocalOutPtrTargets T bundle key.env localTysLookup pfun
    for (argLoc, idx) in pfun.args.zipIdx do
      match key.cyclicNoRetagArgTrees.find? (·.1 == idx) with
      | some (_, t) => noRetagTrees := joinTaintTreeMap noRetagTrees argLoc t
      | none =>
        if key.cyclicNoRetagArgs.contains idx then
          noRetagTrees := joinTaintTreeMap noRetagTrees argLoc .leaf
    let maxLocIter := 6 * (pfun.locals.length + pfun.args.length) + 16
    let mut locConv := false
    for _ in [0:maxLocIter] do
      let prevTrees := noRetagTrees
      let curCtx : CyclicEvalCtx := {
        noRetagTrees := noRetagTrees
        cyclicGids := key.cyclicGids
        extraCyclicStoreGids := extraCyclicStoreGids
        localTys := localTysLookup
      }
      for (_, blk) in pfun.blocks do
        for s in blk.statements do
          if let .Assign dest src := s then
            let srcTree := evalValueCyclic T bundle key.env curCtx src
            if srcTree != .clean then
              if let some (dloc, path) := monoPlaceLocalProjPath? T bundle key.env localTysLookup dest then
                noRetagTrees := joinTaintTreeMap noRetagTrees dloc (liftCyclicProjPath path srcTree)
              else if let some (ptrLoc, dpath) := monoPlaceDerefProjPath? T bundle key.env localTysLookup dest then
                for (tl, prefOpt) in outPtrTargets.getD ptrLoc [] do
                  let lifted := match prefOpt with
                    | some pref => liftCyclicProjPath (pref ++ dpath) srcTree
                    | none => .leaf
                  noRetagTrees := joinTaintTreeMap noRetagTrees tl lifted
        if let .Call callee _ args ret _ _ := blk.terminator then
          match resolveCalleeFull? T bundle key.env callee with
          | .ok (.staticInitAddr gid) =>
            if curCtx.isOrStoresCyclicGid gid then
              if let some (rloc, rpath) := monoPlaceLocalProjPath? T bundle key.env localTysLookup ret then
                noRetagTrees := joinTaintTreeMap noRetagTrees rloc (liftCyclicProjPath rpath .leaf)
              else if let some (ptrLoc, dpath) := monoPlaceDerefProjPath? T bundle key.env localTysLookup ret then
                for (tl, prefOpt) in outPtrTargets.getD ptrLoc [] do
                  let lifted := match prefOpt with
                    | some pref => liftCyclicProjPath (pref ++ dpath) .leaf
                    | none => .leaf
                  noRetagTrees := joinTaintTreeMap noRetagTrees tl lifted
          | .ok (.mono ck) =>
            let argTaintedAt (ci : Nat) : Bool :=
              match args[ci]? with
              | some a => evalArgCyclic T bundle key.env curCtx a != .clean
              | none => false
            let taintArgOutTargets (acc : Std.HashMap Nat CyclicTaintTree) (a : PolyArgumentExpr) :
                Std.HashMap Nat CyclicTaintTree :=
              let acc1 := match a with
                | .ByValue (.AddrOf p _) | .InPlace p =>
                  match monoPlaceLocalProjPath? T bundle key.env localTysLookup p with
                  | some (tloc, ppath) => joinTaintTreeMap acc tloc (liftCyclicProjPath ppath .leaf)
                  | none => acc
                | _ => acc
              (polyArgLocalIds a).foldl (fun acc2 lid =>
                (outPtrTargets.getD lid []).foldl (fun acc3 (tl, prefOpt) =>
                  let lifted := match prefOpt with
                    | some pref => liftCyclicProjPath pref .leaf
                    | none => .leaf
                  joinTaintTreeMap acc3 tl lifted) acc2) acc1
            match cyclicGraph?, (cyclicGraph?.bind fun gr => gr.fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env)) with
            | some gr, some cIdx =>
              let retFromCyclic :=
                gr.fnRetStatics[cIdx]!.any curCtx.isOrStoresCyclicGid ||
                (List.range args.length).any fun ci =>
                  argTaintedAt ci &&
                  let cs := gr.argSum.getD (cIdx, ci) {}
                  cs.retDir || cs.retLoad
              if retFromCyclic then
                if let some (rloc, rpath) := monoPlaceLocalProjPath? T bundle key.env localTysLookup ret then
                  noRetagTrees := joinTaintTreeMap noRetagTrees rloc (liftCyclicProjPath rpath .leaf)
                else if let some (ptrLoc, dpath) := monoPlaceDerefProjPath? T bundle key.env localTysLookup ret then
                  for (tl, prefOpt) in outPtrTargets.getD ptrLoc [] do
                    let lifted := match prefOpt with
                      | some pref => liftCyclicProjPath (pref ++ dpath) .leaf
                      | none => .leaf
                    noRetagTrees := joinTaintTreeMap noRetagTrees tl lifted
              for (a, outIdx) in args.zipIdx do
                let outFromCyclic :=
                  (gr.fnOutStatics[cIdx]!).any (fun (oi, gs) => oi == outIdx && gs.any curCtx.isOrStoresCyclicGid) ||
                  (List.range args.length).any fun ci =>
                    argTaintedAt ci &&
                    let cs := gr.argSum.getD (cIdx, ci) {}
                    cs.outDir.contains outIdx || cs.outLoad.contains outIdx
                if outFromCyclic then
                  noRetagTrees := taintArgOutTargets noRetagTrees a
            | _, _ =>
              if (List.range args.length).any argTaintedAt then
                if let some (rloc, rpath) := monoPlaceLocalProjPath? T bundle key.env localTysLookup ret then
                  noRetagTrees := joinTaintTreeMap noRetagTrees rloc (liftCyclicProjPath rpath .leaf)
                else if let some (ptrLoc, dpath) := monoPlaceDerefProjPath? T bundle key.env localTysLookup ret then
                  for (tl, prefOpt) in outPtrTargets.getD ptrLoc [] do
                    let lifted := match prefOpt with
                      | some pref => liftCyclicProjPath (pref ++ dpath) .leaf
                      | none => .leaf
                    noRetagTrees := joinTaintTreeMap noRetagTrees tl lifted
                noRetagTrees := args.foldl taintArgOutTargets noRetagTrees
          | _ => pure ()
      if taintTreeMapEq noRetagTrees prevTrees then
        locConv := true
        break
    if !locConv then
      throw s!"cyclic static retag taint analysis failed to converge in `{pfun.name}`"
    if !noRetagTrees.isEmpty then
      cur := addWarning cur s!"cyclic static reference initializer `{pfun.name}` skips Tree Borrows retag on unwritten cyclic-static back-edge pointer"
  let cyclicCtx : CyclicEvalCtx := {
    noRetagTrees := noRetagTrees
    cyclicGids := key.cyclicGids
    extraCyclicStoreGids := extraCyclicStoreGids
    localTys := localTysLookup
  }
  let noRetagLocals : Std.HashSet Nat := {}

  let maxArgRet := pfun.args.foldl max pfun.ret
  let mut nextLid := 1 + pfun.locals.foldl (fun m p => max m p.1) maxArgRet
  let mut nextBid := 1 + pfun.blocks.foldl (fun m p => max m p.1) pfun.start
  let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
  let mut cycLoopLocs : List LocalName := []
  for (bid, blk) in pfun.blocks do
    let mut curBbName : BbName := ⟨mkName bid⟩
    let mut mStmts : List Statement := []
    for s in blk.statements do
      if cyclicCtx.isActive then
        match s with
        | .StorageLive loc | .StorageDead loc =>
          if promotedSubs.any (·.1 == loc) then continue
        | .Validate p fnEntry =>
          let (pAddrCyc, pValTree) := evalPlaceCyclic T bundle key.env cyclicCtx p
          let effValTree : CyclicTaintTree := if pAddrCyc then .leaf else pValTree
          let discPlaces ← collectStmtNonEnumDiscPlaces? T bundle key.env s
          for dp in discPlaces do
            let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
            mStmts := mStmts ++ [.PlaceMention mDp]
            cur := stD
          let (mP, st') ← lowerPlace? T bundle key.env p cur promotedSubs noRetagLocals localTrees cyclicCtx
          cur := st'
          match placeExprTy? localsMap mP with
          | some mPTy =>
            let needLoops := tyLargeArrayDepth mPTy
            if needLoops > cycLoopLocs.length then
              let addN := needLoops - cycLoopLocs.length
              let usizeTy : Ty := .Int (IntType.usizeTy T)
              let newLocs : List LocalName := (List.range addN).map (fun i => ⟨mkName (nextLid + i)⟩)
              nextLid := nextLid + addN
              localsMap := newLocs.foldl (fun acc loc => (acc.insert loc usizeTy).2) localsMap
              cycLoopLocs := cycLoopLocs ++ newLocs
            let unwrittenBufs := lookupUnwrittenStaticBufs T bundle key.cyclicGids cur.staticInitData
            let (cb', cs', nb', bm') :=
              emitFilteredValidatesCFG T mP mPTy effValTree fnEntry blk.kind curBbName mStmts nextBid blocksMap (tyValidateDepth mPTy + 1) unwrittenBufs cycLoopLocs
            curBbName := cb'; mStmts := cs'; nextBid := nb'; blocksMap := bm'
          | none =>
            if effValTree == .clean || (match effValTree with | .indPtr _ => true | _ => false) then
              mStmts := mStmts ++ [.Validate mP fnEntry]
          continue
        | .Assign dest (.AddrOf target ptrTy) =>
          let mPtrTy ← resolvePolyTy? T bundle key.env ptrTy
          match mPtrTy with
          | .Ptr pt =>
            match pt.safePointee with
            | some pi =>
              if (evalPlaceCyclic T bundle key.env cyclicCtx target).1 then
                let discPlaces ← collectStmtNonEnumDiscPlaces? T bundle key.env s
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let (mDest, st1) ← lowerPlace? T bundle key.env dest cur promotedSubs noRetagLocals localTrees cyclicCtx
                let (mTarget, st2) ← lowerPlaceCore? T bundle key.env target st1 promotedSubs noRetagLocals true localTrees cyclicCtx
                cur := st2
                let isZstPointee : Bool := match pi.layout with
                  | .Sized sz _ => sz == Size.ZERO
                  | _ => false
                let unwrittenBufs := lookupUnwrittenStaticBufs T bundle key.cyclicGids cur.staticInitData
                if placeIsPureStackLocal mTarget || isZstPointee || unwrittenBufs.isEmpty then
                  mStmts := mStmts ++ [.Assign mDest (.AddrOf mTarget pt)]
                else
                  let rawAddr : ValueExpr := .AddrOf mTarget (.Raw pt.metaKind)
                  let thinPtr : ValueExpr := .UnOp .GetThinPointer rawAddr
                  let inAnyBufU8 : ValueExpr := buildInUnwrittenBufsU8 T thinPtr unwrittenBufs
                  let doRetagBb : BbName := ⟨mkName nextBid⟩
                  let skipRetagBb : BbName := ⟨mkName (nextBid + 1)⟩
                  let joinBb : BbName := ⟨mkName (nextBid + 2)⟩
                  blocksMap := (blocksMap.insert curBbName {
                    statements := mStmts
                    terminator := .Switch inAnyBufU8 ((SpecMap.empty.insert 0 doRetagBb).2) skipRetagBb
                    kind := blk.kind
                  }).2
                  blocksMap := (blocksMap.insert doRetagBb {
                    statements := [.Assign mDest (.AddrOf mTarget pt)]
                    terminator := .Goto joinBb
                    kind := blk.kind
                  }).2
                  blocksMap := (blocksMap.insert skipRetagBb {
                    statements := [.Assign mDest (.UnOp (.Cast (.Transmute (.Ptr pt))) rawAddr)]
                    terminator := .Goto joinBb
                    kind := blk.kind
                  }).2
                  curBbName := joinBb
                  mStmts := []
                  nextBid := nextBid + 3
                continue
              else pure ()
            | none => pure ()
          | _ => pure ()
        | _ => pure ()
      let skipStmt := match s with
        | .StorageLive loc | .StorageDead loc => promotedSubs.any (·.1 == loc)
        | .Validate p fnEntry =>
          !fnEntry && match p with
            | .Local lid =>
              match localsMap.get ⟨mkName lid⟩ with
              | some lty => !tyNeedsValidate lty
              | none => false
            | _ => false
        | _ => false
      if !skipStmt then
        let discPlaces ← collectStmtNonEnumDiscPlaces? T bundle key.env s
        for dp in discPlaces do
          let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
          mStmts := mStmts ++ [.PlaceMention mDp]
          cur := stD
        let (msList, st') ← match s with
          | .Assign dest (.BinOp (.IntWithOverflow iop) l r) => do
            let (mDest, st1) ← lowerPlace? T bundle key.env dest cur promotedSubs noRetagLocals localTrees cyclicCtx
            let (mLeft, st2) ← lowerValue? T bundle key.env l st1 promotedSubs noRetagLocals localTrees cyclicCtx
            let (mRight, st3) ← lowerValue? T bundle key.env r st2 promotedSubs noRetagLocals localTrees cyclicCtx
            let some destTy := placeExprTy? localsMap mDest
              | throw "IntWithOverflow destination has unknown type"
            let intTy? : Option IntType := match destTy with
              | .Tuple [(_, .Int it), (_, .Bool)] _ none => some it
              | .Tuple [(_, .Bool), (_, .Int it)] _ none => some it
              | _ => none
            let some intTy := intTy?
              | throw s!"IntWithOverflow destination expected (Int, Bool) tuple, got {repr destTy}"
            let some woTy := intTy.withOverflow? T
              | throw s!"IntWithOverflow invalid integer type {repr intTy}"
            if destTy == woTy then
              pure ([.Assign mDest (.BinOp (.IntWithOverflow iop) mLeft mRight)], st3)
            else
              let tmpLocId := nextLid
              nextLid := nextLid + 1
              let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
              localsMap := (localsMap.insert tmpLoc woTy).2
              let tupElems : List ValueExpr := match destTy with
                | .Tuple [(_, .Bool), (_, .Int _)] _ none =>
                  [.Load (.Field (.Local tmpLoc) 1), .Load (.Field (.Local tmpLoc) 0)]
                | _ =>
                  [.Load (.Field (.Local tmpLoc) 0), .Load (.Field (.Local tmpLoc) 1)]
              pure ([
                .StorageLive tmpLoc,
                .Assign (.Local tmpLoc) (.BinOp (.IntWithOverflow iop) mLeft mRight),
                .Assign mDest (.Tuple tupElems destTy),
                .StorageDead tmpLoc
              ], st3)
          | .Assign dest (.GetDiscriminant place (some ptId)) => do
            let mPt ← resolvePolyTy? T bundle key.env ptId
            match mPt with
            | .Enum _ enumDiscTy _ _ _ =>
              let (mDest, st1) ← lowerPlace? T bundle key.env dest cur promotedSubs noRetagLocals localTrees cyclicCtx
              match placeExprTy? localsMap mDest with
              | some (.Int destIt) =>
                if destIt != enumDiscTy then
                  let (mPlace, st2) ← lowerPlace? T bundle key.env place st1 promotedSubs noRetagLocals localTrees cyclicCtx
                  pure ([.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace))], st2)
                else
                  let (ms, st2) ← lowerStmt? T bundle key.env s cur promotedSubs noRetagLocals localTrees cyclicCtx
                  pure ([ms], st2)
              | _ =>
                let (ms, st2) ← lowerStmt? T bundle key.env s cur promotedSubs noRetagLocals localTrees cyclicCtx
                pure ([ms], st2)
            | _ =>
              let (mDest, st1) ← lowerPlace? T bundle key.env dest cur promotedSubs noRetagLocals localTrees cyclicCtx
              if placeExprTy? localsMap mDest == some unitTy then
                pure ([.Assign mDest (.Tuple [] unitTy)], st1)
              else
                let destIntTy := match placeExprTy? localsMap mDest with
                  | some (.Int it) => it
                  | _ => u8IntTy
                pure ([.Assign mDest (.Constant (.Int 0) (.Int destIntTy))], st1)
          | _ =>
            let (ms, st1) ← lowerStmt? T bundle key.env s cur promotedSubs noRetagLocals localTrees cyclicCtx
            pure ([ms], st1)
        mStmts := mStmts ++ msList
        cur := st'
    let mTerm : Terminator ← match blk.terminator with
      | .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads => do
        let resolvedCallee ← resolveCalleeFull? T bundle key.env callee
        let needsDrop ← dropCalleeNeedsDrop? T bundle key.env callee resolvedCallee
        let placeDeadStmts : List Statement :=
          (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
        if !needsDrop then
          let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env place
          for dp in discPlaces do
            let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
            mStmts := mStmts ++ [.PlaceMention mDp]
            cur := stD
          let (mPlace, st1) ← lowerPlaceCore? T bundle key.env place cur promotedSubs noRetagLocals true localTrees cyclicCtx
          cur := st1
          mStmts := mStmts ++ (.PlaceMention mPlace :: placeDeadStmts)
          pure (.Goto ⟨mkName nextBlock⟩)
        else
          let needStage : Bool ← match packAlign? with
            | some packN =>
              let r ← resolvePoly? T bundle key.env ty true
              match r.pointee.layout with
              | .Sized _ al => pure (al.bytes.toNat > packN)
              | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
            | none => pure false
          let retLocId := nextLid
          nextLid := nextLid + 1
          let retLoc : LocalName := ⟨mkName retLocId⟩
          localsMap := (localsMap.insert retLoc unitTy).2
          let afterBbId := nextBid
          nextBid := nextBid + 1
          let afterBb : BbName := ⟨mkName afterBbId⟩
          let (dropAddrCyc, dropValTree) : Bool × CyclicTaintTree :=
            if !cyclicCtx.isActive then (false, .clean)
            else
              let (ac1, vt1) := evalPlaceCyclic T bundle key.env cyclicCtx place
              match packedSub? with
              | some (base, fromIdx, count) =>
                let (ac2, vt2) := evalPlaceCyclic T bundle key.env cyclicCtx base
                let shiftedVt2 : CyclicTaintTree := match vt2 with
                  | .fields _ =>
                    let entries := (List.range count).filterMap fun i =>
                      let t := vt2.projectField (fromIdx + i)
                      if t == .clean then none else some (i, t)
                    if entries.isEmpty then .clean else .fields entries
                  | other => other
                (ac1 || ac2, CyclicTaintTree.join vt1 shiftedVt2)
              | none => (ac1, vt1)
          let (calleeCyclicArgs, calleeCyclicArgTrees) : List Nat × List (Nat × CyclicTaintTree) :=
            if !cyclicCtx.isActive then ([], [])
            else if dropAddrCyc then ([0], [(0, .leaf)])
            else if dropValTree != .clean then ([0], [(0, CyclicTaintTree.mkIndPtr dropValTree)])
            else ([], [])
          if needStage then
            let mTy ← resolvePolyTy? T bundle key.env ty
            let some (.Sized mSz _) := mTy.layout? T
              | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
            let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
            let u8Ty : Ty := .Int { signed := .Unsigned, size := Size.fromBytesConst 1 }
            let tmpLocId := nextLid
            nextLid := nextLid + 1
            let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
            localsMap := (localsMap.insert tmpLoc mTy).2
            let (stageLoadExpr, deinitStmts) : ValueExpr × List Statement ← match packedSub? with
              | some (base, fromIdx, count) =>
                let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env base
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let (mBase, st1) ← lowerPlace? T bundle key.env base cur promotedSubs noRetagLocals localTrees cyclicCtx
                cur := st1
                let usizeTy : Ty := .Int (IntType.usizeTy T)
                let elemPlaces := (List.range count).map fun i =>
                  PlaceExpr.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy)
                let elemLoads := elemPlaces.map ValueExpr.Load
                let elemDeinitStmts : List Statement :=
                  match mTy with
                  | .Array elemTy _ =>
                    match elemTy.layout? T with
                    | some (.Sized elemSz _) =>
                      let byteViewTy : Ty := .Array u8Ty elemSz.bytes
                      elemPlaces.map fun ep =>
                        Statement.Deinit (.Deref (.AddrOf ep (.Raw .None)) byteViewTy)
                    | _ => []
                  | _ => []
                pure (ValueExpr.Tuple elemLoads mTy, elemDeinitStmts)
              | none =>
                let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env place
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let (mPlace, st1) ← lowerPlace? T bundle key.env place cur promotedSubs noRetagLocals localTrees cyclicCtx
                cur := st1
                let byteViewTy : Ty := .Array u8Ty mSz.bytes
                let deinitStmt : Statement := .Deinit (.Deref (.AddrOf mPlace (.Raw .None)) byteViewTy)
                pure (ValueExpr.Load mPlace, [deinitStmt])
            mStmts := mStmts ++ [.StorageLive tmpLoc, .Assign (.Local tmpLoc) stageLoadExpr] ++ deinitStmts
            if cyclicCtx.isActive then
              let effDropTree : CyclicTaintTree := if dropAddrCyc then .leaf else dropValTree
              let needLoops := tyLargeArrayDepth mTy
              if needLoops > cycLoopLocs.length then
                let addN := needLoops - cycLoopLocs.length
                let usizeTy : Ty := .Int (IntType.usizeTy T)
                let newLocs : List LocalName := (List.range addN).map (fun i => ⟨mkName (nextLid + i)⟩)
                nextLid := nextLid + addN
                localsMap := newLocs.foldl (fun acc loc => (acc.insert loc usizeTy).2) localsMap
                cycLoopLocs := cycLoopLocs ++ newLocs
              let unwrittenBufs := lookupUnwrittenStaticBufs T bundle key.cyclicGids cur.staticInitData
              let (cb', cs', nb', bm') :=
                emitFilteredValidatesCFG T (.Local tmpLoc) mTy effDropTree false blk.kind curBbName mStmts nextBid blocksMap (tyValidateDepth mTy + 1) unwrittenBufs cycLoopLocs
              curBbName := cb'; mStmts := cs'; nextBid := nb'; blocksMap := bm'
            else
              if tyNeedsValidate mTy then
                mStmts := mStmts ++ [.Validate (.Local tmpLoc) false]
            mStmts := mStmts ++ [.StorageLive retLoc]
            let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
            blocksMap := (blocksMap.insert afterBb {
              statements := deadStmts
              terminator := .Goto ⟨mkName nextBlock⟩
              kind := blk.kind
            }).2
            let uwBb? ← match unwindBlock with
              | none => pure none
              | some u =>
                let uwBbId := nextBid
                nextBid := nextBid + 1
                let uwBb : BbName := ⟨mkName uwBbId⟩
                let uwKind : BbKind :=
                  match pfun.blocks.find? (·.1 == u) with
                  | some (_, ublk) => ublk.kind
                  | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                blocksMap := (blocksMap.insert uwBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName u⟩
                  kind := uwKind
                }).2
                pure (some uwBb)
            let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
              [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
              (some afterBb) uwBb? cur effInStaticInit calleeCyclicArgs key.cyclicGids cyclicGraph? calleeCyclicArgTrees
            cur := st2
            pure dropTerm
          else
            let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env place
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let mk ← resolveMetaKind? T bundle key.env ty
            let rawPtrTy : PtrType := .Raw mk
            let (mPlace, st1) ← lowerPlaceCore? T bundle key.env place cur promotedSubs noRetagLocals true localTrees cyclicCtx
            cur := st1
            mStmts := mStmts ++ [.StorageLive retLoc]
            let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
            blocksMap := (blocksMap.insert afterBb {
              statements := deadStmts
              terminator := .Goto ⟨mkName nextBlock⟩
              kind := blk.kind
            }).2
            let uwBb? ← match unwindBlock with
              | none => pure none
              | some u =>
                let uwBbId := nextBid
                nextBid := nextBid + 1
                let uwBb : BbName := ⟨mkName uwBbId⟩
                let uwKind : BbKind :=
                  match pfun.blocks.find? (·.1 == u) with
                  | some (_, ublk) => ublk.kind
                  | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                blocksMap := (blocksMap.insert uwBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName u⟩
                  kind := uwKind
                }).2
                pure (some uwBb)
            let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
              [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
              (some afterBb) uwBb? cur effInStaticInit calleeCyclicArgs key.cyclicGids cyclicGraph? calleeCyclicArgTrees
            cur := st2
            pure dropTerm
      | .Call callee _ args ret nextOpt _ => do
        let rc ← resolveCalleeFull? T bundle key.env callee
        match rc with
        | .noopDestruct =>
          match args with
          | [.ByValue (.AddrOf p _)] =>
            let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env p
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let (mP, st1) ← lowerPlaceCore? T bundle key.env p cur promotedSubs noRetagLocals true localTrees cyclicCtx
            cur := st1
            mStmts := mStmts ++ [.PlaceMention mP]
          | _ => pure ()
          let retDiscPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env ret
          for dp in retDiscPlaces do
            let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
            mStmts := mStmts ++ [.PlaceMention mDp]
            cur := stD
          let (mRet, stR) ← lowerPlace? T bundle key.env ret cur promotedSubs noRetagLocals localTrees cyclicCtx
          cur := stR
          if placeExprTy? localsMap mRet == some unitTy then
            mStmts := mStmts ++ [.Assign mRet (.Tuple [] unitTy)]
          pure (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
        | _ =>
          let discPlaces ← collectTermNonEnumDiscPlaces? T bundle key.env blk.terminator
          for dp in discPlaces do
            let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
            mStmts := mStmts ++ [.PlaceMention mDp]
            cur := stD
          let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur promotedSubs
            effInStaticInit noRetagLocals key.cyclicGids cyclicGraph? localTrees cyclicCtx
          cur := st''
          pure mt
      | _ => do
        let discPlaces ← collectTermNonEnumDiscPlaces? T bundle key.env blk.terminator
        for dp in discPlaces do
          let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees cyclicCtx
          mStmts := mStmts ++ [.PlaceMention mDp]
          cur := stD
        let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur promotedSubs
          effInStaticInit noRetagLocals key.cyclicGids cyclicGraph? localTrees cyclicCtx
        cur := st''
        pure mt
    blocksMap := (blocksMap.insert curBbName {
      statements := mStmts
      terminator := mTerm
      kind := blk.kind
    }).2
  let mut startBb : BbName := ⟨mkName pfun.start⟩

  -- Inner execution for `ConstOrPromoted`: caller already holds `STATIC_INIT_LOCK`.
  -- If `done == 0`, execute body, store `Local ret` into `retBuf`, and ONLY THEN mark `done = 1`
  -- so `done != 0` strictly implies `retBuf` has been initialized.
  if pfun.constInitKind == .ConstOrPromoted then
    let retLocal : LocalName := ⟨mkName pfun.ret⟩
    let some retTy := localsMap.get retLocal
      | throw s!"const/promoted initializer `{pfun.name}` missing return local #{pfun.ret}"
    let (retBufName, flagName, _, cur1) ← ensureConstInitCache? T pfun key retTy cur
    cur := cur1
    let flagTmpLoc : LocalName := ⟨mkName nextLid⟩
    let unitTmpLoc : LocalName := ⟨mkName (nextLid + 1)⟩
    nextLid := nextLid + 2
    let entryBb : BbName := ⟨mkName nextBid⟩
    let checkBb : BbName := ⟨mkName (nextBid + 1)⟩
    let goBb : BbName := ⟨mkName (nextBid + 2)⟩
    let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
    let doneRetBb : BbName := ⟨mkName (nextBid + 4)⟩
    let cachedBb : BbName := ⟨mkName (nextBid + 5)⟩
    nextBid := nextBid + 6
    localsMap := ((localsMap.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let retBufPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
    let flagPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
    let retBufPlace : PlaceExpr := .Deref retBufPtrExpr retTy
    let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
    let blocksRewritten := blocksMap.entries.foldl (fun acc (bn, b) =>
      let b' := match b.terminator with
        | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
        | _ => b
      (acc.insert bn b').2) SpecMap.empty
    let extraBlks : List (BbName × BasicBlock) := [
      (entryBb, {
        statements := [.StorageLive flagTmpLoc]
        terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some checkBb)
        kind := .Regular
      }),
      (checkBb, {
        statements := []
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 0 goBb).2) cachedBb
        kind := .Regular
      }),
      (goBb, {
        statements := [.StorageDead flagTmpLoc]
        terminator := .Goto ⟨mkName pfun.start⟩
        kind := .Regular
      }),
      (storeRetBb, {
        statements := [.Assign retBufPlace (.Load (.Local retLocal)), .StorageLive unitTmpLoc]
        terminator := .Intrinsic .AtomicStore [flagPtrExpr, constU8 1] (.Local unitTmpLoc) (some doneRetBb)
        kind := .Regular
      }),
      (doneRetBb, {
        statements := [.StorageDead unitTmpLoc]
        terminator := .Return
        kind := .Regular
      }),
      (cachedBb, {
        statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load retBufPlace)]
        terminator := .Return
        kind := .Regular
      })
    ]
    blocksMap := extraBlks.foldl (fun acc (bn, b) => (acc.insert bn b).2) blocksRewritten
    startBb := entryBb
  return ({
    locals := localsMap
    args := pfun.args.map (fun l => ⟨mkName l⟩)
    ret := ⟨mkName pfun.ret⟩
    calling_convention := pfun.callingConvention
    blocks := blocksMap
    start := startBb
    implicit_writes := pfun.implicitWrites
  }, cur)

@[nospecialize] def instantiateFunction? (T : Type) [Target T] (bundle : PolyBundle)
    (key : MonoKey) (st : MonoState) : Except String (Function × MonoState) := do
  let pfun ← findFun? bundle key.funId
  instantiatePolyFunction? T bundle pfun key st


def materializeGlobal? (T : Type) [Target T] (bundle : PolyBundle)
    (g : PolyGlobalDecl) (checkLayout : Bool)
    (staticInitData : List (Nat × GlobalName × GlobalName) := []) : Except String (Option Global) := do
  if g.isThreadLocal then
    throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
  let some bytes := g.bytes | return none
  let mut gAlign := g.align
  if checkLayout then
    let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
    let effTy ← resolvePolyTy? T bundle emptyEnv g.ty
    if g.bytesFromRustc then
      let some rTy := g.rustcTy
        | throw s!"global `{g.name}` (#{g.id}) has rustc-baked bytes with unknown rustc layout"
      if !sameByteLayout rTy effTy then
        throw s!"global `{g.name}` (#{g.id}) has rustc-baked bytes whose layout differs from effective oracle"
      -- An all-uninit relocation-free buffer of verified size `sz` is invariant under every
      -- `#[repr(Rust)]` field permutation (unblocking `core::slice::sort::stable::AlignedStorage`).
      if g.isTypeErasedRawMem && !(bytes.all (·.isNone) && g.relocations.isEmpty) then
        checkRustcLayoutsCompat? T bundle s!"type-erased rustc-baked global `{g.name}` (#{g.id})"
    for r in g.relocations do
      if g.bytesFromRustc || r.targetOffset != 0 then
        if let some tg := bundle.globals.find? (·.id == r.globalId) then
          let tgEffTy ← resolvePolyTy? T bundle emptyEnv tg.ty
          let some tgRustcTy := tg.rustcTy
            | throw s!"global `{g.name}` (#{g.id}) has relocation offset {r.targetOffset} into `{tg.name}` (#{tg.id}) with unknown rustc layout"
          if !sameByteLayout tgRustcTy tgEffTy then
            throw s!"global `{g.name}` (#{g.id}) has relocation offset {r.targetOffset} into `{tg.name}` (#{tg.id}) whose layout differs from effective oracle"
    match effTy.layout? T with
    | some (.Sized sz al) =>
      if bytes.length != sz.bytes.toNat then
        throw s!"global `{g.name}` (#{g.id}) byte length {bytes.length} != type size {sz.bytes}"
      if al.bytes > gAlign.bytes then gAlign := al
    | some (.Slice elemSz al) =>
      if elemSz.bytes.toNat != 0 && bytes.length % elemSz.bytes.toNat != 0 then
        throw s!"global `{g.name}` (#{g.id}) byte length {bytes.length} is not a multiple of slice element size {elemSz.bytes}"
      if al.bytes > gAlign.bytes then gAlign := al
    | some (.Tuple head _) =>
      if bytes.length < head.«end».bytes.toNat then
        throw s!"global `{g.name}` (#{g.id}) byte length {bytes.length} < unsized tuple head size {head.«end».bytes}"
      if head.align.bytes > gAlign.bytes then gAlign := head.align
    | _ => pure ()
  let relocs : List (Offset × Relocation) :=
    g.relocations.map fun r =>
      let targetName : GlobalName := match staticInitData.find? (fun p => p.1 == r.globalId) with
        | some (_, bn, _) => bn
        | none => ⟨mkName r.globalId⟩
      (⟨r.offset⟩, { name := targetName, offset := ⟨r.targetOffset⟩ })
  if !(gAlign.bytes ≥ 0 && Target.validSize T ⟨gAlign.bytes.toNat⟩) then
    throw s!"global `{g.name}` (#{g.id}) alignment {gAlign.bytes} exceeds target max size"
  return some {
    bytes
    relocations := relocs
    align := gAlign
  }


/-- Pure-list certificate emitted by the untrusted monomorphizer (`Tools/Monomorphize.lean`)
    so `Proofs/PolyMiniRust/MonoCert.lean` can kernel-check `MonoInst` via `decide +kernel`. -/
structure MonoCert where
  mainId           : Nat
  mainName         : FnName
  fns              : List (MonoKey × FnName × List (Nat × GlobalName × Ty))
  globals          : List (Nat × GlobalName)
  vtables          : List (VTableMonoKey × VTableName)
  synthVTables     : List (Nat × MonoEnv × VTableName)
  builtinVTs       : List (Nat × Ty × PointeeInfo × Option ResolvedTraitRef × VTableName)
  dynTramps        : List (DynTrampKey × FnName)
  copyClones       : List (Bool × ResolvedTy × FnName)
  dropShims        : List (Nat × Ty × ResolvedTraitRef × FnName)
  vtableShims      : List (Nat × FnName × Ty × CallingConvention × Bool × FnName)
  superGetters     : List (VTableName × Nat × FnName)
  staticGetters    : List (Nat × Ty × FnName)
  staticInits      : List (Nat × Bool × FnName)
  staticLock?      : Option GlobalName
  constInitCaches  : List (Nat × MonoEnv × GlobalName × GlobalName)
  staticInitData   : List (Nat × GlobalName × GlobalName)
  staticInitChains : List (Nat × List (Nat × List Nat)) := []
  constOuterChains : List (MonoKey × List (Nat × List Nat) × List (Nat × List Nat) × MonoKey) := []
  wfFuel           : Nat := 128
  deriving Repr

def MonoCert.ofState (mainId : Nat) (mainName : FnName) (st : MonoState)
    (reachGlobals : List Nat) (wfFuel : Nat := 128) : MonoCert where
  mainId
  mainName
  fns := st.assigned.reverse.map fun (k, nm) =>
    let psubs := (st.fnPromotedSubs.find? (fun p => p.1 == k)).map Prod.snd |>.getD []
    (k, nm, psubs)
  globals := reachGlobals.reverse.filterMap fun gid =>
    if st.staticInitData.any (·.1 == gid) || st.promotedGlobals.any (fun p => p.1 == ⟨mkName gid⟩) then none
    else some (gid, ⟨mkName gid⟩)
  vtables := st.vtableAssigned.reverse
  synthVTables := st.synthVTables.reverse.map fun ((implId, env), vt) => (implId, env, vt)
  builtinVTs := st.builtinSizedVTablesFull.reverse.map fun ((tid, selfTy, pi, dRef?), vt) => (tid, selfTy, pi, dRef?, vt)
  dynTramps := st.dynTrampolinesFull.reverse.map fun ((vtTid, tid, slotIdx, sp, argTys, retTy, stTy?, abi), nm) =>
    ({ vtableTraitId := vtTid, tid, slotIdx, superSlotPath := sp, effArgTys := argTys, retTy, superTargetTy? := stTy?, abi }, nm)
  copyClones := st.builtinCopyClones.reverse.map fun ((icf, rSelf), nm) => (icf, rSelf, nm)
  dropShims := st.dropShimsFull.reverse.map fun ((tid, selfTy, dRef), nm) => (tid, selfTy, dRef, nm)
  vtableShims := st.vtableMethodShims.reverse.map fun ((tid, cfn, dty, abi, bv), nm) => (tid, cfn, dty, abi, bv, nm)
  superGetters := st.superGetters.reverse.map fun ((vt, stid), nm) => (vt, stid, nm)
  staticGetters := st.staticGlobalGetters.reverse.map fun ((gid, ty), nm) => (gid, ty, nm)
  staticInits := st.staticInitAddrs.reverse.map fun ((gid, isi), nm) => (gid, isi, nm)
  staticLock? := st.staticInitLockGlobal?
  constInitCaches := st.constInitCaches.reverse.map fun ((fid, env), rb, fl) => (fid, env, rb, fl)
  staticInitData := st.staticInitData.reverse
  staticInitChains := st.staticInitChains.reverse
  constOuterChains := st.constOuterChains.reverse
  wfFuel

/-- Computable monomorphization of a `PolyBundle` using its `LayoutOracle`, returning the
    monomorphized `Program`, a `MonoCert` witness, and accumulated audit warnings. -/
@[nospecialize] def monomorphizeWithCert? (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat := 1000) :
    Except String (Program × MonoCert × List String) := do
  if bundle.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "monomorphize?: input bundle contains temporary cycle stub or scratch oracle entry"
  let bundle := { bundle with hasPointeeOnly := bundle.oracle.entries.any (fun e => e.pointeeOnly && !e.isCycleStub) }
  let some mainId := bundle.startFn
    | throw "PolyBundle has no `startFn` (`main`) entry point"
  let mainPfun ← findFun? bundle mainId
  if mainPfun.numTypeVars != 0 || mainPfun.numConstVars != 0 || mainPfun.numTraitClauses != 0 then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` cannot be generic"
  if !mainPfun.args.isEmpty then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must take 0 arguments, got {mainPfun.args.length}"
  if mainPfun.callingConvention != .Rust then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must use Rust calling convention"
  let some (_, mainRetPolyTy) := mainPfun.locals.find? (·.1 == mainPfun.ret)
    | throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` missing return local #{mainPfun.ret}"
  if !isPolyUnitTy bundle mainRetPolyTy then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must return `()`"
  let mainKey : MonoKey := { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
  let mainName : FnName := ⟨mkName 0⟩
  let mut st : MonoState := {
    worklist := [(mainKey, mainName)]
    assigned := [(mainKey, mainName)]
    assignedByFun := ({} : Std.HashMap Nat (List (MonoKey × FnName))).insert mainKey.funId [(mainKey, mainName)]
    functions := SpecMap.empty
    nextFnId := 1
    nextPromotedGlobalId := 1 + bundle.globals.foldl (fun m g => max m g.id) 0
  }
  for _ in [0:fuel] do
    match st.worklist with
    | [] => break
    | (key, fname) :: rest =>
      st := { st with worklist := rest }
      let (fn, st') ← instantiateFunction? T bundle key st
      st := { st' with functions := (st'.functions.insert fname fn).2 }
  if !st.worklist.isEmpty then
    throw s!"monomorphize? exceeded fuel {fuel}"
  let some mainFn := st.functions.get mainName
    | throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` was not instantiated"
  if !mainFn.args.isEmpty || mainFn.locals.get mainFn.ret != some unitTy then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must take 0 arguments and return `()`"

  let startName : FnName := ⟨mkName st.nextFnId⟩
  let startFn := makeStartFunction mainName
  let functions := (st.functions.insert startName startFn).2

  -- Transitive closure of globals reachable from monomorphized functions via relocations.
  let mut globalMap : Std.HashMap Nat PolyGlobalDecl := {}
  for g in bundle.globals do
    globalMap := globalMap.insert g.id g

  let mut reachSet : Std.HashSet Nat := {}
  let mut reachGlobals : List Nat := []
  let mut gQueue : List Nat := []
  for gid in st.usedGlobals do
    if !reachSet.contains gid then
      reachSet := reachSet.insert gid
      reachGlobals := gid :: reachGlobals
      gQueue := gid :: gQueue

  for _ in [0:bundle.globals.size + st.usedGlobals.length + 1] do
    match gQueue with
    | [] => break
    | gid :: rest =>
      gQueue := rest
      if let some g := globalMap.get? gid then
        for r in g.relocations do
          if !reachSet.contains r.globalId then
            reachSet := reachSet.insert r.globalId
            reachGlobals := r.globalId :: reachGlobals
            gQueue := r.globalId :: gQueue

  let emptyGlobalEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let mut globalsMap : SpecMap GlobalName Global := SpecMap.empty
  for gid in reachGlobals do
    if st.staticInitData.any (·.1 == gid) || st.promotedGlobals.any (fun p => p.1 == ⟨mkName gid⟩) then
      continue
    let some g := globalMap.get? gid
      | throw s!"missing global #{gid}"
    if (g.bytesFromRustc && g.isTypeErasedRawMem) ||
        (!st.checkedRustcCompat && polyTyUsesRawMemTraitConst T bundle emptyGlobalEnv g.ty 32) then
      st := { st with checkedRustcCompat := true }
    match ← materializeGlobal? T bundle g true st.staticInitData with
    | some mg =>
      globalsMap := (globalsMap.insert ⟨mkName g.id⟩ mg).2
    | none =>
      throw s!"missing bytes for global `{g.name}` (#{g.id})"
  for (gname, mg) in st.promotedGlobals do
    globalsMap := (globalsMap.insert gname mg).2

  for (key, _) in st.assigned.reverse do
    if let .ok pfun := findFun? bundle key.funId then
      if let some w := pfun.synthWarning? then
        st := addWarning st w

  let cert := MonoCert.ofState mainId mainName st reachGlobals
  return ({
    functions
    start := startName
    globals := globalsMap
    traits := buildTraitsMap bundle
    vtables := st.vtables
  }, cert, st.warnings)

/-- Computable monomorphization of a `PolyBundle` using its `LayoutOracle`, returning both the
    monomorphized `Program` and accumulated audit warnings. -/
@[nospecialize] def monomorphizeWithWarnings? (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat := 1000) :
    Except String (Program × List String) := do
  let (prog, _, warnings) ← monomorphizeWithCert? T bundle fuel
  return (prog, warnings)

/-- Computable monomorphization of a `PolyBundle` using its `LayoutOracle`. -/
def monomorphize? (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat := 1000) :
    Except String Program := do
  return (← monomorphizeWithWarnings? T bundle fuel).1

/-- Monomorphize an explicit list of monomorphic root functions (`rootFunIds`) in a `PolyBundle`
    that has no `main` entry point (e.g. a library crate or a binary extracted with `--start-from`),
    attaching a `.C`-ABI 0-arg `() -> ()` no-op `Exit` start stub so `Program.checkWf T` passes,
    and returning a `MonoCert` witness. -/
@[nospecialize] def monomorphizeRootsWithCert? (T : Type) [Target T] (bundle : PolyBundle)
    (rootFunIds : List Nat) (fuel : Nat := 1000) :
    Except String (Program × MonoCert × List String) := do
  if bundle.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "monomorphize?: input bundle contains temporary cycle stub or scratch oracle entry"
  let bundle := { bundle with hasPointeeOnly := bundle.oracle.entries.any (fun e => e.pointeeOnly && !e.isCycleStub) }
  let dedupRoots : List Nat :=
    rootFunIds.foldl (fun acc fid => if acc.contains fid then acc else acc ++ [fid]) []
  if dedupRoots.isEmpty then
    throw "PolyBundle has no monomorphic root entry functions to monomorphize"
  let mut initWorklist : List (MonoKey × FnName) := []
  let mut initAssigned : List (MonoKey × FnName) := []
  let mut initAssignedByFun : Std.HashMap Nat (List (MonoKey × FnName)) := {}
  let mut nextId : Nat := 1
  for fid in dedupRoots do
    let pf ← findFun? bundle fid
    if pf.numTypeVars != 0 || pf.numConstVars != 0 || pf.numTraitClauses != 0 then
      throw s!"monomorphizeRootsWithWarnings?: root function `{pf.name}` (#{fid}) must be monomorphic"
    let rkey : MonoKey := { funId := fid, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
    let rname : FnName := ⟨mkName nextId⟩
    nextId := nextId + 1
    initWorklist := initWorklist ++ [(rkey, rname)]
    initAssigned := (rkey, rname) :: initAssigned
    initAssignedByFun := initAssignedByFun.insert fid [(rkey, rname)]
  let mut st : MonoState := {
    worklist := initWorklist
    assigned := initAssigned
    assignedByFun := initAssignedByFun
    functions := SpecMap.empty
    nextFnId := nextId
    nextPromotedGlobalId := 1 + bundle.globals.foldl (fun m g => max m g.id) 0
  }
  for _ in [0:fuel] do
    match st.worklist with
    | [] => break
    | (key, fname) :: rest =>
      st := { st with worklist := rest }
      let (fn, st') ← instantiateFunction? T bundle key st
      st := { st' with functions := (st'.functions.insert fname fn).2 }
  if !st.worklist.isEmpty then
    throw s!"monomorphizeRootsWithWarnings? exceeded fuel {fuel}"

  let startName : FnName := ⟨mkName 0⟩
  let startFn : Function := {
    locals := (SpecMap.empty.insert ⟨mkName 0⟩ unitTy).2
    args := []
    ret := ⟨mkName 0⟩
    calling_convention := .C
    blocks := (SpecMap.empty.insert ⟨mkName 0⟩ {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local ⟨mkName 0⟩) none
      kind := .Regular
    }).2
    start := ⟨mkName 0⟩
    implicit_writes := false
  }
  let functions := (st.functions.insert startName startFn).2

  let mut globalMap : Std.HashMap Nat PolyGlobalDecl := {}
  for g in bundle.globals do
    globalMap := globalMap.insert g.id g

  let mut reachSet : Std.HashSet Nat := {}
  let mut reachGlobals : List Nat := []
  let mut gQueue : List Nat := []
  for gid in st.usedGlobals do
    if !reachSet.contains gid then
      reachSet := reachSet.insert gid
      reachGlobals := gid :: reachGlobals
      gQueue := gid :: gQueue

  for _ in [0:bundle.globals.size + st.usedGlobals.length + 1] do
    match gQueue with
    | [] => break
    | gid :: rest =>
      gQueue := rest
      if let some g := globalMap.get? gid then
        for r in g.relocations do
          if !reachSet.contains r.globalId then
            reachSet := reachSet.insert r.globalId
            reachGlobals := r.globalId :: reachGlobals
            gQueue := r.globalId :: gQueue

  let emptyGlobalEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let mut globalsMap : SpecMap GlobalName Global := SpecMap.empty
  for gid in reachGlobals do
    if st.staticInitData.any (·.1 == gid) || st.promotedGlobals.any (fun p => p.1 == ⟨mkName gid⟩) then
      continue
    let some g := globalMap.get? gid
      | throw s!"missing global #{gid}"
    if (g.bytesFromRustc && g.isTypeErasedRawMem) ||
        (!st.checkedRustcCompat && polyTyUsesRawMemTraitConst T bundle emptyGlobalEnv g.ty 32) then
      st := { st with checkedRustcCompat := true }
    match ← materializeGlobal? T bundle g true st.staticInitData with
    | some mg =>
      globalsMap := (globalsMap.insert ⟨mkName g.id⟩ mg).2
    | none =>
      throw s!"missing bytes for global `{g.name}` (#{g.id})"
  for (gname, mg) in st.promotedGlobals do
    globalsMap := (globalsMap.insert gname mg).2

  for (key, _) in st.assigned.reverse do
    if let .ok pfun := findFun? bundle key.funId then
      if let some w := pfun.synthWarning? then
        st := addWarning st w

  let cert := MonoCert.ofState 0 startName st reachGlobals
  return ({
    functions
    start := startName
    globals := globalsMap
    traits := buildTraitsMap bundle
    vtables := st.vtables
  }, cert, st.warnings)

/-- Monomorphize an explicit list of monomorphic root functions (`rootFunIds`) in a `PolyBundle`
    that has no `main` entry point (e.g. a library crate or a binary extracted with `--start-from`),
    attaching a `.C`-ABI 0-arg `() -> ()` no-op `Exit` start stub so `Program.checkWf T` passes. -/
@[nospecialize] def monomorphizeRootsWithWarnings? (T : Type) [Target T] (bundle : PolyBundle)
    (rootFunIds : List Nat) (fuel : Nat := 1000) :
    Except String (Program × List String) := do
  let (prog, _, warnings) ← monomorphizeRootsWithCert? T bundle rootFunIds fuel
  return (prog, warnings)

/-- Monomorphize `bundle` against an explicit caller-supplied `LayoutOracle`. -/
def monomorphizeWithOracle? (T : Type) [Target T] (bundle : PolyBundle) (oracle : LayoutOracle) :
    Except String Program :=
  monomorphize? T { bundle with oracle }


end MiniRust.Poly
