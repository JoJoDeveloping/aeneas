/-
  Wave 5 Flagship Showcase #3: `UnsafeCell`, `NaCInv`, Structural `Box : Sync`, Open `SemAdtEntry` (`Arc`),
  Safe + Unsafe Linking, & Multi-Threaded Partial-Correctness Adequacy (`LLBC/Showcases/UnsafeCellAndArc.lean`).

  Structure and scope (honest summary):
  - Hand-constructed bundle and program (`showcaseBundle` / `showcaseProg`, not Charon-imported;
    `showcaseBundle.functions = #[]`, `showcaseBundle.startFn = none`).
  - Part 1 (standalone logical proofs over `showcaseBundle`):
      VerusBelt `UnsafeCell<u32>` Share (`reorg_create_shr_loan_cofinite`, `shareValPlace`) /
      0-step `pcell_checkout` + interior byte mutation + `pcell_checkin` /
      Unshare (`reorg_endSharedLoan`, `unshareValPlace`) at `unshareMaskPoly = ↑(pcellN .@ cid) ⊆ ↑syncN`;
      and thread-pinned `NaCInv` open-accessor checkout/checkin+cancel via `NaPool γt F` (`Cell<u32>`).
  - Part 2 (standalone logical proofs over `showcaseBundle`):
      Structural `Box<T> : Sync ↔ T : Sync` (`evalTyAppPreds_box_sync`, zero `Send` requirement),
      0-step `ownValPlace_box_acc` / `shrValPlace_box_acc` hole focusing, `ShareRel.box` with `unshareMask = ∅`;
      an extensible `BundledGFunctors` (`ArcShowcaseGF := extendLLBCGF arcExtraGF`) hosting a synthetic
      contractive `SemAdtEntry` conformance witness (`arcLikeEntry`) with `SemAdtEntryOwnValWf`,
      `SemAdtEntryShareWf` (`numRegions := 1` `RegionProjSpec`), and `SemAdtEntrySendSyncWf` for
      `AdtSendSyncSpec.arc`, plus a concrete `evalTyAppPreds` instantiation on `scArcU32Id` (`Arc<u32>`).
  - Part 3 (concrete multi-threaded `X86_64` program verification under `BasicMem`):
      Links monomorphic raw-pointer `PolySpecTable` client `scSafeClientFn` (`*raw i32`, 0 type/const/trait
      params) with unsafe `scUnsafeIncFn` via `LAllPolyAndUnsafeSpecs_loeb_split` (`scLinkedSpecs_via_loeb`,
      executing `lcfg_call_poly_unsafe_live` inside `showcaseProg_hWP`; `scLinkedSpecs_via_link` also
      demonstrates `LAllPolyAndUnsafeSpecs_link`), verifies `showcaseProg` with `lcfg_call_poly_direct_live`,
      `lcfg_call_poly_unsafe_live`, `lcfg_spawn`, `lcfg_atomic_fetch_add`, `lcfg_spawn_child_return`, `lcfg_join`,
      and closes into partial-correctness `SafeStepsIO` / `RawMachineTrace` safety via
      `LLBC.llbc_par_verify_io_step_gen` and `LLBC.llbc_verified_program_no_ub_panic_abort_gen` over
      `ArcShowcaseGF` (excluding `.Ub`, `.Abort`, `.IllFormed`, and Specr panic; `scTermOk` permits
      `.MachineStop` and `.MemoryLeak` with empty I/O, and `.Deadlock`).
-/
import Proofs.LLBC.Adequacy
import Proofs.LLBC.ImportedAdequacy
import Proofs.LLBC.Reorg

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArc

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.LLBC

/-! ## Section 0: Extensible Ghost Functor (`ArcShowcaseGF := extendLLBCGF arcExtraGF`) & `ArcGhostF` -/

section ExtendedGhostFunctor

/-- Custom user ghost functor placed at slot `24 + 0` of `extendLLBCGF`:
    `(Option DFrac) × (Option (Excl Unit))`, modeling fractional `Arc` handle shares
    and an exclusive drop capability. -/
abbrev ArcGhostF : OFunctorPre :=
  ProdOF (constOF (Option DFrac)) (constOF (Option (Excl Unit)))

/-- User extension map placing `ArcGhostF` at slot `0` (global slot `24`). -/
noncomputable def arcExtraGF : Nat → GFunctor
  | 0 => ⟨ArcGhostF⟩
  | _ + 1 => ⟨constOF Unit⟩

/-- Open `BundledGFunctors` extending `LLBCGF` with `ArcGhostF` at slot `24`. -/
noncomputable abbrev ArcShowcaseGF : BundledGFunctors :=
  extendLLBCGF arcExtraGF

noncomputable instance instElemGArcGhost : ElemG ArcShowcaseGF ArcGhostF :=
  extendLLBCGF_extra arcExtraGF 0 rfl

noncomputable instance : WsatGpreS ArcShowcaseGF := inferInstanceAs (WsatGpreS (extendLLBCGF _))
noncomputable instance : LcGpreS ArcShowcaseGF := inferInstanceAs (LcGpreS (extendLLBCGF _))
noncomputable instance : InvGpreS ArcShowcaseGF := inferInstanceAs (InvGpreS (extendLLBCGF _))
noncomputable instance : BasicMemPreG ArcShowcaseGF := inferInstanceAs (BasicMemPreG (extendLLBCGF _))
noncomputable instance : TokenG ArcShowcaseGF := inferInstanceAs (TokenG (extendLLBCGF _))
noncomputable instance : OutputPreG ArcShowcaseGF := inferInstanceAs (OutputPreG (extendLLBCGF _))
noncomputable instance : ThreadStatusPreG ArcShowcaseGF := inferInstanceAs (ThreadStatusPreG (extendLLBCGF _))
noncomputable instance : ParLockPreG ArcShowcaseGF := inferInstanceAs (ParLockPreG (extendLLBCGF _))
noncomputable instance : LLBCBasePreG ArcShowcaseGF := inferInstanceAs (LLBCBasePreG (extendLLBCGF _))

section ArcGhostTokens

variable {GF : BundledGFunctors} [E_arc : ElemG GF ArcGhostF]

/-- Fractional handle share `arcShare γ q` backed by user ghost slot `ArcGhostF`. -/
def arcShare (γ : GName) (q : Qp) : IProp GF :=
  iOwn (E := E_arc) γ (some (DFrac.own q), none)

/-- Exclusive drop capability `arcExcl γ` backed by user ghost slot `ArcGhostF`. -/
def arcExcl (γ : GName) : IProp GF :=
  iOwn (E := E_arc) γ (none, some (Excl.excl ()))

instance instTimelessArcShare (γ : GName) (q : Qp) : Timeless (PROP := IProp GF) (arcShare γ q) :=
  iOwn_timeless

instance instTimelessArcExcl (γ : GName) : Timeless (PROP := IProp GF) (arcExcl γ) :=
  iOwn_timeless

instance instFractionalArcShare (γ : GName) :
    Fractional (PROP := IProp GF) (fun q => arcShare γ q) where
  fractional p q := by
    change iOwn (E := E_arc) γ (some (DFrac.own (p + q)), none) ⊣⊢ _
    refine .trans ?_ iOwn_op
    exact equiv_iff.mp rfl

instance instAsFractionalArcShare {ioΦ ioq} (γ : GName) (q : Qp) :
    AsFractional (PROP := IProp GF) (arcShare γ q) ioΦ (fun p => arcShare γ p) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := instFractionalArcShare γ

theorem arcShare_valid {γ : GName} {q₁ q₂ : Qp} :
    ⊢@{IProp GF} arcShare γ q₁ -∗ arcShare γ q₂ -∗ ⌜(q₁ + q₂).val ≤ 1⌝ := by
  unfold arcShare
  iintro H1 H2
  icombine H1 H2 as H
  ihave %Hv := iOwn_cmraValid $$ H
  ipureintro
  exact Hv.1

theorem arcGhost_alloc :
    ⊢@{IProp GF} |==> ∃ γ : GName, arcShare γ 1 ∗ arcExcl γ := by
  let a₁ : ArcGhostF.ap (IProp GF) := (some (DFrac.own 1), none)
  let a₂ : ArcGhostF.ap (IProp GF) := (none, some (Excl.excl ()))
  have hv : ✓ (a₁ • a₂) := ⟨DFrac.valid_own_one, trivial⟩
  imod iOwn_alloc (E := E_arc) (a₁ • a₂) hv with ⟨%γ, H⟩
  imodintro
  iexists γ
  icases iOwn_op.mp $$ H with ⟨H1, H2⟩
  unfold arcShare arcExcl
  iframe H1 H2

end ArcGhostTokens

end ExtendedGhostFunctor

/-! ## Section 1: Concrete `PolyBundle` (`showcaseBundle`) & Multi-Threaded Program (`showcaseProg`) -/

section ConcreteBundleAndProgram

def scU32IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 4 }
def scI32IntTy : IntType := { signed := .Signed, size := Size.fromBytesConst 4 }
def scU32Ty : Ty := .Int scU32IntTy
def scI32Ty : Ty := .Int scI32IntTy
def scRawPtrI32Ty : Ty := .Ptr (.Raw .None)
def scFnPtrTy : Ty := .Ptr .FnPtr

def scU32Id : PolyTyId := 0
def scBoxU32Id : PolyTyId := 1
def scUcU32Id : PolyTyId := 2
def scTypeVar0Id : PolyTyId := 3
def scBoxVarId : PolyTyId := 4
def scArcU32Id : PolyTyId := 5
def scI32Id : PolyTyId := 6
def scRawPtrI32Id : PolyTyId := 7
def scGlobalAllocId : PolyTyId := 8

def scUcDeclId : Nat := 0
def scArcDeclId : Nat := 1
def scGlobalAllocDeclId : Nat := 2

abbrev scSz4 : Size := Size.fromBytesConst 4
abbrev scAl4 : Align := ⟨2⟩
abbrev scSz8 : Size := Size.fromBytesConst 8
abbrev scAl8 : Align := ⟨3⟩

def scU32Pointee : PointeeInfo := {
  layout := .Sized scSz4 scAl4
  inhabited := true
  unsafe_cells := .Sized []
  freeze := true
  unpin := true
}

def scUcU32Pointee : PointeeInfo := {
  layout := .Sized scSz4 scAl4
  inhabited := true
  unsafe_cells := .Sized [(Size.ZERO, scSz4)]
  freeze := false
  unpin := true
}

def scArcU32Pointee : PointeeInfo := {
  layout := .Sized scSz8 scAl8
  inhabited := true
  unsafe_cells := .Sized []
  freeze := true
  unpin := true
}

def scGlobalAllocPointee : PointeeInfo := {
  layout := .Sized Size.ZERO Align.ONE
  inhabited := true
  unsafe_cells := .Sized []
  freeze := true
  unpin := true
}

def scMainName : FnName := ⟨⟨0⟩⟩
def scSafeClientName : FnName := ⟨⟨1⟩⟩
def scUnsafeIncName : FnName := ⟨⟨2⟩⟩
def scWorkerName : FnName := ⟨⟨3⟩⟩

def scBb (n : UInt32) : BbName := ⟨⟨n⟩⟩
def scLoc (n : UInt32) : LocalName := ⟨⟨n⟩⟩

def scMRet : LocalName := scLoc 0
def scMCounter : LocalName := scLoc 1
def scMPtr : LocalName := scLoc 2
def scMTid : LocalName := scLoc 3
def scMOld : LocalName := scLoc 4
def scMTmp : LocalName := scLoc 5

def scCRet : LocalName := scLoc 0
def scCArg : LocalName := scLoc 1

def scURet : LocalName := scLoc 0
def scUArg : LocalName := scLoc 1
def scUOld : LocalName := scLoc 2

def scWRet : LocalName := scLoc 0
def scWArg : LocalName := scLoc 1
def scWOld : LocalName := scLoc 2

/-- Main function: allocates stack `counter := 0`, takes `*mut i32` pointer, calls
    `safeClient(ptr)` (which delegates to `unsafeInc`), spawns `worker(ptr)`, performs a
    concurrent `AtomicFetchAndOp .Add (ptr, 1)`, joins `worker`, tears down locals, and returns `()`. -/
def scMainFn : Function := {
  locals := { entries := [
    (scMRet, MiniRust.unitTy), (scMCounter, scI32Ty), (scMPtr, scRawPtrI32Ty),
    (scMTid, scU32Ty), (scMOld, scI32Ty), (scMTmp, MiniRust.unitTy)
  ] }
  args := []
  ret := scMRet
  calling_convention := .C
  blocks := { entries := [
    (scBb 0, {
      statements := [
        .StorageLive scMCounter,
        .StorageLive scMPtr,
        .StorageLive scMTid,
        .StorageLive scMOld,
        .StorageLive scMTmp,
        .Assign (.Local scMCounter) (.Constant (.Int 0) scI32Ty),
        .Assign (.Local scMPtr) (.AddrOf (.Local scMCounter) (.Raw .None))
      ]
      terminator := .Call (.Constant (.FnPointer scSafeClientName) scFnPtrTy) .Rust
        [.ByValue (.Load (.Local scMPtr))] (.Local scMTmp) (some (scBb 1)) none
      kind := .Regular
    }),
    (scBb 1, {
      statements := []
      terminator := .Intrinsic .Spawn
        [.Constant (.FnPointer scWorkerName) scFnPtrTy, .Load (.Local scMPtr)]
        (.Local scMTid) (some (scBb 2))
      kind := .Regular
    }),
    (scBb 2, {
      statements := []
      terminator := .Intrinsic (.AtomicFetchAndOp .Add)
        [.Load (.Local scMPtr), .Constant (.Int 1) scI32Ty]
        (.Local scMOld) (some (scBb 3))
      kind := .Regular
    }),
    (scBb 3, {
      statements := []
      terminator := .Intrinsic .Join [.Load (.Local scMTid)] (.Local scMTmp) (some (scBb 4))
      kind := .Regular
    }),
    (scBb 4, {
      statements := [
        .StorageDead scMTmp,
        .StorageDead scMOld,
        .StorageDead scMTid,
        .StorageDead scMPtr,
        .StorageDead scMCounter
      ]
      terminator := .Intrinsic .Exit [] (.Local scMRet) (some (scBb 4))
      kind := .Regular
    })
  ] }
  start := scBb 0
  implicit_writes := false
}

/-- Safe monomorphic raw-pointer `PolySpecTable` client (`*raw i32`, 0 type/const/trait params)
    calling `scUnsafeIncFn(ptr)`. -/
def scSafeClientFn : Function := {
  locals := { entries := [(scCRet, MiniRust.unitTy), (scCArg, scRawPtrI32Ty)] }
  args := [scCArg]
  ret := scCRet
  calling_convention := .Rust
  blocks := { entries := [
    (scBb 0, {
      statements := []
      terminator := .Call (.Constant (.FnPointer scUnsafeIncName) scFnPtrTy) .Rust
        [.ByValue (.Load (.Local scCArg))] (.Local scCRet) (some (scBb 1)) none
      kind := .Regular
    }),
    (scBb 1, {
      statements := []
      terminator := .Return
      kind := .Regular
    })
  ] }
  start := scBb 0
  implicit_writes := false
}

/-- Unsafe helper performing `AtomicFetchAndOp .Add (ptr, 1)`. -/
def scUnsafeIncFn : Function := {
  locals := { entries := [(scURet, MiniRust.unitTy), (scUArg, scRawPtrI32Ty), (scUOld, scI32Ty)] }
  args := [scUArg]
  ret := scURet
  calling_convention := .Rust
  blocks := { entries := [
    (scBb 0, {
      statements := [.StorageLive scUOld]
      terminator := .Intrinsic (.AtomicFetchAndOp .Add)
        [.Load (.Local scUArg), .Constant (.Int 1) scI32Ty]
        (.Local scUOld) (some (scBb 1))
      kind := .Regular
    }),
    (scBb 1, {
      statements := [.StorageDead scUOld]
      terminator := .Return
      kind := .Regular
    })
  ] }
  start := scBb 0
  implicit_writes := false
}

/-- Spawned worker thread (`C` calling convention) performing `AtomicFetchAndOp .Add (ptr, 1)`. -/
def scWorkerFn : Function := {
  locals := { entries := [(scWRet, MiniRust.unitTy), (scWArg, scRawPtrI32Ty), (scWOld, scI32Ty)] }
  args := [scWArg]
  ret := scWRet
  calling_convention := .C
  blocks := { entries := [
    (scBb 0, {
      statements := [.StorageLive scWOld]
      terminator := .Intrinsic (.AtomicFetchAndOp .Add)
        [.Load (.Local scWArg), .Constant (.Int 1) scI32Ty]
        (.Local scWOld) (some (scBb 1))
      kind := .Regular
    }),
    (scBb 1, {
      statements := [.StorageDead scWOld]
      terminator := .Return
      kind := .Regular
    })
  ] }
  start := scBb 0
  implicit_writes := false
}

def showcaseProg : Program := {
  functions := { entries := [
    (scMainName, scMainFn),
    (scSafeClientName, scSafeClientFn),
    (scUnsafeIncName, scUnsafeIncFn),
    (scWorkerName, scWorkerFn)
  ] }
  start := scMainName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

theorem showcaseProg_initOk : showcaseProg.InitOk X86_64 = true := by
  decide +kernel

def ucOracleEntry : OracleEntry := {
  declId := scUcDeclId
  name := "core::cell::UnsafeCell<u32>"
  typeArgs := [scU32Ty]
  typeArgPointees := [scU32Pointee]
  typeArgPointeeOnly := [false]
  typeArgDynAssocValKeys := [[]]
  typeArgNominalKeys := [.int scU32IntTy]
  constArgs := []
  traitRefs := []
  resolvedTraitArgs := []
  monoTy := scU32Ty
  pointeeInfo := some scUcU32Pointee
  markerTraitsExact := true
  pointeeOnly := false
}

def arcOracleEntry : OracleEntry := {
  declId := scArcDeclId
  name := "alloc::sync::Arc<u32>"
  typeArgs := [scU32Ty]
  typeArgPointees := [scU32Pointee]
  typeArgPointeeOnly := [false]
  typeArgDynAssocValKeys := [[]]
  typeArgNominalKeys := [.int scU32IntTy]
  constArgs := []
  traitRefs := []
  resolvedTraitArgs := []
  monoTy := scRawPtrI32Ty
  pointeeInfo := some scArcU32Pointee
  markerTraitsExact := true
  pointeeOnly := false
}

def globalOracleEntry : OracleEntry := {
  declId := scGlobalAllocDeclId
  name := "alloc::alloc::Global"
  typeArgs := []
  typeArgPointees := []
  typeArgPointeeOnly := []
  typeArgDynAssocValKeys := []
  typeArgNominalKeys := []
  constArgs := []
  traitRefs := []
  resolvedTraitArgs := []
  monoTy := MiniRust.unitTy
  pointeeInfo := some scGlobalAllocPointee
  markerTraitsExact := true
  pointeeOnly := false
}

def showcaseBundle : PolyBundle := {
  crateName := "unsafe_cell_and_arc_showcase"
  targetTriple := "x86_64-unknown-linux-gnu"
  targetPtrBytes := 8
  polyTypes := #[
    .Int scU32IntTy,
    .Box scU32Id (some scGlobalAllocId),
    .Adt scUcDeclId [scU32Id] [] [],
    .TypeVar 0 0,
    .Box scTypeVar0Id none,
    .Adt scArcDeclId [scU32Id] [] [],
    .Int scI32IntTy,
    .RawPtr scI32Id,
    .Adt scGlobalAllocDeclId [] [] []
  ]
  monoTypes := #[]
  traitRefs := #[]
  oracle := { entries := [ucOracleEntry, arcOracleEntry, globalOracleEntry] }
  adts := #[
    {
      id := scUcDeclId
      name := "core::cell::UnsafeCell"
      numTypeVars := 1
      numConstVars := 0
      numTraitClauses := 0
      isUnsafeCell := true
      isBox := false
      kind := .Opaque
    },
    {
      id := scArcDeclId
      name := "alloc::sync::Arc"
      numTypeVars := 1
      numConstVars := 0
      numTraitClauses := 0
      isUnsafeCell := false
      isBox := false
      kind := .Opaque
    },
    {
      id := scGlobalAllocDeclId
      name := "alloc::alloc::Global"
      numTypeVars := 0
      numConstVars := 0
      numTraitClauses := 0
      isUnsafeCell := false
      isBox := false
      isGlobalAlloc := true
      kind := .Opaque
    }
  ]
  traits := #[]
  traitImpls := #[]
  globals := #[]
  functions := #[]
  startFn := none
}

theorem showcaseBundle_oracleValid :
    OracleValid X86_64 showcaseProg showcaseBundle := by
  refine ⟨?_, ?_⟩
  · refine .cons ?_ (.cons ?_ (.cons (fun _ h => nomatch h) .nil))
    · intro other ho hm
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ho
      rcases ho with rfl | rfl <;>
        simp [OracleEntry.matchesKey, ucOracleEntry, arcOracleEntry, globalOracleEntry,
          scUcDeclId, scArcDeclId, scGlobalAllocDeclId] at hm
    · intro other ho hm
      simp only [List.mem_singleton] at ho
      subst ho
      simp [OracleEntry.matchesKey, arcOracleEntry, globalOracleEntry,
        scArcDeclId, scGlobalAllocDeclId] at hm
  · intro entry hentry
    simp only [showcaseBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨.opaque true false, { ty := scU32Ty, pointee := scUcU32Pointee }, rfl, ?_⟩
      refine ⟨by decide +kernel, rfl, ?_⟩
      have hlay : Ty.layout? X86_64 scU32Ty = some scUcU32Pointee.layout := rfl
      have hwf : (PointeeInfo.checkWf X86_64 showcaseProg scUcU32Pointee).isOk = true := by
        decide +kernel
      have hcells : normalizeUnsafeCells scUcU32Pointee.unsafe_cells =
          allNormCellsForLayout scUcU32Pointee.layout := by cbv
      unfold checkPointeeRepr
      rw [hlay]
      simp only [↓reduceIte, hwf, Bool.not_true, Bool.false_eq_true, bne_iff_ne,
        ne_eq, hcells, not_true_eq_false]
      rfl
    · refine ⟨.opaque false false, { ty := scRawPtrI32Ty, pointee := scArcU32Pointee }, rfl, ?_⟩
      refine ⟨by decide +kernel, rfl, ?_⟩
      have hlay : Ty.layout? X86_64 scRawPtrI32Ty = some scArcU32Pointee.layout := rfl
      have hwf : (PointeeInfo.checkWf X86_64 showcaseProg scArcU32Pointee).isOk = true := by
        decide +kernel
      have hemp : isEmptyNormCells (normalizeUnsafeCells scArcU32Pointee.unsafe_cells) = true := by cbv
      unfold checkPointeeRepr
      rw [hlay]
      simp only [↓reduceIte, hwf, Bool.not_true, Bool.false_eq_true, hemp]
      rfl
    · refine ⟨.opaque false false, { ty := MiniRust.unitTy, pointee := scGlobalAllocPointee }, rfl, ?_⟩
      refine ⟨by decide +kernel, rfl, ?_⟩
      have hlay : Ty.layout? X86_64 MiniRust.unitTy = some scGlobalAllocPointee.layout := rfl
      have hwf : (PointeeInfo.checkWf X86_64 showcaseProg scGlobalAllocPointee).isOk = true := by
        decide +kernel
      have hemp : isEmptyNormCells (normalizeUnsafeCells scGlobalAllocPointee.unsafe_cells) = true := by cbv
      unfold checkPointeeRepr
      rw [hlay]
      simp only [↓reduceIte, hwf, Bool.not_true, Bool.false_eq_true, hemp]
      rfl

theorem showcaseBundle_polyTysWf :
    BundlePolyTysWf X86_64 showcaseProg showcaseBundle where
  target_wf := rfl
  int_wf it hit := by
    change it.size |> fun _ => PolyTyDef.Int it ∈ showcaseBundle.polyTypes.toList at hit
    have hpts : showcaseBundle.polyTypes.toList = [
        PolyTyDef.Int scU32IntTy, PolyTyDef.Box scU32Id (some scGlobalAllocId),
        PolyTyDef.Adt scUcDeclId [scU32Id] [] [],
        PolyTyDef.TypeVar 0 0, PolyTyDef.Box scTypeVar0Id none, PolyTyDef.Adt scArcDeclId [scU32Id] [] [],
        PolyTyDef.Int scI32IntTy, PolyTyDef.RawPtr scI32Id, PolyTyDef.Adt scGlobalAllocDeclId [] [] []] := rfl
    rw [hpts] at hit
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hit
    rcases hit with h | h | h | h | h | h | h | h | h <;> cases h
    · exact (by decide : Target.validSize X86_64 (Size.fromBytesConst 4) = true)
    · exact (by decide : Target.validSize X86_64 (Size.fromBytesConst 4) = true)
  dyn_trait_wf := by
    intro tid assocs isFreeze isUnpin _ hd
    have hpts : showcaseBundle.polyTypes.toList = [
        PolyTyDef.Int scU32IntTy, PolyTyDef.Box scU32Id (some scGlobalAllocId),
        PolyTyDef.Adt scUcDeclId [scU32Id] [] [],
        PolyTyDef.TypeVar 0 0, PolyTyDef.Box scTypeVar0Id none, PolyTyDef.Adt scArcDeclId [scU32Id] [] [],
        PolyTyDef.Int scI32IntTy, PolyTyDef.RawPtr scI32Id, PolyTyDef.Adt scGlobalAllocDeclId [] [] []] := rfl
    rw [hpts] at hd
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> cases h
  vtable_ptr_wf := by
    intro tid hv
    have hpts : showcaseBundle.polyTypes.toList = [
        PolyTyDef.Int scU32IntTy, PolyTyDef.Box scU32Id (some scGlobalAllocId),
        PolyTyDef.Adt scUcDeclId [scU32Id] [] [],
        PolyTyDef.TypeVar 0 0, PolyTyDef.Box scTypeVar0Id none, PolyTyDef.Adt scArcDeclId [scU32Id] [] [],
        PolyTyDef.Int scI32IntTy, PolyTyDef.RawPtr scI32Id, PolyTyDef.Adt scGlobalAllocDeclId [] [] []] := rfl
    rw [hpts] at hv
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h <;> cases h
  adt_vtable_wf := by
    intro adt tid hadt hpm
    have hadts : showcaseBundle.adts.toList = [
        { id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
          numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque },
        { id := scArcDeclId, name := "alloc::sync::Arc", numTypeVars := 1, numConstVars := 0,
          numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Opaque },
        { id := scGlobalAllocDeclId, name := "alloc::alloc::Global", numTypeVars := 0, numConstVars := 0,
          numTraitClauses := 0, isUnsafeCell := false, isBox := false, isGlobalAlloc := true, kind := .Opaque }] := rfl
    rw [hadts] at hadt
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hadt
    rcases hadt with rfl | rfl | rfl <;> simp at hpm
  pattern_wf := by
    intro base pat hp
    have hpts : showcaseBundle.polyTypes.toList = [
        PolyTyDef.Int scU32IntTy, PolyTyDef.Box scU32Id (some scGlobalAllocId),
        PolyTyDef.Adt scUcDeclId [scU32Id] [] [],
        PolyTyDef.TypeVar 0 0, PolyTyDef.Box scTypeVar0Id none, PolyTyDef.Adt scArcDeclId [scU32Id] [] [],
        PolyTyDef.Int scI32IntTy, PolyTyDef.RawPtr scI32Id, PolyTyDef.Adt scGlobalAllocDeclId [] [] []] := rfl
    rw [hpts] at hp
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h <;> cases h

theorem showcaseBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 showcaseProg showcaseBundle declId := by
  intro declId
  refine OracleDeclExactNonLegacy.of_zero_traitClauses (T := X86_64) (prog := showcaseProg)
    ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
  · intro adt hadt
    rcases declId with _ | _ | _ | k
    · cases hadt; rfl
    · cases hadt; rfl
    · cases hadt; rfl
    · unfold findAdt? at hadt
      have hnone : showcaseBundle.adts.find? (·.id == k + 3) = none := by
        simp [showcaseBundle, scUcDeclId, scArcDeclId, scGlobalAllocDeclId]
      rw [hnone] at hadt
      cases hadt
  · intro _ _ tArgs cArgs trArgs hmem
    simp only [showcaseBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h <;> cases h <;> rfl
  · intro entry hmem _
    simp only [showcaseBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro tr htr
    simp [showcaseBundle] at htr
  · intro p hp
    simp only [showcaseBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h <;> cases h <;> trivial
  · refine ⟨?_, ?_⟩
    · intro id pty hget
      rcases id with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals simp [showcaseBundle] at hget
      all_goals (try subst hget; trivial)
    · intro tr htr
      simp [showcaseBundle] at htr
  · intro e he tr htr
    simp only [showcaseBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl <;> cases htr

theorem showcaseBundle_noCycleStubs : OracleNoCycleStubs showcaseBundle := by
  intro e he
  simp only [showcaseBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Concrete `ProgCtx X86_64` over `showcaseBundle` and `env : GlobalEnv (BasicMem X86_64)`. -/
def mkShowcaseProgCtx (env : GlobalEnv (BasicMem X86_64)) (hprog : env.prog = showcaseProg) :
    ProgCtx X86_64 :=
  mkProgCtx showcaseBundle showcaseProg env hprog
    showcaseBundle_oracleValid showcaseBundle_polyTysWf showcaseBundle_oracleExact
    showcaseBundle_noCycleStubs

end ConcreteBundleAndProgram

/-! ## Section 2: Part 1 — VerusBelt `UnsafeCell<u32>` Lifecycle & Thread-Pinned `NaCInv` (`Cell<u32>`) -/

section Part1UnsafeCellAndNaCInv

private def scU32Resolved : ResolvedTy :=
  { ty := scU32Ty, pointee := scU32Pointee, nominalKey := .int scU32IntTy }

private def scUcU32Resolved : ResolvedTy :=
  { ty := scU32Ty, pointee := scUcU32Pointee, nominalKey := .adt scUcDeclId [.int scU32IntTy] [] }

private theorem scU32_resolve_63 :
    MiniRust.Poly.resolvePoly? X86_64 showcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } scU32Id false 63 false true =
      .ok scU32Resolved := rfl

private theorem scU32Ty_beq_list : ([scU32Ty] == [scU32Ty]) = true := by
  change (Ty.beq (.Int scU32IntTy) (.Int scU32IntTy) && true) = true
  simp only [Ty.beq, beq_self_eq_true, Bool.and_self]

private theorem scUc_match0 :
    ucOracleEntry.matchesKey scUcDeclId [scU32Ty] [] [scU32Pointee] [] [false]
      [] [[]] [[]] [[]] [.int scU32IntTy] [] = true := by
  unfold OracleEntry.matchesKey ucOracleEntry
  simp only [scU32Ty_beq_list, scUcDeclId, scU32Pointee, scSz4, scAl4]
  decide

private theorem scUc_lookup :
    showcaseBundle.oracle.lookup? scUcDeclId [scU32Ty] [] [scU32Pointee] [] [false]
      [] [[]] [[]] [[]] [.int scU32IntTy] [] =
      some ucOracleEntry := by
  unfold LayoutOracle.lookup?
  change (match List.find? (fun e => OracleEntry.matchesKey e scUcDeclId [scU32Ty] [] [scU32Pointee] [] [false]
      [] [[]] [[]] [[]] [.int scU32IntTy] [])
      [ucOracleEntry, arcOracleEntry, globalOracleEntry] with
    | some e => some e | none => _) = some ucOracleEntry
  simp only [List.find?, scUc_match0]

private theorem scUcU32_resolve_raw :
    MiniRust.Poly.resolvePoly? X86_64 showcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } scUcU32Id false 64 =
      .ok scUcU32Resolved := by
  unfold MiniRust.Poly.resolvePoly?
  have hget0 : getPolyTy? showcaseBundle scUcU32Id = .ok (.Adt scUcDeclId [scU32Id] [] []) := rfl
  have hadt0 : findAdt? showcaseBundle scUcDeclId = .ok {
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } := rfl
  have hpo : showcaseBundle.hasPointeeOnly = false := rfl
  rw [hget0]
  dsimp only [bind, Except.bind]
  rw [hadt0]
  dsimp only [bind, Except.bind]
  simp only [adtUsesTypeVarByValue, List.zipIdx, List.forIn_cons, List.forIn_nil,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.or_self]
  rw [hpo]
  rw [show ∀ b : Bool, (true && false && b) = false from fun _ => rfl]
  rw [scU32_resolve_63]
  dsimp only [Pure.pure, Except.pure, List.nil_append, bind, Except.bind, List.map]
  erw [scUc_lookup]
  rfl

private theorem scUcU32_res {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (sem : SemCtx X86_64 GF pc) :
    let κ : InstCtx X86_64 GF pc sem := InstCtx.empty
    TyApp.resolve? X86_64 pc κ (.poly scUcU32Id [] [] []) false 64 =
      .ok scUcU32Resolved := by
  intro κ
  simp only [TyApp.resolve?, TyApp.resolveList?, TyApp.resolveTraitArgs?,
    bind, Except.bind, Pure.pure, Except.pure]
  rw [hpc]
  exact scUcU32_resolve_raw

private theorem scUcU32_shareable {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (sem : SemCtx X86_64 GF pc) :
    let κ : InstCtx X86_64 GF pc sem := InstCtx.empty
    ShareablePoly κ scUcU32Id := by
  intro κ
  have hgp : getPolyTy? pc.bundle scUcU32Id = .ok (.Adt scUcDeclId [scU32Id] [] []) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hadt : findAdt? pc.bundle scUcDeclId = .ok {
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } := by
    unfold findAdt?; rw [hpc]; rfl
  unfold ShareablePoly TyApp.ofPoly
  have hκ : TyApp.poly scUcU32Id (List.map TyApp.base (List.range κ.tyArgs.length)) κ.constArgs
      (List.map TraitArg.clause (List.range κ.traitArgs.length)) =
      .poly scUcU32Id [] [] [] := rfl
  rw [hκ]
  refine ShareableApp.of_closed_set κ (· = .poly scUcU32Id [] [] []) ?_ ?_ _ rfl
  · intro t ht
    subst ht
    intro rty hr
    rw [hgp]
    intro adt hadt' _ _ huc
    rw [hadt] at hadt'
    cases hadt'
    simp at huc
  · intro t t' ht hstep
    subst ht
    generalize hteq : TyApp.poly scUcU32Id [] [] [] = t0 at hstep
    cases hstep with
    | refMut hgp' =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
    | box hgp' =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
    | array hgp' =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
    | pattern hgp' =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
    | typeVar hgp' _ =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
    | traitType hgp' _ _ _ =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
    | adtAlias hgp' _ _ hadt' _ hk =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
      rw [hadt] at hadt'; cases hadt'; cases hk
    | adtBox hgp' _ _ hadt' _ _ hbox _ =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
      rw [hadt] at hadt'; cases hadt'; cases hbox
    | adtStruct hgp' _ _ hadt' _ _ _ _ hk _ =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
      rw [hadt] at hadt'; cases hadt'; cases hk
    | adtEnum hgp' _ _ hadt' _ _ _ _ hk _ _ =>
      simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgp] at hgp'; cases hgp'
      rw [hadt] at hadt'; cases hadt'; cases hk

private theorem scUcU32_resolve {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (sem : SemCtx X86_64 GF pc) :
    let κ : InstCtx X86_64 GF pc sem := InstCtx.empty
    TyApp.resolve? X86_64 pc κ (.poly scUcU32Id [] [] []) false 64 =
      .ok scUcU32Resolved ∧
    ShareablePoly κ scUcU32Id :=
  ⟨scUcU32_res pc hpc sem, scUcU32_shareable pc hpc sem⟩

private theorem scUcU32_unshareMask {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (sem : SemCtx X86_64 GF pc)
    (hShareWf : SemCtxShareWf sem) (hnone : sem.adtEnv scUcDeclId = none)
    (cid : CellId) (γ_sh : GName) :
    let κ : InstCtx X86_64 GF pc sem := InstCtx.empty
    unshareMaskPoly κ hShareWf scUcU32Id (.unsafeCellShr cid γ_sh) = ↑(pcellN .@ cid) := by
  intro κ
  unfold unshareMaskPoly TyApp.ofPoly
  have hres : TyApp.resolve? X86_64 pc κ (TyApp.polyWith true scUcU32Id [] [] []) false 64 =
      .ok scUcU32Resolved :=
    (scUcU32_resolve pc hpc sem).1
  have hgp : getPolyTy? pc.bundle scUcU32Id = .ok (.Adt scUcDeclId [scU32Id] [] []) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hadt : findAdt? pc.bundle scUcDeclId = .ok {
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } := by
    unfold findAdt?; rw [hpc]; rfl
  exact unshareMaskApp_unsafeCell κ hShareWf hres rfl rfl hgp hadt
    (fun inner h => by cases h) rfl hnone rfl rfl rfl cid γ_sh 64

/-- Part 1a: Direct `shareValPlace` + `unshareValPlace` roundtrip on `UnsafeCell<u32>`,
    witnessing `ShareRel (.unsafeCell cid bs) (.unsafeCellShr cid γ_sh)`,
    `unshareMaskPoly = ↑(pcellN .@ cid) ⊆ ↑syncN`, and `ShareRel (.unsafeCell cid bs') (.unsafeCellShr cid γ_sh)`. -/
theorem showcase_unsafeCell_shareValPlace_unshareValPlace
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (p : MrPlace) (cid : CellId) (bs : List ByteVal)
    {E F : CoPset} (hsub : ↑syncN ⊆ E) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    ownValPlace κ γt p scUcU32Id (.unsafeCell cid bs) ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (γ_sh : GName) (bs' : List ByteVal),
        ⌜ShareRel (.unsafeCell cid bs) (.unsafeCellShr cid γ_sh) ∧
          ShareRel (.unsafeCell cid bs') (.unsafeCellShr cid γ_sh) ∧
          unshareMaskPoly κ SemCtxShareWf.empty scUcU32Id (.unsafeCellShr cid γ_sh) = ↑(pcellN .@ cid)⌝ ∗
        ownValPlace κ γt p scUcU32Id (.unsafeCell cid bs') ∗ NaPool γt F := by
  intro κ
  have hsh := (scUcU32_resolve pc hpc (SemCtx.empty (GF := GF))).2
  have hz_sh : shareStepsPoly κ scUcU32Id (.unsafeCell cid bs) = 0 :=
    shareStepsPoly_eq_zero_of_shareStepsZero κ InstCtx.empty_shareStepsZero scUcU32Id (.unsafeCell cid bs)
  iintro ⟨Hown, Hpool⟩
  have hsh_step := shareValPlace κ SemCtxShareWf.empty scUcU32Id hsh γt p (.unsafeCell cid bs) E F
    (by rfl) (by rfl)
  rw [hz_sh] at hsh_step
  dsimp only [step_fupdN] at hsh_step
  imod hsh_step $$ [Hown Hpool] with ⟨%v_sh, %hrel₁, Hshr, Hpool'⟩
  · iframe Hown Hpool
  cases hrel₁ with
  | unsafeCell _ _ γ_sh =>
    have hmask_eq : unshareMaskPoly κ SemCtxShareWf.empty scUcU32Id (.unsafeCellShr cid γ_sh) =
        ↑(pcellN .@ cid) :=
      scUcU32_unshareMask pc hpc (SemCtx.empty (GF := GF)) SemCtxShareWf.empty rfl cid γ_sh
    have hmask_sub : unshareMaskPoly κ SemCtxShareWf.empty scUcU32Id (.unsafeCellShr cid γ_sh) ⊆ E := by
      rw [hmask_eq]
      exact CoPset.subseteq_trans (pcellN_cid_sub_syncN cid) hsub
    have hz_un : unshareStepsPoly κ scUcU32Id (.unsafeCellShr cid γ_sh) = 0 :=
      unshareStepsPoly_eq_zero_of_shareStepsZero κ InstCtx.empty_shareStepsZero scUcU32Id (.unsafeCellShr cid γ_sh)
    have hun_step := unshareValPlace κ SemCtxShareWf.empty scUcU32Id hsh γt p
      (.unsafeCellShr cid γ_sh) E F hmask_sub
    rw [hz_un] at hun_step
    dsimp only [step_fupdN] at hun_step
    imod hun_step $$ [Hshr Hpool'] with ⟨%v_ret, %hrel₂, Hown', Hpool''⟩
    · iframe Hshr Hpool'
    cases hrel₂ with
    | unsafeCell _ bs' _ =>
      imodintro
      iexists γ_sh, bs'
      isplitr
      · ipureintro
        exact ⟨.unsafeCell cid bs γ_sh, .unsafeCell cid bs' γ_sh, hmask_eq⟩
      · iframe Hown' Hpool''

private theorem scU32_wf : scU32Ty.Wf X86_64 showcaseProg := rfl

private theorem scU32_encode42_len (bs₁ : List ByteVal)
    (henc : Ty.encode X86_64 scU32Ty (.Int 42) = .ret bs₁) :
    bs₁.length = scU32IntTy.size.bytesNat := by
  have hlay_u32 : scU32Ty.layout? X86_64 = some (.Sized scSz4 scAl4) := rfl
  exact Ty.encode_length showcaseProg scU32Ty (.Int 42) bs₁ scSz4 scAl4 scU32_wf hlay_u32
    ((runPanic_eq_ok_iff _ _).mpr henc)

/-- Part 1b: Thread-pinned non-atomic invariant (`NaCInv`) modeling `!Sync` `Cell<u32>`:
    allocates `na_cinv γt.naPool unsyncN γ_cell` backed by `pcellAuth`/`pcellFrag`,
    splits `NaCInv.own γ_cell 1` across two same-thread aliases, opens a genuine 0-step
    checkout window via `NaCInv.acc` handing out `live_place_pts ... (.Int 10) ∗ NaPool γt (F \ ↑unsyncN)`
    (so a caller can execute physical `WP` writes at mask `F \ ↑unsyncN`), and provides a closing
    wand that checks the updated `99` value back in and cancels via `NaCInv.cancel`. -/
theorem showcase_cell_naCInv_thread_pinned
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (γt : LLBCThreadId) (p : MrPlace)
    {E F : CoPset} (hNE : ↑unsyncN ⊆ E) (hNF : ↑unsyncN ⊆ F) :
    let cellInv (cid : CellId) : IProp GF :=
      iprop(
        (live_place_pts X86_64 env p (.own 1) (.Int 10) scU32Ty ∗
          pcellAuth cid (some [.Init 10 none])) ∨
        (live_place_pts X86_64 env p (.own 1) (.Int 99) scU32Ty ∗
          pcellAuth cid (some [.Init 99 none])))
    live_place_pts X86_64 env p (.own 1) (.Int 10) scU32Ty ∗
    NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (γ_cell : GName) (cid : CellId),
        NaCInv.na_cinv γt.naPool unsyncN γ_cell (cellInv cid) ∗
        NaCInv.own γ_cell (1 : Qp).half ∗
        pcellFrag cid (some [.Init 10 none]) ∗
        live_place_pts X86_64 env p (.own 1) (.Int 10) scU32Ty ∗
        NaPool γt (F \ ↑unsyncN) ∗
        (NaCInv.own γ_cell (1 : Qp).half -∗
          pcellFrag cid (some [.Init 10 none]) -∗
          live_place_pts X86_64 env p (.own 1) (.Int 99) scU32Ty -∗
          NaPool γt (F \ ↑unsyncN) ={E}=∗
          live_place_pts X86_64 env p (.own 1) (.Int 99) scU32Ty ∗ NaPool γt F) := by
  intro cellInv
  iintro ⟨Hpts10, Hpool⟩
  imod pcell_alloc [.Init 10 none] with ⟨%cid, Hauth, Hfrag, _⟩
  imod NaCInv.alloc (p := γt.naPool) (E := E) (N := unsyncN)
      (P := cellInv cid) $$ [Hpts10 Hauth] with ⟨%γ_cell, #Hcinv, Hown1⟩
  · inext
    ileft
    iframe Hpts10 Hauth
  icases (NaCInv.own_half (GF := GF) (γ := γ_cell) (q := 1)).mp $$ Hown1 with ⟨Hown_a, Hown_b⟩
  -- 0-step checkout via `NaCInv.acc` using `NaPool γt F`
  iunfold NaPool at Hpool
  imod NaCInv.acc (p := γt.naPool) (E := E) (F := F) (N := unsyncN) (γ := γ_cell)
      (q := (1 : Qp).half) (P := cellInv cid) hNE hNF $$
      Hcinv Hown_a Hpool with ⟨Hbody, Hpool_diff, Hclose⟩
  icases Hbody with (⟨>Hpts10', >Hauth10⟩ | ⟨>_, >Hauth99⟩)
  · imodintro
    iexists γ_cell, cid
    isplitr; · iexact Hcinv
    isplitl [Hown_b]; · iexact Hown_b
    isplitl [Hfrag]; · iexact Hfrag
    isplitl [Hpts10']; · iexact Hpts10'
    isplitl [Hpool_diff]; · unfold NaPool; iexact Hpool_diff
    iintro Hown_b' Hfrag' Hpts99 Hpool_diff'
    iunfold NaPool at Hpool_diff'
    imod pcellAuth_frag_update (some [.Init 99 none]) $$ Hauth10 Hfrag' with ⟨Hauth99', Hfrag99⟩
    -- Check back in via the 0-step closing wand
    imod Hclose $$ [Hpts99 Hauth99' Hpool_diff'] with ⟨Hown_a'', Hpool''⟩
    · isplitr [Hpool_diff']
      · inext; iright; iframe Hpts99 Hauth99'
      · iexact Hpool_diff'
    -- Recombine `1/2 + 1/2 = 1` and cancel via `NaCInv.cancel`
    ihave Hown_full : NaCInv.own (GF := GF) γ_cell 1 $$ [Hown_a'' Hown_b']
    · iapply (NaCInv.own_half (GF := GF) (γ := γ_cell) (q := 1)).mpr
      iframe Hown_a'' Hown_b'
    imod NaCInv.cancel (p := γt.naPool) (E := E) (N := unsyncN) (γ := γ_cell)
        (P := cellInv cid) hNE $$ Hcinv Hown_full with Hbody'
    icases Hbody' with (⟨>_, >Hauth_bad⟩ | ⟨>Hpts99', _⟩)
    · icases pcellAuth_frag_agree $$ Hauth_bad Hfrag99 with %hbad
      cases hbad
    · imodintro
      isplitl [Hpts99']; · iexact Hpts99'
      unfold NaPool
      iexact Hpool''
  · icases pcellAuth_frag_agree $$ Hauth99 Hfrag with %hbad
    cases hbad

private theorem scUc_own_eq
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (p : MrPlace) (cid : CellId) (bs : List ByteVal) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    ownValPlace κ γt p scUcU32Id (.unsafeCell cid bs) =
      iprop(⌜bs.length = scSz4.bytesNat⌝ ∗
        live_place_pts_raw X86_64 pc.env p (.own 1) bs scU32Ty ∗
        pcellAuth cid (some bs) ∗ (∃ q_idle, pcellPark cid 1 q_idle)) := by
  intro κ
  have hres_uc := (scUcU32_resolve pc hpc (SemCtx.empty (GF := GF))).1
  have hrl : TyApp.resolveList? X86_64 pc κ [] true 64 = .ok [] := rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc κ [] = .ok [] := rfl
  have hgp : getPolyTy? pc.bundle scUcU32Id = .ok (.Adt scUcDeclId [scU32Id] [] []) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hadt : findAdt? pc.bundle scUcDeclId = .ok {
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } := by
    unfold findAdt?; rw [hpc]; rfl
  have hct : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := [], constArgs := [], traitArgs := [] } [] [] 63 = .ok ([], []) := rfl
  have hnone : (SemCtx.empty (T := X86_64) (GF := GF) (pc := pc)).adtEnv scUcDeclId = none := rfl
  have hnotBox : ({
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } : PolyAdtDecl).isBox = false := rfl
  have huc : ({
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } : PolyAdtDecl).isUnsafeCell = true := rfl
  have hlay : scU32Ty.layout? X86_64 = some (.Sized scSz4 scAl4) := rfl
  have hofp : TyApp.ofPoly κ scUcU32Id = .poly scUcU32Id [] [] [] := rfl
  unfold ownValPlace
  rw [hofp]
  exact evalTyAppPreds_poly_ownPlace_unsafeCell κ hres_uc hrl htrs hgp hadt
    (fun inner h => by cases h)
    hct hnone hnotBox huc hlay γt p cid bs

private theorem scUc_shr_eq
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (cid : CellId) (γ_sh : GName) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    (evalTyAppPreds κ (TyApp.ofPoly κ scUcU32Id)).shrPlace γt q p (.unsafeCellShr cid γ_sh) =
      iprop(∃ id off kind ba asz aal,
        ⌜scU32IntTy.size.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
        place_meta X86_64 p scU32Ty id off ∗
        alloc_info (T := X86_64) id kind ba asz aal ∗
        (if h : asz.bytesNat > 0 then
          alloc_alive_nat X86_64 id kind asz (.own q) (qp_nat_inv asz.bytesNat h)
            scU32IntTy.size.bytesNat
         else emp) ∗
        pcellInv (hlc := hlc) X86_64 id off scU32IntTy.size.bytesNat cid γ_sh ∗
        CancelableInvariant.own γ_sh q) := by
  intro κ
  have hres_uc := (scUcU32_resolve pc hpc (SemCtx.empty (GF := GF))).1
  have hrl : TyApp.resolveList? X86_64 pc κ [] true 64 = .ok [] := rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc κ [] = .ok [] := rfl
  have hgp : getPolyTy? pc.bundle scUcU32Id = .ok (.Adt scUcDeclId [scU32Id] [] []) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hadt : findAdt? pc.bundle scUcDeclId = .ok {
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } := by
    unfold findAdt?; rw [hpc]; rfl
  have hct : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := [], constArgs := [], traitArgs := [] } [] [] 63 = .ok ([], []) := rfl
  have hnone : (SemCtx.empty (T := X86_64) (GF := GF) (pc := pc)).adtEnv scUcDeclId = none := rfl
  have hnotBox : ({
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } : PolyAdtDecl).isBox = false := rfl
  have huc : ({
      id := scUcDeclId, name := "core::cell::UnsafeCell", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := true, isBox := false, kind := .Opaque } : PolyAdtDecl).isUnsafeCell = true := rfl
  have hlay : scU32Ty.layout? X86_64 = some (.Sized scU32IntTy.size scAl4) := rfl
  have hofp : TyApp.ofPoly κ scUcU32Id = .poly scUcU32Id [] [] [] := rfl
  rw [hofp]
  exact evalTyAppPreds_poly_shrPlace_unsafeCell κ hres_uc hrl htrs hgp hadt
    (fun inner h => by cases h)
    hct hnone hnotBox huc hlay γt q p cid γ_sh

private theorem scUc_agree_bs_body
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (E F : CoPset)
    (id : AllocId) (ba₂ : Address) (sz₂ : Size) (al₂ : Align)
    (cid : CellId) (bs' bs₁ : List ByteVal) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    pcellFrag cid (some bs₁) -∗
    stackSlotTok X86_64 id .Stack ba₂ sz₂ al₂ -∗
    ownValPlace κ γt (stackPlace id ba₂) scUcU32Id (.unsafeCell cid bs') -∗
    NaPool γt F -∗
      |={E}=>
        stackSlotTok X86_64 id .Stack ba₂ sz₂ al₂ ∗
        ownValPlace κ γt (stackPlace id ba₂) scUcU32Id (.unsafeCell cid bs') ∗
        NaPool γt F ∗
        ⌜bs' = bs₁⌝ ∗ pcellFrag cid (some bs₁) := by
  intro κ
  iintro Hfrag Hstok Hown_uc Hpool_in
  irevert Hown_uc
  rw [scUc_own_eq pc hpc γt (stackPlace id ba₂) cid bs']
  iintro ⟨%hlen', Hraw', Hauth', Hpark'⟩
  icases pcellAuth_frag_agree $$ Hauth' Hfrag with %heq_opt
  injection heq_opt with heq_bs
  imodintro
  isplitl [Hstok]; · iexact Hstok
  isplitr [Hpool_in Hfrag]
  · isplitr; · ipureintro; exact hlen'
    isplitl [Hraw']; · iexact Hraw'
    isplitl [Hauth']; · iexact Hauth'
    iexact Hpark'
  · isplitl [Hpool_in]; · iexact Hpool_in
    isplitr; · ipureintro; exact heq_bs
    iexact Hfrag

private theorem scUc_agree_bs
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (γf : GName) (E F : CoPset)
    (id : AllocId) (cid : CellId) (bs' bs₁ : List ByteVal) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    locOwn (GF := GF) γf (.alloc id) scUcU32Id (.unsafeCell cid bs') -∗
    pcellFrag cid (some bs₁) -∗
    LUpd κ γt γf E E F F
      (iprop(locOwn (GF := GF) γf (.alloc id) scUcU32Id (.unsafeCell cid bs') ∗
        ⌜bs' = bs₁⌝ ∗ pcellFrag cid (some bs₁))) := by
  intro κ
  iintro Hloc Hfrag
  iapply (lupd_loc_stack_acc_fixed κ γt γf id scUcU32Id
        (.unsafeCell cid bs') (.unsafeCell cid bs')
        (Q := iprop(⌜bs' = bs₁⌝ ∗ pcellFrag cid (some bs₁)))) $$ Hloc [Hfrag]
  iintro %ba₂ %sz₂ %al₂ %rty₂ _ Hstok Hown_uc Hpool_in
  iapply (scUc_agree_bs_body pc hpc γt E F id ba₂ sz₂ al₂ cid bs' bs₁) $$
    Hfrag Hstok Hown_uc Hpool_in

private theorem scUc_checkin_unshare
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (cid : CellId) (hsub_cid : ↑(pcellN .@ cid) ⊆ E)
    (id : AllocId) (ba : Address) (sz₀ : Size) (al₀ : Align)
    (id' : AllocId) (off : Offset) (kind : AllocationKind) (ba' : Address) (asz' : Size) (aal' : Align)
    (hpos_imp : scU32IntTy.size.bytesNat > 0 → asz'.bytesNat > 0)
    (ℓ : Loan) (γ_sh : GName) (p_uc : MrPlace) (bs₁ : List ByteVal)
    (henc : Ty.encode X86_64 scU32Ty (.Int 42) = .ret bs₁) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    alloc_info (T := X86_64) id .Stack ba sz₀ al₀ -∗
    (ℓ ↦addr p_uc) -∗
    place_meta X86_64 p_uc scU32Ty id' off -∗
    alloc_info (T := X86_64) id' kind ba' asz' aal' -∗
    (if h : asz'.bytesNat > 0 then
      alloc_alive_nat X86_64 id' kind asz' (.own (1 : Qp).half) (qp_nat_inv asz'.bytesNat h)
        scU32IntTy.size.bytesNat
     else emp) -∗
    pcellInv (hlc := hlc) X86_64 id' off scU32IntTy.size.bytesNat cid γ_sh -∗
    pcellCheckedOut (GF := GF) cid γ_sh (1 : Qp).half -∗
    alloc_slice_pts (T := X86_64) id' off (.own 1) bs₁ -∗
    loanShrAppTok κ γt (1 : Qp).half ℓ (TyApp.ofPoly κ scUcU32Id) (.unsafeCellShr cid γ_sh) -∗
    locOwn (GF := GF) γf (.alloc id) scUcU32Id (.loanShr ℓ (.unsafeCellShr cid γ_sh)) -∗
    LLBCFrame κ γt γf -∗
    NaPool γt F -∗
      |={E}=> ∃ bs' : List ByteVal,
        ⌜ShareRel (.unsafeCell cid bs') (.unsafeCellShr cid γ_sh) ∧ bs' = bs₁⌝ ∗
        locOwn (GF := GF) γf (.alloc id) scUcU32Id (.unsafeCell cid bs') ∗
        pcellFrag cid (some bs₁) ∗
        LLBCFrame κ γt γf ∗
        NaPool γt F := by
  intro κ
  have hsh := (scUcU32_resolve pc hpc (SemCtx.empty (GF := GF))).2
  have hofp : TyApp.ofPoly κ scUcU32Id = .poly scUcU32Id [] [] [] := rfl
  have hmask_eq : unshareMaskPoly κ SemCtxShareWf.empty scUcU32Id (.unsafeCellShr cid γ_sh) =
      ↑(pcellN .@ cid) :=
    scUcU32_unshareMask pc hpc (SemCtx.empty (GF := GF)) SemCtxShareWf.empty rfl cid γ_sh
  have hlen₁ : bs₁.length = scU32IntTy.size.bytesNat := scU32_encode42_len bs₁ henc
  iintro #Hinfo #Haddr_uc Hpm #Hinfo' Halive #HpcellInv Hco Hslice₁ Htok₂ Hloc₁ Hframe₁ Hpool₁
  imod pcell_checkin (T := X86_64) (E := E) (id := id') (off := off)
      (cid := cid) (γ_sh := γ_sh) (q := (1 : Qp).half)
      (bs' := bs₁) hsub_cid $$ HpcellInv %hlen₁ Hslice₁ Hco with
    ⟨Hfrag₁, Hcinv_half'⟩
  ihave Htok₁' : loanShrAppTok κ γt (1 : Qp).half ℓ (TyApp.ofPoly κ scUcU32Id)
      (.unsafeCellShr cid γ_sh) $$ [Hpm Halive Hcinv_half']
  · unfold loanShrAppTok
    iexists p_uc
    isplitr; · iexact Haddr_uc
    rw [scUc_shr_eq pc hpc γt (1 : Qp).half p_uc cid γ_sh]
    iexists id', off, kind, ba', asz', aal'
    isplitr; · ipureintro; exact hpos_imp
    iframe Hpm Hinfo' Halive HpcellInv Hcinv_half'
  ihave Htok_full : loanShrAppTok κ γt 1 ℓ (TyApp.ofPoly κ scUcU32Id)
      (.unsafeCellShr cid γ_sh) $$ [Htok₁' Htok₂]
  · iapply (loanShrAppTok_half κ SemCtxPredsWf.empty γt 1 ℓ
      (TyApp.ofPoly κ scUcU32Id) (.unsafeCellShr cid γ_sh)).mpr
    isplitl [Htok₁']; · iexact Htok₁'
    iexact Htok₂
  have hmask_sub : unshareMaskApp κ SemCtxShareWf.empty (TyApp.ofPoly κ scUcU32Id)
      (.unsafeCellShr cid γ_sh) 64 ⊆ E := by
    change unshareMaskPoly κ SemCtxShareWf.empty scUcU32Id (.unsafeCellShr cid γ_sh) ⊆ E
    rw [hmask_eq]
    exact hsub_cid
  ihave Hend_lupd : LUpd1 κ γt γf E F
      (iprop(∃ (v_ret v' : LLBCVal),
        ⌜ShareRel v_ret (.unsafeCellShr cid γ_sh) ∧
          setHole (.loanShr ℓ (.unsafeCellShr cid γ_sh)) [] v_ret = some v'⌝ ∗
        locOwn (GF := GF) γf (.alloc id) scUcU32Id v')) $$ [Hloc₁ Htok_full]
  · iapply (reorg_endSharedLoan κ SemCtxShareWf.empty γt γf
      (E := E) (F := F) (id := id) (pty := scUcU32Id) (v := .loanShr ℓ (.unsafeCellShr cid γ_sh))
      (baseAddr := ba) (sz₀ := sz₀) (al₀ := al₀)
      (hole := []) (t' := TyApp.ofPoly κ scUcU32Id) (p' := stackPlace id ba)
      (ℓ := ℓ) (snap := .unsafeCellShr cid γ_sh) (v_sh := .unsafeCellShr cid γ_sh)
      hsh hmask_sub
      (unshareStepsApp_eq_zero_of_shareStepsZero κ InstCtx.empty_shareStepsZero _ _ 64)) $$
      Hinfo [] Hloc₁ Htok_full
    iapply HasHolePlace_nil
  iunfold LUpd1 at Hend_lupd
  iunfold LUpd at Hend_lupd
  imod Hend_lupd $$ Hframe₁ Hpool₁ with
    ⟨Hframe₂, Hpool₂, %v_ret, %v'', ⟨%hrel₂, %hset₂⟩, Hloc₂⟩
  cases hrel₂ with
  | unsafeCell _ bs' _ =>
    simp only [setHole_nil, Option.some.injEq] at hset₂
    subst v''
    ihave Hchk := scUc_agree_bs pc hpc γt γf E F id cid bs' bs₁ $$ Hloc₂ Hfrag₁
    iunfold LUpd at Hchk
    imod Hchk $$ Hframe₂ Hpool₂ with ⟨Hframe₃, Hpool₃, Hloc₃, %heq_bs, Hfrag₁'⟩
    imodintro
    iexists bs'
    isplitr
    · ipureintro; exact ⟨.unsafeCell cid bs' γ_sh, heq_bs⟩
    · isplitl [Hloc₃]; · iexact Hloc₃
      isplitl [Hfrag₁']; · iexact Hfrag₁'
      isplitl [Hframe₃]; · iexact Hframe₃
      iexact Hpool₃

/-- Part 1c: Full VerusBelt `UnsafeCell<u32>` end-to-end lifecycle:
    1. Share via `reorg_create_shr_loan_cofinite` (producing `ShareRel (.unsafeCell cid bs₀) (.unsafeCellShr cid γ_sh)`
       and `unshareMaskPoly = ↑(pcellN .@ cid) ⊆ ↑syncN`).
    2. Split `loanShrAppTok` (`1/2 + 1/2`), open `pcellInv` via `pcell_checkout` (with `pcellFrag`),
       mutate the underlying `alloc_slice_pts` bytes from `bs₀` to `bs₁` (`42 : u32`), and close via `pcell_checkin`.
    3. Recombine `loanShrAppTok` and unshare via `reorg_endSharedLoan` at mask `E` (`↑(pcellN .@ cid) ⊆ E`)
       back to `locOwn γf (.alloc id) scUcU32Id (.unsafeCell cid bs')` with
       `ShareRel (.unsafeCell cid bs') (.unsafeCellShr cid γ_sh)` (and `bs' = bs₁`). -/
theorem showcase_unsafeCell_share_checkout_mutate_unshare
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (hsub : ↑syncN ⊆ E)
    (id : AllocId) (ba : Address) (sz₀ : Size) (al₀ : Align)
    (cid : CellId) (bs₀ bs₁ : List ByteVal)
    (henc : Ty.encode X86_64 scU32Ty (.Int 42) = .ret bs₁) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    alloc_info (T := X86_64) id .Stack ba sz₀ al₀ -∗
    locOwn (GF := GF) γf (.alloc id) scUcU32Id (.unsafeCell cid bs₀) -∗
    pcellFrag cid (some bs₀) -∗
    LLBCFrame κ γt γf -∗
    NaPool γt F -∗
      |={E}=> ∃ (γ_sh : GName) (id' : AllocId) (off : Offset),
        ⌜ShareRel (.unsafeCell cid bs₀) (.unsafeCellShr cid γ_sh) ∧
          unshareMaskPoly κ SemCtxShareWf.empty scUcU32Id (.unsafeCellShr cid γ_sh) = ↑(pcellN .@ cid)⌝ ∗
        place_meta X86_64 (stackPlace id ba) scU32Ty id' off ∗
        alloc_slice_pts (T := X86_64) id' off (.own 1) bs₀ ∗
        LLBCFrame κ γt γf ∗
        NaPool γt F ∗
        (alloc_slice_pts (T := X86_64) id' off (.own 1) bs₁ -∗
          LLBCFrame κ γt γf -∗
          NaPool γt F ={E}=∗
          ∃ bs' : List ByteVal,
            ⌜ShareRel (.unsafeCell cid bs') (.unsafeCellShr cid γ_sh) ∧ bs' = bs₁⌝ ∗
            locOwn (GF := GF) γf (.alloc id) scUcU32Id (.unsafeCell cid bs') ∗
            pcellFrag cid (some bs₁) ∗
            LLBCFrame κ γt γf ∗
            NaPool γt F) := by
  intro κ
  have hsh := (scUcU32_resolve pc hpc (SemCtx.empty (GF := GF))).2
  iintro #Hinfo Hloc Hfrag Hframe Hpool
  -- Step 1: Share via `reorg_create_shr_loan_cofinite`
  ihave Hcr_lupd : LUpd1 κ γt γf E F
      (iprop(∃ (ℓ : Loan) (v_sh v' : LLBCVal),
        ⌜ℓ ∉ ([] : List Loan) ∧ ShareRel (.unsafeCell cid bs₀) v_sh ∧
          setHole (.unsafeCell cid bs₀) [] (.loanShr ℓ v_sh) = some v'⌝ ∗
        (ℓ ↦addr stackPlace id ba) ∗
        locOwn (GF := GF) γf (.alloc id) scUcU32Id v' ∗
        loanShrAppTok κ γt 1 ℓ (TyApp.ofPoly κ scUcU32Id) v_sh)) $$ [Hloc]
  · iapply (reorg_create_shr_loan_cofinite κ SemCtxShareWf.empty γt γf
      (E := E) (F := F) (id := id) (pty := scUcU32Id) (v := .unsafeCell cid bs₀)
      (baseAddr := ba) (sz₀ := sz₀) (al₀ := al₀)
      (hole := []) (t' := TyApp.ofPoly κ scUcU32Id) (p' := stackPlace id ba)
      (v_sub := .unsafeCell cid bs₀) ([] : List Loan) hsh (by rfl) (by rfl)
      (shareStepsApp_eq_zero_of_shareStepsZero κ InstCtx.empty_shareStepsZero _ _ 64)) $$
      Hinfo [] Hloc
    iapply HasHolePlace_nil
  iunfold LUpd1 at Hcr_lupd
  iunfold LUpd at Hcr_lupd
  imod Hcr_lupd $$ Hframe Hpool with
    ⟨Hframe₁, Hpool₁, %ℓ, %v_sh, %v', ⟨_, %hrel₁, %hset⟩, #Haddr, Hloc₁, Htok⟩
  cases hrel₁ with
  | unsafeCell _ _ γ_sh =>
    simp only [setHole_nil, Option.some.injEq] at hset
    subst v'
    have hmask_eq : unshareMaskPoly κ SemCtxShareWf.empty scUcU32Id (.unsafeCellShr cid γ_sh) =
        ↑(pcellN .@ cid) :=
      scUcU32_unshareMask pc hpc (SemCtx.empty (GF := GF)) SemCtxShareWf.empty rfl cid γ_sh
    have hsub_cid : ↑(pcellN .@ cid) ⊆ E := CoPset.subseteq_trans (pcellN_cid_sub_syncN cid) hsub
    -- Step 2: Split `loanShrAppTok` (`1/2 + 1/2`), unpack `UnsafeCell` `shrPlace`, and `pcell_checkout`
    icases (loanShrAppTok_half κ SemCtxPredsWf.empty γt 1 ℓ
        (TyApp.ofPoly κ scUcU32Id) (.unsafeCellShr cid γ_sh)).mp $$ Htok with
      ⟨Htok₁, Htok₂⟩
    iunfold loanShrAppTok at Htok₁
    icases Htok₁ with ⟨%p_uc, #Haddr_uc, Hshr_uc⟩
    icases loanAddrTok_agree_wand $$ Haddr_uc Haddr with %hp_eq
    subst p_uc
    irevert Hshr_uc
    rw [scUc_shr_eq pc hpc γt (1 : Qp).half (stackPlace id ba) cid γ_sh]
    iintro Hshr_uc
    icases Hshr_uc with ⟨%id', %off, %kind, %ba', %asz', %aal', %hpos_imp, #Hpm, #Hinfo', Halive, #HpcellInv, Hcinv_half⟩
    imod pcell_checkout (T := X86_64) (E := E) (id := id') (off := off)
        (cid := cid) (γ_sh := γ_sh) (q := (1 : Qp).half)
        (bs := bs₀) hsub_cid $$ HpcellInv Hcinv_half Hfrag with
      ⟨%hlen₀, Hslice₀, Hco⟩
    imodintro
    iexists γ_sh, id', off
    isplitr
    · ipureintro
      exact ⟨.unsafeCell cid bs₀ γ_sh, hmask_eq⟩
    isplitr; · iexact Hpm
    isplitl [Hslice₀]; · iexact Hslice₀
    isplitl [Hframe₁]; · iexact Hframe₁
    isplitl [Hpool₁]; · iexact Hpool₁
    iintro Hslice₁ Hframe_in Hpool_in
    iapply (scUc_checkin_unshare pc hpc γt γf (E := E) (F := F) cid hsub_cid id ba sz₀ al₀
      id' off kind ba' asz' aal' hpos_imp ℓ γ_sh (stackPlace id ba) bs₁ henc) $$
      Hinfo Haddr_uc Hpm Hinfo' Halive HpcellInv Hco Hslice₁ Htok₂ Hloc₁ Hframe_in Hpool_in

end Part1UnsafeCellAndNaCInv

/-! ## Section 3: Part 2 — Structural `Box<T> : Sync` & Custom Open `SemAdtEntry` (`arcLikeEntry`) -/

section Part2BoxSyncAndOpenArc

private def scBoxU32Ty : Ty := .Ptr (.Box scU32Pointee)

private def scBoxU32Pointee : PointeeInfo := {
  layout := .Sized scSz8 scAl8
  inhabited := true
  unsafe_cells := .Sized []
  freeze := true
  unpin := true
}

private def scBoxU32Resolved : ResolvedTy :=
  { ty := scBoxU32Ty, pointee := scBoxU32Pointee, nominalKey := .box (.int scU32IntTy) none }

private theorem scGlobalAlloc_resolve_63 :
    MiniRust.Poly.resolvePoly? X86_64 showcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } scGlobalAllocId false 63 false false =
      .ok { ty := MiniRust.unitTy, pointee := scGlobalAllocPointee,
            nominalKey := .adt scGlobalAllocDeclId [] [] } := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? showcaseBundle scGlobalAllocId = .ok (.Adt scGlobalAllocDeclId [] [] []) := rfl
  have hadt : findAdt? showcaseBundle scGlobalAllocDeclId = .ok {
      id := scGlobalAllocDeclId, name := "alloc::alloc::Global", numTypeVars := 0, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := false, isBox := false, isGlobalAlloc := true,
      kind := .Opaque } := rfl
  have hlook : showcaseBundle.oracle.lookup? scGlobalAllocDeclId [] [] [] [] [] [] [] [] [] [] [] =
      some globalOracleEntry := by
    unfold LayoutOracle.lookup?
    have hfind : List.find? (fun e => OracleEntry.matchesKey e scGlobalAllocDeclId [] [] [] [] [] [] [] [] [] [] [])
        [ucOracleEntry, arcOracleEntry, globalOracleEntry] = some globalOracleEntry := by
      have hm0 : ucOracleEntry.matchesKey scGlobalAllocDeclId [] [] [] [] [] [] [] [] [] [] [] = false := by decide
      have hm1 : arcOracleEntry.matchesKey scGlobalAllocDeclId [] [] [] [] [] [] [] [] [] [] [] = false := by decide
      have hm2 : globalOracleEntry.matchesKey scGlobalAllocDeclId [] [] [] [] [] [] [] [] [] [] [] = true := by decide
      simp only [List.find?, hm0, hm1, hm2]
    change (match List.find? (fun e => OracleEntry.matchesKey e scGlobalAllocDeclId [] [] [] [] [] [] [] [] [] [] [])
        [ucOracleEntry, arcOracleEntry, globalOracleEntry] with
      | some e => some e | none => none) = some globalOracleEntry
    rw [hfind]
  rw [hget]
  dsimp only [bind, Except.bind]
  rw [hadt]
  dsimp only [bind, Except.bind]
  simp only [List.zipIdx, List.forIn_nil, Pure.pure, Except.pure, List.map,
    normNicheTrees, normDynAssocs, normDynAssocArgKeysList, normRawMarkers, List.all_nil, ↓reduceIte]
  rw [hlook]
  rfl

private theorem scU32_resolve_63_ff :
    MiniRust.Poly.resolvePoly? X86_64 showcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } scU32Id true 63 false false =
      .ok scU32Resolved := rfl

private theorem scBoxU32_resolve_raw :
    MiniRust.Poly.resolvePoly? X86_64 showcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } scBoxU32Id false 64 =
      .ok scBoxU32Resolved := by
  unfold MiniRust.Poly.resolvePoly?
  have hget_box : getPolyTy? showcaseBundle scBoxU32Id = .ok (.Box scU32Id (some scGlobalAllocId)) := rfl
  have hget_glob : getPolyTy? showcaseBundle scGlobalAllocId = .ok (.Adt scGlobalAllocDeclId [] [] []) := rfl
  have hadt_glob : findAdt? showcaseBundle scGlobalAllocDeclId = .ok {
      id := scGlobalAllocDeclId, name := "alloc::alloc::Global", numTypeVars := 0, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := false, isBox := false, isGlobalAlloc := true,
      kind := .Opaque } := rfl
  rw [hget_box]
  dsimp only [bind, Except.bind]
  rw [hget_glob]
  dsimp only
  simp only [hadt_glob]
  rw [scGlobalAlloc_resolve_63]
  dsimp only [Pure.pure, Except.pure, bind, Except.bind]
  simp only [hadt_glob]
  rw [scU32_resolve_63_ff]
  rfl

private theorem scU32_resolve_raw :
    MiniRust.Poly.resolvePoly? X86_64 showcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } scU32Id false 64 =
      .ok scU32Resolved := rfl

private theorem scBoxU32_resolve {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (sem : SemCtx X86_64 GF pc) :
    let κ : InstCtx X86_64 GF pc sem := InstCtx.empty
    TyApp.resolve? X86_64 pc κ (.poly scBoxU32Id [] [] []) false 64 =
      .ok scBoxU32Resolved ∧
    TyApp.resolve? X86_64 pc κ (.poly scU32Id [] [] []) false 64 =
      .ok scU32Resolved ∧
    ShareablePoly κ scBoxU32Id := by
  intro κ
  have hres_box : TyApp.resolve? X86_64 pc κ (.poly scBoxU32Id [] [] []) false 64 =
      .ok scBoxU32Resolved := by
    simp only [TyApp.resolve?, TyApp.resolveList?, TyApp.resolveTraitArgs?,
      bind, Except.bind, Pure.pure, Except.pure]
    rw [hpc]
    exact scBoxU32_resolve_raw
  have hres_u32 : TyApp.resolve? X86_64 pc κ (.poly scU32Id [] [] []) false 64 =
      .ok scU32Resolved := by
    simp only [TyApp.resolve?, TyApp.resolveList?, TyApp.resolveTraitArgs?,
      bind, Except.bind, Pure.pure, Except.pure]
    rw [hpc]
    exact scU32_resolve_raw
  have hgp_box : getPolyTy? pc.bundle scBoxU32Id = .ok (.Box scU32Id (some scGlobalAllocId)) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hgp_u32 : getPolyTy? pc.bundle scU32Id = .ok (.Int scU32IntTy) := by
    unfold getPolyTy?; rw [hpc]; rfl
  refine ⟨hres_box, hres_u32, ?_⟩
  unfold ShareablePoly TyApp.ofPoly
  have hκ : TyApp.poly scBoxU32Id (List.map TyApp.base (List.range κ.tyArgs.length)) κ.constArgs
      (List.map TraitArg.clause (List.range κ.traitArgs.length)) =
      .poly scBoxU32Id [] [] [] := rfl
  rw [hκ]
  refine ShareableApp.of_closed_set κ
    (fun t => t = .poly scBoxU32Id [] [] [] ∨ t = .poly scU32Id [] [] []) ?_ ?_ _ (Or.inl rfl)
  · intro t ht
    rcases ht with rfl | rfl
    · simp only [ShareableNode, ShareablePolyNode, hgp_box]; intro _ _; trivial
    · simp only [ShareableNode, ShareablePolyNode, hgp_u32]; intro _ _; trivial
  · intro t t' ht hstep
    rcases ht with rfl | rfl
    · generalize hteq : TyApp.poly scBoxU32Id [] [] [] = t0 at hstep
      cases hstep with
      | box hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
        exact Or.inr rfl
      | refMut hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | array hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | pattern hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | typeVar hgp' _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | traitType hgp' _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | adtAlias hgp' _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | adtBox hgp' _ _ _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | adtStruct hgp' _ _ _ _ _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
      | adtEnum hgp' _ _ _ _ _ _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_box] at hgp'; cases hgp'
    · generalize hteq : TyApp.poly scU32Id [] [] [] = t0 at hstep
      cases hstep with
      | refMut hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | box hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | array hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | pattern hgp' =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | typeVar hgp' _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | traitType hgp' _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | adtAlias hgp' _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | adtBox hgp' _ _ _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | adtStruct hgp' _ _ _ _ _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'
      | adtEnum hgp' _ _ _ _ _ _ _ _ _ _ =>
        simp only [TyApp.polyWith] at hteq; split at hteq <;> cases hteq
        rw [hgp_u32] at hgp'; cases hgp'

/-- Part 2a (P1 #3): Structural `Box<T> : Sync` whenever `T : Sync` (`IsSemSync I`),
    with **no** `IsSemSend I` assumption on `T`! Uses `ValSendSync.evalTyAppPreds_box_sync`. -/
theorem showcase_box_sync_without_send
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (sem : SemCtx X86_64 GF pc)
    (I : SemTyInterp X86_64 GF pc) (hNotPo : I.resolvedTy.isPointeeOnly = false)
    (hSync : IsSemSync I) :
    let κ : InstCtx X86_64 GF pc sem := { tyArgs := [I], constArgs := [], traitArgs := [] }
    IsPredsSync (evalTyAppPreds κ (.poly scBoxVarId [.base 0] [] [])) := by
  intro κ
  have hgp_box : getPolyTy? pc.bundle scBoxVarId = .ok (.Box scTypeVar0Id none) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hgp_tv : getPolyTy? pc.bundle scTypeVar0Id = .ok (.TypeVar 0 0) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have htv_sync : IsPredsSync (evalTyAppPreds κ (.poly scTypeVar0Id [.base 0] [] [])) := by
    intro γt₁ γt₂ q p v
    have hrl : TyApp.resolveList? X86_64 pc κ [.base 0] true 64 = .ok [I.resolvedTy] := by
      simp only [TyApp.resolveList?, TyApp.resolve?, bind, Except.bind, Pure.pure, Except.pure]
      have hget0 : κ.tyArgs[0]? = some I := rfl
      rw [hget0]
      simp [Bool.and_false]
    have htrs : TyApp.resolveTraitArgs? X86_64 pc κ [] = .ok [] := rfl
    have hres_tv : TyApp.resolve? X86_64 pc κ (.poly scTypeVar0Id [.base 0] [] []) false 64 =
        .ok I.resolvedTy := by
      simp only [TyApp.resolve?, hrl, htrs, bind, Except.bind]
      unfold MiniRust.Poly.resolvePoly?
      rw [hgp_tv]
      simp only [bind, Except.bind, Pure.pure, Except.pure, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, List.getElem?_cons_zero]
      cases hrt : I.resolvedTy
      simp only [hrt] at hNotPo
      simp only [hNotPo]
      rfl
    simp only [evalTyAppPreds_poly_shrPlace_typeVar κ hres_tv hrl htrs hgp_tv rfl,
      evalTyAppPreds_shrPlace]
    unfold evalShrPlace
    dsimp only [κ, List.getElem?_cons_zero]
    exact hSync γt₁ γt₂ q p v
  exact evalTyAppPreds_box_sync κ hgp_box htv_sync

/-- Part 2b: 0-step `Box` hole focusing (`ownValPlace_box_acc`, `shrValPlace_box_acc`),
    deep-freeze empty unshare mask (`unshareMaskPoly = ∅`), and 0-mask `ShareRel.box`
    share/unshare roundtrip on `Box<u32>`. -/
theorem showcase_box_hole_focus_and_share_unshare
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (γt : LLBCThreadId) (p p' : MrPlace) (n : Int) (u : LLBCVal) :
    let κ : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    (unshareMaskPoly κ SemCtxShareWf.empty scBoxU32Id (.box p' (.int n)) = ∅) ∧
    (ownValPlace κ γt p scBoxU32Id (.box p' (.int n)) ⊢@{IProp GF}
      ownValPlace κ γt p' scU32Id (.int n) ∗
      (ownValPlace κ γt p' scU32Id u -∗ ownValPlace κ γt p scBoxU32Id (.box p' u))) ∧
    (shrValPlace κ γt (1 : Qp).half p scBoxU32Id (.box p' (.int n)) ⊢@{IProp GF}
      shrValPlace κ γt (1 : Qp).half p' scU32Id (.int n) ∗
      (shrValPlace κ γt (1 : Qp).half p' scU32Id (.int n) -∗
        shrValPlace κ γt (1 : Qp).half p scBoxU32Id (.box p' (.int n)))) ∧
    (∀ F, ownValPlace κ γt p scBoxU32Id (.box p' (.int n)) ∗ NaPool γt F ⊢@{IProp GF}
      |={∅}=> ∃ v_sh v_ret,
        ⌜ShareRel (.box p' (.int n)) v_sh ∧ ShareRel v_ret v_sh⌝ ∗
        ownValPlace κ γt p scBoxU32Id v_ret ∗ NaPool γt F) := by
  intro κ
  have hres := scBoxU32_resolve pc hpc (SemCtx.empty (GF := GF))
  have hres_box : κ.resolvePoly? scBoxU32Id false 64 = .ok scBoxU32Resolved := by
    unfold InstCtx.resolvePoly?
    exact (TyApp.resolve?_ofPoly pc κ scBoxU32Id false 64).symm.trans hres.1
  have hgp_box : getPolyTy? pc.bundle scBoxU32Id = .ok (.Box scU32Id (some scGlobalAllocId)) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hgp_u32 : getPolyTy? pc.bundle scU32Id = .ok (.Int scU32IntTy) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hrl : TyApp.resolveList? X86_64 pc κ [] true 64 = .ok [] := rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc κ [] = .ok [] := rfl
  have hofp_box : TyApp.ofPoly κ scBoxU32Id = TyApp.polyWith true scBoxU32Id [] [] [] := rfl
  have hofp_u32 : TyApp.ofPoly κ scU32Id = TyApp.polyWith true scU32Id [] [] [] := rfl
  have hres_box' : TyApp.resolve? X86_64 pc κ (TyApp.polyWith true scBoxU32Id [] [] []) false 64 =
      .ok scBoxU32Resolved := hres.1
  have hres_u32' : TyApp.resolve? X86_64 pc κ (TyApp.polyWith true scU32Id [] [] []) false 64 =
      .ok scU32Resolved := hres.2.1
  have hmask : unshareMaskPoly κ SemCtxShareWf.empty scBoxU32Id (.box p' (.int n)) = ∅ := by
    unfold unshareMaskPoly
    rw [hofp_box, unshareMaskApp_box κ SemCtxShareWf.empty hres_box' hrl htrs hgp_box p' (.int n) 64]
    change unshareMaskApp κ SemCtxShareWf.empty (TyApp.polyWith true scU32Id [] [] []) (.int n) 64 = ∅
    exact unshareMaskApp_empty_of_prim κ SemCtxShareWf.empty hres_u32' hrl htrs hgp_u32
      (by simp) (.int n) 64
  refine ⟨hmask, ?_, ?_, ?_⟩
  · iintro Hown
    icases ownValPlace_box_acc κ hres_box hgp_box γt p p' (.int n) $$ Hown with ⟨Hin, Hcont⟩
    isplitl [Hin]; · iexact Hin
    iintro Hu
    iapply Hcont $$ Hu
  · exact shrValPlace_box_acc κ hres_box hgp_box γt (1 : Qp).half p p' (.int n)
  · intro F
    iintro ⟨Hown, Hpool⟩
    have hz_sh : shareStepsPoly κ scBoxU32Id (.box p' (.int n)) = 0 :=
      shareStepsPoly_eq_zero_of_shareStepsZero κ InstCtx.empty_shareStepsZero scBoxU32Id (.box p' (.int n))
    have hsh_step := shareValPlace κ SemCtxShareWf.empty scBoxU32Id hres.2.2 γt p (.box p' (.int n)) ∅ F
      (by rfl) (by rfl)
    rw [hz_sh] at hsh_step
    dsimp only [step_fupdN] at hsh_step
    imod hsh_step $$ [Hown Hpool] with ⟨%v_sh, %hrel₁, Hshr, Hpool'⟩
    · isplitl [Hown]; · iexact Hown
      iexact Hpool
    have hsub_empty : unshareMaskPoly κ SemCtxShareWf.empty scBoxU32Id v_sh ⊆ (∅ : CoPset) := by
      cases hrel₁ with
      | box hinner =>
        cases hinner with
        | int =>
          change unshareMaskPoly κ SemCtxShareWf.empty scBoxU32Id (.box p' (.int n)) ⊆ ∅
          rw [hmask]
    have hz_un : unshareStepsPoly κ scBoxU32Id v_sh = 0 :=
      unshareStepsPoly_eq_zero_of_shareStepsZero κ InstCtx.empty_shareStepsZero scBoxU32Id v_sh
    have hun_step := unshareValPlace κ SemCtxShareWf.empty scBoxU32Id hres.2.2 γt p v_sh ∅ F hsub_empty
    rw [hz_un] at hun_step
    dsimp only [step_fupdN] at hun_step
    imod hun_step $$ [Hshr Hpool'] with ⟨%v_ret, %hrel₂, Hown', Hpool''⟩
    · isplitl [Hshr]; · iexact Hshr
      iexact Hpool'
    imodintro
    iexists v_sh, v_ret
    isplitr
    · ipureintro; exact ⟨hrel₁, hrel₂⟩
    · isplitl [Hown']; · iexact Hown'
      iexact Hpool''

section OpenArcAdt

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [E_arc : ElemG GF ArcGhostF]

/-- Decode `AbsAux` for `arcLikeEntry`: `(γ_arc, (p_in, (n, hasOwn)))`. -/
def decodeArcAux : AbsAux → Option (GName × MrPlace × Int × Bool)
  | .pair (.gname γ_arc) (.pair (.place p_in) (.pair (.int n) (.bool hasOwn))) =>
    some (γ_arc, p_in, n, hasOwn)
  | _ => none

/-- Concretization for `arcLikeEntry`: connects `.adt (.ptr ptr) _` / `.adtShr (.ptr ptr) _`
    to `.Ptr ptr` and enforces `val_valid X86_64 pc.env (.Ptr ptr) rty.ty`. -/
def arcConcretizes (pc : ProgCtx X86_64) (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue) :
    IProp GF :=
  match v with
  | .adt (.ptr ptr) _ | .adtShr (.ptr ptr) _ =>
    iprop(⌜mv = .Ptr ptr⌝ ∗ val_valid X86_64 pc.env (.Ptr ptr) rty.ty)
  | _ => iprop(⌜False⌝)

instance instPersistentArcConcretizes (pc : ProgCtx X86_64) (rty : ResolvedTy)
    (v : LLBCVal) (mv : MrValue) : Persistent (PROP := IProp GF) (arcConcretizes pc rty v mv) := by
  unfold arcConcretizes
  cases v with
  | adt mv_in aux =>
    cases mv_in <;> dsimp only <;> infer_instance
  | adtShr mv_in aux =>
    cases mv_in <;> dsimp only <;> infer_instance
  | _ => dsimp only; infer_instance

omit [LLBCBaseGS GF] E_arc in
theorem arcConcretizes_valid (pc : ProgCtx X86_64) (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue) :
    arcConcretizes (GF := GF) pc rty v mv ⊢@{IProp GF} val_valid X86_64 pc.env mv rty.ty := by
  unfold arcConcretizes
  cases v with
  | adt mv_in _ =>
    cases mv_in with
    | ptr ptr =>
      iintro ⟨%hmv, #Hval⟩
      subst hmv
      iexact Hval
    | _ => iintro %h; cases h
  | adtShr mv_in _ =>
    cases mv_in with
    | ptr ptr =>
      iintro ⟨%hmv, #Hval⟩
      subst hmv
      iexact Hval
    | _ => iintro %h; cases h
  | _ => iintro %h; cases h

/-- Contractive `ownNoAddr` for `arcLikeEntry`:
    minimal synthetic conformance witness over any `GF` with `[ElemG GF ArcGhostF]`
    (such as `ArcShowcaseGF`):
    - holds `arcShare γ_arc 1` from user ghost slot `ArcGhostF`,
    - stores payload predicates strictly under `▷` (`P.shrPlace` at fraction `1`, plus
      `P.ownNoAddr` when `hasOwn = true`), making `arcLikeEntry` genuinely contractive and
      requiring `T : Send ∧ T : Sync` (`AdtSendSyncSpec.arc`). -/
def arcOwnNoAddr (pc : ProgCtx X86_64) (args : List (ResolvedTy × SemTyPreds GF))
    (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal) : IProp GF :=
  match args, v with
  | [(_, P)], .adt (.ptr ptr) aux =>
    match decodeArcAux aux with
    | some (γ_arc, p_in, n, hasOwn) =>
      iprop(val_valid X86_64 pc.env (.Ptr ptr) rty.ty ∗
        arcShare γ_arc 1 ∗
        ▷ (P.shrPlace γt 1 p_in (.int n) ∗
           (if hasOwn then P.ownNoAddr γt (.int n) else iprop(⌜True⌝))))
    | none => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

/-- `ownPlace` for `arcLikeEntry`, matching `SemAdtEntryOwnValWf` directly. -/
def arcOwnPlace (pc : ProgCtx X86_64) (args : List (ResolvedTy × SemTyPreds GF))
    (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) : IProp GF :=
  match v with
  | .bot => live_place_pts_uninit X86_64 pc.env p (.own 1) rty.ty
  | .loanMut ℓ => (ℓ ↦addr p)
  | .loanShr ℓ _ => (ℓ ↦addr p)
  | _ =>
    if v.hasOuterLoan then iprop(⌜False⌝)
    else iprop(∃ mv, live_place_pts X86_64 pc.env p (.own 1) mv rty.ty ∗
      arcConcretizes pc rty v mv ∗
      arcOwnNoAddr pc args rty γt v)

/-- Fractional `shrPlace` for `arcLikeEntry`:
    splits `live_place_pts ... (.own q)`, `arcShare γ_arc q` (from `ArcGhostF`),
    and `▷ P.shrPlace γt q p_in (.int n)`. -/
def arcShrPlace (pc : ProgCtx X86_64) (args : List (ResolvedTy × SemTyPreds GF))
    (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) : IProp GF :=
  if v.hasOuterLoan then iprop(⌜False⌝)
  else match args, v with
  | [(_, P)], .adtShr (.ptr ptr) aux =>
    match decodeArcAux aux with
    | some (γ_arc, p_in, n, _) =>
      iprop(live_place_pts X86_64 pc.env p (.own q) (.Ptr ptr) rty.ty ∗
        val_valid X86_64 pc.env (.Ptr ptr) rty.ty ∗
        arcShare γ_arc q ∗
        ▷ P.shrPlace γt q p_in (.int n))
    | none => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

/-- `mkPreds` for `arcLikeEntry`. -/
def arcMkPreds (pc : ProgCtx X86_64) (args : List (ResolvedTy × SemTyPreds GF))
    (_cs : List Int) (rty : ResolvedTy) : SemTyPreds GF where
  concretizes := arcConcretizes pc rty
  ownNoAddr := arcOwnNoAddr pc args rty
  ownPlace := arcOwnPlace pc args rty
  shrPlace := arcShrPlace pc args rty

private theorem arcMkPreds_contractive (pc : ProgCtx X86_64) :
    ∀ {n} {args₁ args₂ : List (ResolvedTy × SemTyPreds GF)} {cs rty},
      args₁.map (·.1) = args₂.map (·.1) →
      List.Forall₂ (fun a b => OFE.DistLater n a.2 b.2) args₁ args₂ →
      arcMkPreds (GF := GF) pc args₁ cs rty ≡{n}≡ arcMkPreds (GF := GF) pc args₂ cs rty := by
  intro n args₁ args₂ cs rty _ hfor
  rw [SemTyPreds.dist_iff]
  refine ⟨fun _ _ => OFE.Dist.rfl, ?_, ?_, ?_⟩
  · intro γt v
    cases hfor with
    | nil => rfl
    | @cons a₁ a₂ rest₁ rest₂ hP hnil =>
      cases hnil with
      | nil =>
        rcases a₁ with ⟨r₁, P₁⟩; rcases a₂ with ⟨r₂, P₂⟩
        unfold arcMkPreds arcOwnNoAddr
        cases v with
        | adt mv_in aux =>
          cases mv_in with
          | ptr ptr =>
            cases hdec : decodeArcAux aux with
            | none => simp only [hdec]; rfl
            | some cfg =>
              rcases cfg with ⟨γ_arc, p_in, m, hasOwn⟩
              simp only [hdec]
              refine sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
              refine (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist ?_
              intro k hk
              have hkP := SemTyPreds.dist_iff.mp (hP k hk)
              refine sep_ne.ne (hkP.2.2.2 γt 1 p_in (.int m)) ?_
              cases hasOwn
              · exact .rfl
              · exact hkP.2.1 γt (.int m)
          | _ => rfl
        | _ => rfl
      | cons _ _ => rfl
  · intro γt p v
    have hown : arcOwnNoAddr (GF := GF) pc args₁ rty γt v ≡{n}≡
        arcOwnNoAddr (GF := GF) pc args₂ rty γt v := by
      cases hfor with
      | nil => rfl
      | @cons a₁ a₂ rest₁ rest₂ hP hnil =>
        cases hnil with
        | nil =>
          rcases a₁ with ⟨r₁, P₁⟩; rcases a₂ with ⟨r₂, P₂⟩
          unfold arcOwnNoAddr
          cases v with
          | adt mv_in aux =>
            cases mv_in with
            | ptr ptr =>
              cases hdec : decodeArcAux aux with
              | none => simp only [hdec]; rfl
              | some cfg =>
                rcases cfg with ⟨γ_arc, p_in, m, hasOwn⟩
                simp only [hdec]
                refine sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                refine (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist ?_
                intro k hk
                have hkP := SemTyPreds.dist_iff.mp (hP k hk)
                refine sep_ne.ne (hkP.2.2.2 γt 1 p_in (.int m)) ?_
                cases hasOwn
                · exact .rfl
                · exact hkP.2.1 γt (.int m)
            | _ => rfl
          | _ => rfl
        | cons _ _ => rfl
    unfold arcMkPreds arcOwnPlace
    cases v <;> dsimp only
    all_goals try rfl
    all_goals
      split
      · rfl
      · exact Iris.BI.exists_ne fun _ => sep_ne.ne .rfl (sep_ne.ne .rfl hown)
  · intro γt q p v
    cases hfor with
    | nil => rfl
    | @cons a₁ a₂ rest₁ rest₂ hP hnil =>
      cases hnil with
      | nil =>
        rcases a₁ with ⟨r₁, P₁⟩; rcases a₂ with ⟨r₂, P₂⟩
        unfold arcMkPreds arcShrPlace
        dsimp only
        split
        · rfl
        · cases v with
          | adtShr mv_in aux =>
            cases mv_in with
            | ptr ptr =>
              cases hdec : decodeArcAux aux with
              | none => simp only [hdec]; rfl
              | some cfg =>
                rcases cfg with ⟨γ_arc, p_in, m, _⟩
                simp only [hdec]
                refine sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl ?_))
                refine (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist ?_
                intro k hk
                exact (SemTyPreds.dist_iff.mp (hP k hk)).2.2.2 γt q p_in (.int m)
            | _ => rfl
          | _ => rfl
      | cons _ _ => rfl

/-- Minimal synthetic `RegionProjSpec` for `arcLikeEntry` (`numRegions := 1`), projecting
    the `AbsVal.ptr ptr` carrier key and preserving key equality across `ShareRel.adt`. -/
def arcRegionProj (pc : ProgCtx X86_64) : RegionProjSpec GF (arcMkPreds pc) where
  numRegions := 1
  projKeyOf mv _ := mv
  shrProjKeyOf mv _ := mv
  adtProj _ _ _ _ _ key bv := iprop(⌜key = bv ∧ ∃ ptr, key = .ptr ptr⌝)
  forgetBackVal _ mv := mv
  hForget args _cs rty γt mv ownAux _E _ _ := by
    unfold arcMkPreds arcOwnNoAddr
    dsimp only
    iintro ⟨Hown, Hpool⟩
    cases args with
    | nil => icases Hown with %h; cases h
    | cons a rest =>
      cases rest with
      | cons _ _ => icases Hown with %h; cases h
      | nil =>
        cases mv with
        | ptr ptr =>
          imodintro
          simp only [List.range_succ, List.range_zero, List.nil_append]
          isplitr [Hpool]
          · ipureintro
            intro _ _ _
            exact ⟨trivial, ptr, rfl⟩
          · iexact Hpool
        | _ => icases Hown with %h; cases h
  hProjSend _ _ _ _ _ _ _ _ _ := BIBase.Entails.rfl

private theorem arcLike_ownPlace_bot (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (γt : LLBCThreadId) (p : MrPlace) :
    (arcMkPreds (GF := GF) pc args cs rty).ownPlace γt p .bot ⊣⊢@{IProp GF}
      live_place_pts_uninit X86_64 pc.env p (.own 1) rty.ty :=
  BIBase.BiEntails.rfl

private theorem arcLike_ownPlace_loanMut (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    (arcMkPreds (GF := GF) pc args cs rty).ownPlace γt p (.loanMut ℓ) ⊣⊢@{IProp GF} (ℓ ↦addr p) :=
  BIBase.BiEntails.rfl

private theorem arcLike_ownPlace_loanShr (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    (arcMkPreds (GF := GF) pc args cs rty).ownPlace γt p (.loanShr ℓ snap) ⊣⊢@{IProp GF} (ℓ ↦addr p) :=
  BIBase.BiEntails.rfl

private theorem arcLike_ownPlace_iff_ownVal (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) :
    (arcMkPreds (GF := GF) pc args cs rty).ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts X86_64 pc.env p (.own 1) mv rty.ty ∗
        arcConcretizes pc rty v mv ∗
        (arcMkPreds (GF := GF) pc args cs rty).ownNoAddr γt v) := by
  cases v with
  | bot => simp at hbot
  | loanMut _ => simp at hno
  | loanShr _ _ => simp at hno
  | _ =>
    unfold arcMkPreds arcOwnPlace
    simp only [hno, Bool.false_eq_true, ↓reduceIte]
    exact BIBase.BiEntails.rfl

private theorem arcLike_ownPlace_iff_ownVal_wf (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) :
    (arcMkPreds (GF := GF) pc args cs rty).ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts X86_64 pc.env p (.own 1) mv rty.ty ∗
        □ arcConcretizes pc rty v mv ∗
        val_valid X86_64 pc.env mv rty.ty ∗
        (arcMkPreds (GF := GF) pc args cs rty).ownNoAddr γt v) := by
  refine .trans (arcLike_ownPlace_iff_ownVal pc args cs rty γt p v hno hbot) ?_
  isplit
  · iintro ⟨%mv, Hpts, #Hconc, Hna⟩
    iexists mv
    isplitl [Hpts]; · iexact Hpts
    isplitr; · imodintro; iexact Hconc
    isplitr; · iapply arcConcretizes_valid $$ Hconc
    iexact Hna
  · iintro ⟨%mv, Hpts, #Hconc, _, Hna⟩
    iexists mv
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hconc
    iexact Hna

private theorem arcLike_shrPlace_fractional (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (hargs : ∀ arg ∈ args, ∀ γt p v,
      Fractional (PROP := IProp GF) (fun q => arg.2.shrPlace γt q p v))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => (arcMkPreds (GF := GF) pc args cs rty).shrPlace γt q p v) := by
  constructor
  intro q₁ q₂
  unfold arcMkPreds arcShrPlace
  dsimp only
  by_cases hno : v.hasOuterLoan = true
  · simp only [hno, ↓reduceIte]
    isplit
    · iintro %h; cases h
    · iintro ⟨%h, _⟩; ipureintro; exact h
  · have hno' : v.hasOuterLoan = false := Bool.eq_false_iff.mpr hno
    simp only [hno', Bool.false_eq_true, ↓reduceIte]
    cases args with
    | nil =>
      isplit
      · iintro %h; cases h
      · iintro ⟨%h, _⟩; ipureintro; exact h
    | cons a rest =>
      cases rest with
      | cons _ _ =>
        isplit
        · iintro %h; cases h
        · iintro ⟨%h, _⟩; ipureintro; exact h
      | nil =>
        cases v with
        | adtShr mv_in aux =>
          cases mv_in with
          | ptr ptr =>
            cases hdec : decodeArcAux aux with
            | none =>
              simp only [hdec]
              isplit
              · iintro %h; cases h
              · iintro ⟨%h, _⟩; ipureintro; exact h
            | some cfg =>
              rcases cfg with ⟨γ_arc, p_in, m, _⟩
              simp only [hdec]
              have hfa := hargs a List.mem_cons_self γt p_in (.int m)
              isplit
              · iintro ⟨Hpts, #Hval, Hsh, Hlat⟩
                ihave ⟨Hpts1, Hpts2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr ptr) rty.ty).mp $$ Hpts
                ihave ⟨Hsh1, Hsh2⟩ := (instFractionalArcShare (GF := GF) γ_arc).fractional q₁ q₂ |>.mp $$ Hsh
                ihave ⟨Hlat1, Hlat2⟩ :
                    iprop(▷ a.2.shrPlace γt q₁ p_in (.int m) ∗ ▷ a.2.shrPlace γt q₂ p_in (.int m)) $$ [Hlat]
                · iapply later_sep.mp
                  inext
                  iapply (hfa.fractional q₁ q₂).mp $$ Hlat
                isplitl [Hpts1 Hsh1 Hlat1]
                · isplitl [Hpts1]; · iexact Hpts1
                  isplitr; · iexact Hval
                  isplitl [Hsh1]; · iexact Hsh1
                  iexact Hlat1
                · isplitl [Hpts2]; · iexact Hpts2
                  isplitr; · iexact Hval
                  isplitl [Hsh2]; · iexact Hsh2
                  iexact Hlat2
              · iintro ⟨⟨Hpts1, #Hval, Hsh1, Hlat1⟩, ⟨Hpts2, _, Hsh2, Hlat2⟩⟩
                ihave Hpts : live_place_pts X86_64 pc.env p (.own (q₁ + q₂)) (.Ptr ptr) rty.ty $$ [Hpts1 Hpts2]
                · iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr ptr) rty.ty).mpr
                  isplitl [Hpts1]; · iexact Hpts1
                  iexact Hpts2
                ihave Hsh : arcShare (GF := GF) γ_arc (q₁ + q₂) $$ [Hsh1 Hsh2]
                · iapply ((instFractionalArcShare (GF := GF) γ_arc).fractional q₁ q₂).mpr
                  isplitl [Hsh1]; · iexact Hsh1
                  iexact Hsh2
                have Hsplit_eq :
                    iprop(▷ (a.2.shrPlace γt q₁ p_in (.int m) ∗ a.2.shrPlace γt q₂ p_in (.int m))) ⊢@{IProp GF}
                      iprop(▷ a.2.shrPlace γt (q₁ + q₂) p_in (.int m)) :=
                  later_mono (hfa.fractional q₁ q₂).mpr
                ihave Hlat_merged : iprop(▷ a.2.shrPlace γt (q₁ + q₂) p_in (.int m)) $$ [Hlat1 Hlat2]
                · iapply Hsplit_eq
                  iapply later_sep.mpr
                  isplitl [Hlat1]; · iexact Hlat1
                  iexact Hlat2
                isplitl [Hpts]; · iexact Hpts
                isplitr; · iexact Hval
                isplitl [Hsh]; · iexact Hsh
                iexact Hlat_merged
          | _ =>
            isplit
            · iintro %h; cases h
            · iintro ⟨%h, _⟩; ipureintro; exact h
        | _ =>
          isplit
          · iintro %h; cases h
          · iintro ⟨%h, _⟩; ipureintro; exact h

private theorem arcLike_share_keyed (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (E F : CoPset)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    (arcMkPreds (GF := GF) pc args cs rty).ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh,
        ⌜ShareRel v v_sh ∧
          (∀ mv ownAux shrAux, v = .adt mv ownAux → v_sh = .adtShr mv shrAux →
            (arcRegionProj (GF := GF) pc).numRegions ≠ 0 →
            (arcRegionProj (GF := GF) pc).shrProjKeyOf mv shrAux =
              (arcRegionProj (GF := GF) pc).projKeyOf mv ownAux)⌝ ∗
        (arcMkPreds (GF := GF) pc args cs rty).shrPlace γt 1 p v_sh ∗ NaPool γt F := by
  have houter := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hno
  iintro ⟨Hown, Hpool⟩
  icases (arcLike_ownPlace_iff_ownVal pc args cs rty γt p v houter hbot).mp $$ Hown with
    ⟨%mv, Hpts, #Hconc, Hna⟩
  cases args with
  | nil => irevert Hna; unfold arcMkPreds arcOwnNoAddr; iintro %h; cases h
  | cons a rest =>
    cases rest with
    | cons _ _ => irevert Hna; unfold arcMkPreds arcOwnNoAddr; iintro %h; cases h
    | nil =>
      cases v with
      | adt mv_in aux =>
        cases mv_in with
        | ptr ptr =>
          cases hdec : decodeArcAux aux with
          | none =>
            irevert Hna; unfold arcMkPreds arcOwnNoAddr; simp only [hdec]; iintro %h; cases h
          | some cfg =>
            rcases cfg with ⟨γ_arc, p_in, m, hasOwn⟩
            irevert Hna; unfold arcMkPreds arcOwnNoAddr; simp only [hdec]
            iintro ⟨#Hval, Hsh, Hlat⟩
            irevert Hconc; unfold arcConcretizes
            iintro ⟨%hmv, _⟩
            subst hmv
            ihave Hshr_lat : iprop(▷ a.2.shrPlace γt 1 p_in (.int m)) $$ [Hlat]
            · iapply (later_mono (P := iprop(a.2.shrPlace γt 1 p_in (.int m) ∗
                  if hasOwn then a.2.ownNoAddr γt (.int m) else iprop(⌜True⌝)))
                (Q := a.2.shrPlace γt 1 p_in (.int m))) $$ Hlat
              iintro ⟨Hp, _⟩
              iexact Hp
            imodintro
            iexists (.adtShr (.ptr ptr) aux)
            isplitr
            · ipureintro
              refine ⟨.adt (.ptr ptr) aux aux, ?_⟩
              intro mv' _ _ h1 h2 _
              cases h1; cases h2; rfl
            · isplitr [Hpool]
              · unfold arcShrPlace
                simp only [LLBCVal.hasOuterLoan, Bool.false_eq_true, ↓reduceIte, hdec]
                isplitl [Hpts]; · iexact Hpts
                isplitr; · iexact Hval
                isplitl [Hsh]; · iexact Hsh
                iexact Hshr_lat
              · iexact Hpool
        | _ => irevert Hna; unfold arcMkPreds arcOwnNoAddr; iintro %h; cases h
      | _ => irevert Hna; unfold arcMkPreds arcOwnNoAddr; iintro %h; cases h

private theorem arcLike_unshare_keyed (pc : ProgCtx X86_64)
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (γt : LLBCThreadId) (p : MrPlace) (v_sh : LLBCVal) (E F : CoPset) :
    (arcMkPreds (GF := GF) pc args cs rty).shrPlace γt 1 p v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v,
        ⌜ShareRel v v_sh ∧
          (∀ mv ownAux shrAux, v = .adt mv ownAux → v_sh = .adtShr mv shrAux →
            (arcRegionProj (GF := GF) pc).numRegions ≠ 0 →
            (arcRegionProj (GF := GF) pc).projKeyOf mv ownAux =
              (arcRegionProj (GF := GF) pc).shrProjKeyOf mv shrAux)⌝ ∗
        (arcMkPreds (GF := GF) pc args cs rty).ownPlace γt p v ∗ NaPool γt F := by
  iintro ⟨Hshr, Hpool⟩
  irevert Hshr
  unfold arcMkPreds arcShrPlace
  by_cases hno : v_sh.hasOuterLoan = true
  · simp only [hno, ↓reduceIte]; iintro %h; cases h
  · have hno' : v_sh.hasOuterLoan = false := Bool.eq_false_iff.mpr hno
    simp only [hno', Bool.false_eq_true, ↓reduceIte]
    cases args with
    | nil => iintro %h; cases h
    | cons a rest =>
      cases rest with
      | cons _ _ => iintro %h; cases h
      | nil =>
        cases v_sh with
        | adtShr mv_in aux =>
          cases mv_in with
          | ptr ptr =>
            cases hdec : decodeArcAux aux with
            | none => simp only [hdec]; iintro %h; cases h
            | some cfg =>
              rcases cfg with ⟨γ_arc, p_in, m, hasOwn⟩
              simp only [hdec]
              iintro ⟨Hpts, #Hval, Hsh, Hlat⟩
              let ownAux : AbsAux :=
                .pair (.gname γ_arc) (.pair (.place p_in) (.pair (.int m) (.bool false)))
              have hdec_own : decodeArcAux ownAux = some (γ_arc, p_in, m, false) := rfl
              imodintro
              iexists (.adt (.ptr ptr) ownAux)
              isplitr
              · ipureintro
                refine ⟨.adt (.ptr ptr) ownAux aux, ?_⟩
                intro mv' _ _ h1 h2 _
                cases h1; cases h2; rfl
              · isplitr [Hpool]
                · unfold arcOwnPlace
                  simp only [LLBCVal.hasOuterLoan, Bool.false_eq_true, ↓reduceIte]
                  iexists (.Ptr ptr)
                  isplitl [Hpts]; · iexact Hpts
                  isplitr
                  · unfold arcConcretizes
                    isplitr
                    · ipureintro; rfl
                    · iexact Hval
                  unfold arcOwnNoAddr
                  simp only [hdec_own, Bool.false_eq_true, ↓reduceIte]
                  isplitr; · iexact Hval
                  isplitl [Hsh]; · iexact Hsh
                  iapply (later_mono (P := a.2.shrPlace γt 1 p_in (.int m))
                    (Q := iprop(a.2.shrPlace γt 1 p_in (.int m) ∗ ⌜True⌝))) $$ Hlat
                  iintro Hp
                  isplitl [Hp]; · iexact Hp
                  ipureintro; trivial
                · iexact Hpool
          | _ => iintro %h; cases h
        | _ => iintro %h; cases h

/-- Conditional semantic `Send` for `arcLikeEntry` when `T : Send ∧ T : Sync`. -/
private theorem arcLike_send_at (pc : ProgCtx X86_64) {n : Nat}
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (hreq : AdtSendSyncSpec.arc.reqSend (args.map fun (_, P) => (IsPredsSendAt n P, IsPredsSyncAt n P))) :
    IsPredsSendAt n (arcMkPreds (GF := GF) pc args cs rty) := by
  rcases hreq with ⟨s, y, hlist, hs, hy⟩
  cases args with
  | nil => cases hlist
  | cons a rest =>
    cases rest with
    | cons _ _ => cases hlist
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hlist
      rcases hlist with ⟨rfl, rfl⟩
      have hna : ∀ γt₁ γt₂ v,
          EntailsAt n ((arcMkPreds (GF := GF) pc [a] cs rty).ownNoAddr γt₁ v)
            ((arcMkPreds (GF := GF) pc [a] cs rty).ownNoAddr γt₂ v) := by
        intro γt₁ γt₂ v
        unfold arcMkPreds arcOwnNoAddr
        dsimp only
        cases v with
        | adt mv_in aux =>
          cases mv_in with
          | ptr ptr =>
            cases hdec : decodeArcAux aux with
            | none => simp only [hdec]; exact EntailsAt.rfl
            | some cfg =>
              rcases cfg with ⟨γ_arc, p_in, m, hasOwn⟩
              simp only [hdec]
              refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)
              refine EntailsAt.later_of_lt fun k hk => ?_
              have hkle := Nat.le_of_lt hk
              refine EntailsAt.sep_mono ((hy.le hkle) γt₁ γt₂ 1 p_in (.int m)) ?_
              cases hasOwn
              · exact EntailsAt.rfl
              · exact (hs.le hkle).2 γt₁ γt₂ (.int m)
          | _ => exact EntailsAt.rfl
        | _ => exact EntailsAt.rfl
      refine ⟨fun γt₁ γt₂ p v => ?_, hna⟩
      unfold arcMkPreds arcOwnPlace
      cases v <;> dsimp only
      all_goals try exact EntailsAt.rfl
      all_goals
        split
        · exact EntailsAt.rfl
        · exact EntailsAt.exist_mono fun _ =>
            EntailsAt.sep_mono_right (EntailsAt.sep_mono_right (hna γt₁ γt₂ _))

/-- Conditional semantic `Sync` for `arcLikeEntry` when `T : Send ∧ T : Sync`. -/
private theorem arcLike_sync_at (pc : ProgCtx X86_64) {n : Nat}
    (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
    (hreq : AdtSendSyncSpec.arc.reqSync (args.map fun (_, P) => (IsPredsSendAt n P, IsPredsSyncAt n P))) :
    IsPredsSyncAt n (arcMkPreds (GF := GF) pc args cs rty) := by
  rcases hreq with ⟨s, y, hlist, _hs, hy⟩
  cases args with
  | nil => cases hlist
  | cons a rest =>
    cases rest with
    | cons _ _ => cases hlist
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hlist
      rcases hlist with ⟨rfl, rfl⟩
      intro γt₁ γt₂ q p v
      unfold arcMkPreds arcShrPlace
      dsimp only
      split
      · exact EntailsAt.rfl
      · cases v with
        | adtShr mv_in aux =>
          cases mv_in with
          | ptr ptr =>
            cases hdec : decodeArcAux aux with
            | none => simp only [hdec]; exact EntailsAt.rfl
            | some cfg =>
              rcases cfg with ⟨γ_arc, p_in, m, _⟩
              simp only [hdec]
              refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_))
              refine EntailsAt.later_of_lt fun k hk => ?_
              exact (hy.le (Nat.le_of_lt hk)) γt₁ γt₂ q p_in (.int m)
          | _ => exact EntailsAt.rfl
        | _ => exact EntailsAt.rfl

/-- Synthetic contractive `SemAdtEntry` conformance witness for `Arc`-like shared containers
    over any `GF` carrying `ArcGhostF` (`[ElemG GF ArcGhostF]`, e.g. `ArcShowcaseGF`). -/
def arcLikeEntry (pc : ProgCtx X86_64) : SemAdtEntry X86_64 GF pc where
  concretizes _ _ rty v mv := arcConcretizes pc rty v mv
  isContractive := true
  concretizes_persistent _ _ rty v mv _ := instPersistentArcConcretizes pc rty v mv
  concretizes_valid _ _ rty v mv _ _ _ := arcConcretizes_valid pc rty v mv
  concretizes_indep_of_contractive := fun _ {_ _ _ _} _ => rfl
  mkPreds := arcMkPreds pc
  mkPreds_concretizes _ _ _ := rfl
  mkPreds_ne := fun {n args₁ args₂ cs rty} htys hdist => by
    refine arcMkPreds_contractive pc htys ?_
    clear htys
    induction hdist with
    | nil => exact .nil
    | cons h _ ih => exact .cons (fun m hm => OFE.Dist.le h (Nat.le_of_lt hm)) ih
  mkPreds_contractive := fun _ {n args₁ args₂ cs rty} htys hdist =>
    arcMkPreds_contractive pc htys hdist
  mkInterp argInterps cs rty hwf hns :=
    let args := argInterps.map fun a => (a.resolvedTy, a.preds)
    {
      resolvedTy := rty
      tyWf := hwf
      isCycleStub_false := hns
      concretizes := (arcMkPreds pc args cs rty).concretizes
      ownNoAddr := (arcMkPreds pc args cs rty).ownNoAddr
      ownPlace := (arcMkPreds pc args cs rty).ownPlace
      shrPlace := (arcMkPreds pc args cs rty).shrPlace
      unshareMask _ := ∅
      unshareMask_sub _ := LawfulSet.empty_subset
      concretizes_persistent _ _ := instPersistentArcConcretizes pc rty _ _
      concretizes_valid := arcConcretizes_valid pc rty
      ownPlace_bot γt p _ := arcLike_ownPlace_bot pc args cs rty γt p
      ownPlace_loanMut := arcLike_ownPlace_loanMut pc args cs rty
      ownPlace_loanShr := arcLike_ownPlace_loanShr pc args cs rty
      ownPlace_iff_ownVal γt p v _ hno hbot _ _ :=
        arcLike_ownPlace_iff_ownVal pc args cs rty γt p v hno hbot
      shrPlace_fractional := arcLike_shrPlace_fractional pc args cs rty (by
        intro arg harg γt p v
        simp only [args, List.mem_map] at harg
        rcases harg with ⟨a, _, rfl⟩
        exact a.shrPlace_fractional γt p v)
      share_keyed γt p v E F hno hbot := by
        dsimp only [step_fupdN]
        iintro H
        imod (arcLike_share_keyed pc args cs rty γt p v E F hno hbot) $$ H with
          ⟨%v_sh, ⟨%hrel, _⟩, Hshr, Hpool⟩
        imodintro
        iexists v_sh
        isplitr; · ipureintro; exact hrel
        isplitl [Hshr]; · iexact Hshr
        iexact Hpool
      unshare_keyed γt p v_sh E F _ := by
        dsimp only [step_fupdN]
        iintro H
        imod (arcLike_unshare_keyed pc args cs rty γt p v_sh E F) $$ H with
          ⟨%v, ⟨%hrel, _⟩, Hown, Hpool⟩
        imodintro
        iexists v
        isplitr; · ipureintro; exact hrel
        isplitl [Hown]; · iexact Hown
        iexact Hpool
    }
  mkInterp_resolvedTy _ _ _ _ _ := rfl
  mkInterp_preds _ _ _ _ _ := rfl
  sendCond argInterps := ∃ I, argInterps = [I] ∧ IsSemSend I ∧ IsSemSync I
  syncCond argInterps := ∃ I, argInterps = [I] ∧ IsSemSend I ∧ IsSemSync I
  hSend argInterps cs rty hwf hns hcond := by
    rcases hcond with ⟨I, rfl, hs, hy⟩
    refine ⟨fun γt₁ γt₂ p v => entailsAt_iff_entails.mp fun n => ?_,
      fun γt₁ γt₂ v => entailsAt_iff_entails.mp fun n => ?_⟩
    · have h := (arcLike_send_at pc [((I.resolvedTy, I.preds))] cs rty
        ⟨_, _, rfl, (isPredsSend_iff_forall_at (P := I.preds)).mp hs n,
          (isPredsSync_iff_forall_at (P := I.preds)).mp hy n⟩).1 γt₁ γt₂ p v
      exact h
    · have h := (arcLike_send_at pc [((I.resolvedTy, I.preds))] cs rty
        ⟨_, _, rfl, (isPredsSend_iff_forall_at (P := I.preds)).mp hs n,
          (isPredsSync_iff_forall_at (P := I.preds)).mp hy n⟩).2 γt₁ γt₂ v
      exact h
  hSync argInterps cs rty hwf hns hcond := by
    rcases hcond with ⟨I, rfl, hs, hy⟩
    intro γt₁ γt₂ q p v
    exact entailsAt_iff_entails.mp fun n =>
      arcLike_sync_at pc [((I.resolvedTy, I.preds))] cs rty
        ⟨_, _, rfl, (isPredsSend_iff_forall_at (P := I.preds)).mp hs n,
          (isPredsSync_iff_forall_at (P := I.preds)).mp hy n⟩
        γt₁ γt₂ q p v
  regionProj := arcRegionProj pc

theorem arcLike_predsWf (pc : ProgCtx X86_64) :
    SemAdtEntryPredsWf (arcLikeEntry (GF := GF) pc) where
  mkPreds_ownPlace_iff_ownVal args cs rty _ γt p v _ hno hbot _ _ :=
    arcLike_ownPlace_iff_ownVal_wf pc args cs rty γt p v hno hbot
  mkPreds_shrPlace_fractional args cs rty hargs :=
    arcLike_shrPlace_fractional pc args cs rty hargs

theorem arcLike_ownValWf (pc : ProgCtx X86_64) :
    SemAdtEntryOwnValWf (arcLikeEntry (GF := GF) pc) :=
  SemAdtEntryOwnValWf.of_contractive _ (arcLike_predsWf pc) rfl

def arcLike_shareWf (pc : ProgCtx X86_64) :
    SemAdtEntryShareWf (arcLikeEntry (GF := GF) pc) where
  adtUnshareMask _ _ _ _ := ∅
  adtUnshareMask_sub _ _ _ _ := LawfulSet.empty_subset
  mkPreds_share_keyed args cs rty γt p v E F hno hbot := by
    have heff : (args.map fun (r, P) => (r, if (arcLikeEntry (GF := GF) pc).isContractive then P else P.later)) = args := by
      simp [arcLikeEntry]
    rw [heff]
    exact arcLike_share_keyed pc args cs rty γt p v E F hno hbot
  mkPreds_unshare_keyed args cs rty γt p v_sh E F _ := by
    have heff : (args.map fun (r, P) => (r, if (arcLikeEntry (GF := GF) pc).isContractive then P else P.later)) = args := by
      simp [arcLikeEntry]
    rw [heff]
    exact arcLike_unshare_keyed pc args cs rty γt p v_sh E F

theorem arcLike_sendSyncWf (pc : ProgCtx X86_64) :
    SemAdtEntrySendSyncWf (arcLikeEntry (GF := GF) pc) AdtSendSyncSpec.arc where
  mkPreds_send _ args cs rty hreq := arcLike_send_at pc args cs rty hreq
  mkPreds_sync _ args cs rty hreq := arcLike_sync_at pc args cs rty hreq

end OpenArcAdt

/-- Part 2c: Register `arcLikeEntry` at `scArcDeclId` over `ArcShowcaseGF := extendLLBCGF arcExtraGF`,
    discharging all semantic context obligations (`SemCtxOwnValWf`, `SemCtxShareWf`,
    and `SemCtxSendSyncWf` with `AdtSendSyncSpec.arc`). -/
theorem showcase_arc_semCtx_register {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) :
    let semArc : SemCtx X86_64 ArcShowcaseGF pc :=
      SemCtx.empty.register scArcDeclId (arcLikeEntry pc)
    let specArc : SemCtxSendSyncSpec :=
      SemCtxSendSyncSpec.empty.register scArcDeclId AdtSendSyncSpec.arc
    SemCtxOwnValWf semArc ∧
    Nonempty (SemCtxShareWf semArc) ∧
    SemCtxSendSyncWf semArc specArc := by
  intro semArc specArc
  refine ⟨?_, ⟨?_⟩, ?_⟩
  · intro declId e he
    dsimp only [semArc, SemCtx.register] at he
    split at he
    · cases he; exact arcLike_ownValWf pc
    · cases he
  · intro declId e he
    dsimp only [semArc, SemCtx.register] at he
    split at he
    · cases he; exact arcLike_shareWf pc
    · cases he
  · intro declId e aspec he hsp
    dsimp only [semArc, SemCtx.register] at he
    dsimp only [specArc, SemCtxSendSyncSpec.register] at hsp
    split at he
    · cases he
      rename_i hbeq
      simp only [hbeq, ↓reduceIte] at hsp
      cases hsp
      exact arcLike_sendSyncWf pc
    · cases he

private def scArcU32Resolved : ResolvedTy :=
  { ty := scRawPtrI32Ty, pointee := scArcU32Pointee, nominalKey := .adt scArcDeclId [.int scU32IntTy] [] }

private theorem scArc_match0 :
    arcOracleEntry.matchesKey scArcDeclId [scU32Ty] [] [scU32Pointee] [] [false]
      [] [[]] [[]] [[]] [.int scU32IntTy] [] = true := by
  unfold OracleEntry.matchesKey arcOracleEntry
  simp only [scU32Ty_beq_list, scArcDeclId, scU32Pointee, scSz4, scAl4]
  decide

private theorem scArc_lookup :
    showcaseBundle.oracle.lookup? scArcDeclId [scU32Ty] [] [scU32Pointee] [] [false]
      [] [[]] [[]] [[]] [.int scU32IntTy] [] =
      some arcOracleEntry := by
  unfold LayoutOracle.lookup?
  have hm0 : ucOracleEntry.matchesKey scArcDeclId [scU32Ty] [] [scU32Pointee] [] [false]
      [] [[]] [[]] [[]] [.int scU32IntTy] [] = false := by decide
  change (match List.find? (fun e => OracleEntry.matchesKey e scArcDeclId [scU32Ty] [] [scU32Pointee] [] [false]
      [] [[]] [[]] [[]] [.int scU32IntTy] [])
      [ucOracleEntry, arcOracleEntry, globalOracleEntry] with
    | some e => some e | none => _) = some arcOracleEntry
  simp only [List.find?, hm0, scArc_match0]

private theorem scArcU32_resolve_raw :
    MiniRust.Poly.resolvePoly? X86_64 showcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } scArcU32Id false 64 =
      .ok scArcU32Resolved := by
  unfold MiniRust.Poly.resolvePoly?
  have hget0 : getPolyTy? showcaseBundle scArcU32Id = .ok (.Adt scArcDeclId [scU32Id] [] []) := rfl
  have hadt0 : findAdt? showcaseBundle scArcDeclId = .ok {
      id := scArcDeclId, name := "alloc::sync::Arc", numTypeVars := 1, numConstVars := 0,
      numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Opaque } := rfl
  have hpo : showcaseBundle.hasPointeeOnly = false := rfl
  rw [hget0]
  dsimp only [bind, Except.bind]
  rw [hadt0]
  dsimp only [bind, Except.bind]
  simp only [adtUsesTypeVarByValue, List.zipIdx, List.forIn_cons, List.forIn_nil,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.or_self]
  rw [hpo]
  rw [show ∀ b : Bool, (true && false && b) = false from fun _ => rfl]
  rw [scU32_resolve_63]
  dsimp only [Pure.pure, Except.pure, List.nil_append, bind, Except.bind, List.map]
  erw [scArc_lookup]
  rfl

private theorem scArcU32_res {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle)
    (sem : SemCtx X86_64 GF pc) :
    let κ : InstCtx X86_64 GF pc sem := InstCtx.empty
    TyApp.resolve? X86_64 pc κ (.poly scArcU32Id [] [] []) false 64 =
      .ok scArcU32Resolved := by
  intro κ
  simp only [TyApp.resolve?, TyApp.resolveList?, TyApp.resolveTraitArgs?,
    bind, Except.bind, Pure.pure, Except.pure]
  rw [hpc]
  exact scArcU32_resolve_raw

/-- Part 2d: Concrete non-vacuous instantiation of `evalTyAppPreds` on `scArcU32Id` (`Arc<u32>`)
    under `semArc := SemCtx.empty.register scArcDeclId (arcLikeEntry pc)`:
    shows both `.ownPlace` and `.shrPlace` evaluate through `arcLikeEntry.mkPreds` on concrete `u32`
    and satisfy `IsPredsSend` and `IsPredsSync`. -/
theorem showcase_arc_u32_evalTyAppPreds {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hpc : pc.bundle = showcaseBundle) :
    let semArc : SemCtx X86_64 ArcShowcaseGF pc :=
      SemCtx.empty.register scArcDeclId (arcLikeEntry pc)
    let κ : InstCtx X86_64 ArcShowcaseGF pc semArc := InstCtx.empty
    let u32App : TyApp := .polyNoTrees scU32Id [] [] []
    let u32Preds : SemTyPreds ArcShowcaseGF :=
      { evalTyAppPreds κ u32App with concretizes := concretizesApp κ u32App }
    (∀ γt p v, v ≠ .bot → v.hasOuterLoan = false →
      (evalTyAppPreds κ (.poly scArcU32Id [] [] [])).ownPlace γt p v =
        arcOwnPlace pc [(scU32Resolved, u32Preds)] scArcU32Resolved γt p v) ∧
    (∀ γt q p v,
      (evalTyAppPreds κ (.poly scArcU32Id [] [] [])).shrPlace γt q p v =
        arcShrPlace pc [(scU32Resolved, u32Preds)] scArcU32Resolved γt q p v) ∧
    IsPredsSend (evalTyAppPreds κ (.poly scArcU32Id [] [] [])) ∧
    IsPredsSync (evalTyAppPreds κ (.poly scArcU32Id [] [] [])) := by
  intro semArc κ u32App u32Preds
  have hres_arc := scArcU32_res pc hpc semArc
  have hrl : TyApp.resolveList? X86_64 pc κ [] true 64 = .ok [] := rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc κ [] = .ok [] := rfl
  have hgp_arc : getPolyTy? pc.bundle scArcU32Id = .ok (.Adt scArcDeclId [scU32Id] [] []) := by
    unfold getPolyTy?; rw [hpc]; rfl
  have hgp_u32 : getPolyTy? pc.bundle scU32Id = .ok (.Int scU32IntTy) := by
    unfold getPolyTy?; rw [hpc]; rfl
  let arcDecl : PolyAdtDecl := {
    id := scArcDeclId, name := "alloc::sync::Arc", numTypeVars := 1, numConstVars := 0,
    numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Opaque }
  have hadt : findAdt? pc.bundle scArcDeclId = .ok arcDecl := by
    unfold findAdt?; rw [hpc]; rfl
  have hct : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := [], constArgs := [], traitArgs := [] } [] [] 63 = .ok ([], []) := rfl
  have hent : semArc.adtEnv scArcDeclId = some (arcLikeEntry pc) := rfl
  have hsub_apps : mkAdtSubApps pc.bundle arcDecl [scU32Id] [] [] [] = [u32App] := by
    have hpo : pc.bundle.hasPointeeOnly = false := by rw [hpc]; rfl
    simp [mkAdtSubApps, arcDecl, hpo, TyApp.polyWith, u32App]
  have hres_u32_t : TyApp.resolve? X86_64 pc κ u32App true 64 = .ok scU32Resolved := by
    simp only [u32App, TyApp.resolve?, TyApp.resolveList?, TyApp.resolveTraitArgs?,
      bind, Except.bind, Pure.pure, Except.pure]
    rw [hpc]; rfl
  have hres_u32_f : TyApp.resolve? X86_64 pc κ u32App false 64 = .ok scU32Resolved := by
    simp only [u32App, TyApp.resolve?, TyApp.resolveList?, TyApp.resolveTraitArgs?,
      bind, Except.bind, Pure.pure, Except.pure]
    rw [hpc]; rfl
  have hsub_res : TyApp.resolveList? X86_64 pc κ
      (mkAdtSubApps pc.bundle arcDecl [scU32Id] [] [] []) true 64 = .ok [scU32Resolved] := by
    rw [hsub_apps]
    simp only [TyApp.resolveList?, hres_u32_t, bind, Except.bind, Pure.pure, Except.pure]
  have harg_preds : ((mkAdtSubApps pc.bundle arcDecl [scU32Id] [] [] []).zip [scU32Resolved]).map
      (fun (a, r) =>
        (r, if (arcLikeEntry (GF := ArcShowcaseGF) pc).isContractive
            then { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
            else { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a })) =
      [(scU32Resolved, u32Preds)] := by
    rw [hsub_apps]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γt p v hne hno
    have h := evalTyAppPreds_poly_ownPlace_customAdt κ hres_arc hrl htrs hgp_arc hadt
      (fun inner hk => by cases hk) hct hent hsub_res γt p hne hno
    dsimp only at h
    rw [harg_preds] at h
    exact h
  · intro γt q p v
    have h := evalTyAppPreds_poly_shrPlace_customAdt κ hres_arc hrl htrs hgp_arc hadt
      (fun inner hk => by cases hk) hct hent hsub_res γt q p v
    dsimp only at h
    rw [harg_preds] at h
    exact h
  · let specArc : SemCtxSendSyncSpec :=
      SemCtxSendSyncSpec.empty.register scArcDeclId AdtSendSyncSpec.arc
    have hspecWf := (showcase_arc_semCtx_register pc).2.2
    have hspec_arc : specArc.adtSpec scArcDeclId = some AdtSendSyncSpec.arc := rfl
    have hsub_true : mkAdtSubApps pc.bundle arcDecl [scU32Id] [] [] [] true = [u32App] := hsub_apps
    have hu32_send : TyAppSend κ specArc (TyApp.polyWith false scU32Id [] [] []) :=
      tyAppSend_prim_polyWith hres_u32_f hrl htrs hgp_u32 (by simp)
    have hu32_sync : TyAppSync κ specArc (TyApp.polyWith false scU32Id [] [] []) :=
      tyAppSync_prim_polyWith hres_u32_f hrl htrs hgp_u32 (by simp)
    have harc_send : TyAppSend κ specArc (.poly scArcU32Id [] [] []) := by
      refine tyAppSend_adt_custom hres_arc hrl htrs hgp_arc hadt hct (fun _ hk => by cases hk) hent hspec_arc ?_
      rw [hsub_true]
      exact ⟨_, _, rfl, hu32_send, hu32_sync⟩
    exact evalTyAppPreds_send κ hspecWf harc_send
  · let specArc : SemCtxSendSyncSpec :=
      SemCtxSendSyncSpec.empty.register scArcDeclId AdtSendSyncSpec.arc
    have hspecWf := (showcase_arc_semCtx_register pc).2.2
    have hspec_arc : specArc.adtSpec scArcDeclId = some AdtSendSyncSpec.arc := rfl
    have hsub_true : mkAdtSubApps pc.bundle arcDecl [scU32Id] [] [] [] true = [u32App] := hsub_apps
    have hu32_send : TyAppSend κ specArc (TyApp.polyWith false scU32Id [] [] []) :=
      tyAppSend_prim_polyWith hres_u32_f hrl htrs hgp_u32 (by simp)
    have hu32_sync : TyAppSync κ specArc (TyApp.polyWith false scU32Id [] [] []) :=
      tyAppSync_prim_polyWith hres_u32_f hrl htrs hgp_u32 (by simp)
    have harc_sync : TyAppSync κ specArc (.poly scArcU32Id [] [] []) := by
      refine tyAppSync_adt_custom hres_arc hrl htrs hgp_arc hadt hct (fun _ hk => by cases hk) hent hspec_arc ?_
      rw [hsub_true]
      exact ⟨_, _, rfl, hu32_send, hu32_sync⟩
    exact evalTyAppPreds_sync κ hspecWf harc_sync

end Part2BoxSyncAndOpenArc

/-! ## Section 4: Part 3 — Safe + Unsafe Linking & Multi-Threaded Open-`GF` Adequacy -/

section Part3SafeUnsafeLinkAndAdequacy

section Part3Helpers

abbrev scQ2 : Qp := (1 : Qp).half
abbrev scQ1 : Qp := scQ2.half
abbrev scQ3 : Qp := scQ2 + scQ1

private theorem scQ1_add_q1 : scQ1 + scQ1 = scQ2 := Qp.half_add_half scQ2
private theorem scQ2_add_q2 : scQ2 + scQ2 = (1 : Qp) := Qp.half_add_half 1
private theorem scQ3_add_q1 : scQ3 + scQ1 = (1 : Qp) := by
  have h1 : scQ3 + scQ1 = scQ2 + (scQ1 + scQ1) :=
    Subtype.ext (Rat.add_assoc scQ2.1 scQ1.1 scQ1.1)
  rw [h1, scQ1_add_q1, scQ2_add_q2]

private theorem scQ1_pos : 0 < scQ1.val := scQ1.2

private theorem scWidePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf
  rfl

private theorem scU32Ty_layout : scU32Ty.layout? X86_64 = some (.Sized scSz4 scAl4) := rfl
private theorem scI32Ty_layout : scI32Ty.layout? X86_64 = some (.Sized scSz4 scAl4) := rfl
private theorem scRawPtrI32Ty_layout : scRawPtrI32Ty.layout? X86_64 = some (.Sized scSz8 scAl8) := rfl
private theorem scFnPtrTy_layout : scFnPtrTy.layout? X86_64 = some (.Sized scSz8 scAl8) := rfl
private theorem scUnitTy_layout : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl

private theorem scI32Ty_layout_itree :
    Ty.layout X86_64 scI32Ty = ITree.ret (.Sized scSz4 scAl4) := rfl

private theorem scSz4_valid : Target.validSize X86_64 scSz4 = true := by decide
private theorem scSz8_valid : Target.validSize X86_64 scSz8 = true := by decide
private theorem scSz0_valid : Target.validSize X86_64 Size.ZERO = true := by decide
private theorem scSz4_align : Align.fromBytes scSz4.bytes = some scAl4 := rfl
private theorem scSz4_atomic : ¬scSz4 > Target.maxAtomicSize X86_64 := by decide

private theorem scU32Ty_wf (prog : Program) : scU32Ty.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf scU32Ty scU32IntTy IntType.checkWf
  rfl

private theorem scI32Ty_wf (prog : Program) : scI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf scI32Ty scI32IntTy IntType.checkWf
  rfl

private theorem scRawPtrI32Ty_wf (prog : Program) : scRawPtrI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf scRawPtrI32Ty PtrType.checkWf
  rfl

private theorem scFnPtrTy_wf (prog : Program) : scFnPtrTy.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf scFnPtrTy PtrType.checkWf
  rfl

private theorem scUnitTy_wf (prog : Program) : MiniRust.unitTy.Wf X86_64 prog := by
  rw [Ty.Wf, Ty.checkWf.eq_def]
  rfl

private theorem scI32Ty_noSafePtrs : scI32Ty.hasNoSafePtrs = true := by
  rw [Ty.hasNoSafePtrs.eq_def]; rfl
private theorem scU32Ty_noSafePtrs : scU32Ty.hasNoSafePtrs = true := by
  rw [Ty.hasNoSafePtrs.eq_def]; rfl
private theorem scRawPtrI32Ty_noSafePtrs : scRawPtrI32Ty.hasNoSafePtrs = true := by
  rw [Ty.hasNoSafePtrs.eq_def]; rfl
private theorem scUnitTy_noSafePtrs : MiniRust.unitTy.hasNoSafePtrs = true := by
  unfold MiniRust.unitTy Ty.hasNoSafePtrs
  rw [Ty.hasNoSafePtrsFields.eq_def]

private theorem scI32_canRep_0 : scI32IntTy.canRepresent 0 = true := by decide
private theorem scI32_canRep_1 : scI32IntTy.canRepresent 1 = true := by decide
private theorem scI32_canRep_2 : scI32IntTy.canRepresent 2 = true := by decide
private theorem scI32_canRep_3 : scI32IntTy.canRepresent 3 = true := by decide
private theorem scU32_canRep_1 : scU32IntTy.canRepresent 1 = true := by decide

private theorem scLivePlace_unit_of_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) :
    live_place_pts_uninit X86_64 env p (.own 1) MiniRust.unitTy ⊢@{IProp GF}
      live_place_pts X86_64 env p (.own 1) unitValue MiniRust.unitTy := by
  iintro Hun
  icases live_place_pts_uninit_acc_write env p (.own 1) MiniRust.unitTy $$ Hun with ⟨Hun_raw, Hwrite⟩
  ihave Hpts := (place_pts_unit X86_64 env p (.own 1) (.own 1)).mp $$ Hun_raw
  ihave Hw := BI.and_elim_l $$ Hwrite
  iapply Hw $$ %unitValue Hpts

private theorem scValValid_int {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int) (it : IntType) (hcan : it.canRepresent i = true) :
    (emp : IProp GF) ⊢@{IProp GF} val_valid X86_64 env (.Int i) (.Int it) := by
  iintro _
  unfold val_valid
  ipureintro
  exact hcan

private theorem scValValid_rawPtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢@{IProp GF} val_valid X86_64 env (.Ptr (ptr.widen none)) scRawPtrI32Ty := by
  iintro _
  unfold val_valid scRawPtrI32Ty ptr_valid PtrType.safePointee PtrType.metaKind
  dsimp only
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; trivial
  itrivial

private theorem scLivePlace_rawPtr_valid {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac) (ptr : MrThinPtr) :
    live_place_pts X86_64 env p dq (.Ptr (ptr.widen none)) scRawPtrI32Ty ⊢@{IProp GF}
      val_valid X86_64 env (.Ptr (ptr.widen none)) scRawPtrI32Ty ∗
      live_place_pts X86_64 env p dq (.Ptr (ptr.widen none)) scRawPtrI32Ty := by
  iintro Hpts
  icases live_place_pts_decode env p dq (.Ptr (ptr.widen none)) scRawPtrI32Ty $$ Hpts with
    ⟨%bs, %hdec, Hraw, Hv⟩
  have hpers : Persistent (PROP := IProp GF)
      (val_valid X86_64 env (.Ptr (ptr.widen none)) scRawPtrI32Ty) := by
    unfold val_valid scRawPtrI32Ty ptr_valid PtrType.safePointee PtrType.metaKind
    dsimp only
    infer_instance
  icases Hv with ⟨#Hv⟩
  isplitr; · iexact Hv
  unfold live_place_pts
  iexists bs
  isplitr; · ipureintro; exact hdec
  iframe Hraw Hv

private theorem sc_lstmt_storageLive {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (init : List (StackFrame (BasicMem X86_64)))
    (frame : StackFrame (BasicMem X86_64)) (loc : LocalName) (ty : Ty)
    (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? X86_64 = some (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize X86_64 size = true) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self (.StorageLive loc)
        (fun th' => iprop(∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          stackSlotTok X86_64 id .Stack addr size align ∗
          live_place_pts_uninit X86_64 pc.env
            { ptr := ({ addr := addr, provenance := some (id, ()) } :
                ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty)) := by
  unfold LStmtWP
  iintro _ Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_live (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    self pc.env init frame loc ty size align locals' hstack hfty hlay_opt hrem hsz $$ []
  · itrivial
  iapply wpi_wand $$ Hsl
  iintro %th' Hpost
  iframe Hframe Hpool Hpost

private theorem sc_lstmt_storageDead_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (init : List (StackFrame (BasicMem X86_64)))
    (frame : StackFrame (BasicMem X86_64)) (loc : LocalName) (ty : Ty)
    (size : Size) (align : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? X86_64 = some (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok X86_64 id .Stack ptr.addr size align ∗
      live_place_pts X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self (.StorageDead loc)
        (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  unfold LStmtWP
  iintro ⟨Htok, Hpts⟩ Hframe Hpool
  ihave Hsd := iwp_evalStatement_storageDead_live (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    self pc.env init frame loc ty size align ptr locals' id v hstack hfty hlay_opt hrem hprov $$
    [Htok Hpts]
  · iframe Htok Hpts
  iapply wpi_wand $$ Hsd
  iintro %th' %hth
  iframe Hframe Hpool
  ipureintro; exact hth

private theorem sc_perm_cons_extract_middle {α : Type} {x : α} {l rest : List α}
    (hperm : List.Perm l (x :: rest)) :
    ∃ pref suff, l = pref ++ x :: suff ∧ List.Perm (pref ++ suff) rest := by
  have hx : x ∈ l := hperm.symm.subset (List.mem_cons_self ..)
  rcases List.append_of_mem hx with ⟨pref, suff, rfl⟩
  refine ⟨pref, suff, rfl, ?_⟩
  exact (List.perm_cons x).mp ((List.perm_middle (a := x) (l₁ := pref) (l₂ := suff)).symm.trans hperm)

private theorem sc_perm_two_cases {α : Type} {l : List α} {a b : α} (h : l.Perm [a, b]) :
    l = [a, b] ∨ l = [b, a] := by
  have hlen : l.length = 2 := h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
  have hm : x ∈ [a, b] := h.subset (List.mem_cons_self ..)
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
  rcases hm with rfl | rfl
  · have h2 : [y].Perm [b] := (List.perm_cons x).mp h
    rw [List.perm_singleton] at h2
    simp at h2; subst h2; left; rfl
  · have h2 : [y].Perm [a] := (List.perm_cons x).mp (h.trans (List.Perm.swap x a []))
    rw [List.perm_singleton] at h2
    simp at h2; subst h2; right; rfl

private theorem sc_localPlace_of_stackSlotTok {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (fr : StackFrame (BasicMem X86_64)) (idx : Nat) (id : AllocId) (addr : Int) (ty : Ty) (sz : Size) (al : Align)
    (h1 : fr.func.locals.get { raw := mkName idx } = some ty)
    (h2 : fr.locals.get { raw := mkName idx } = some { addr := addr, provenance := some (id, ()) }) :
    stackSlotTok X86_64 id .Stack addr sz al ⊢@{IProp GF}
      localPlace X86_64 fr idx id addr ty sz al ∗ stackSlotTok X86_64 id .Stack addr sz al := by
  iintro Htok
  icases stackSlotTok_extract_info $$ Htok with ⟨Htok', #Hinfo⟩
  isplitr
  · unfold localPlace
    isplitr
    · ipureintro; exact ⟨h1, h2⟩
    · iexact Hinfo
  · iexact Htok'

private theorem sc_live_frame_args_single {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (arg_locs : SpecList LocalName) (arg_ptrs : SpecList MrThinPtr) (args : SpecList (MrValue × Ty))
    (loc : LocalName) (p : MrThinPtr) (v : MrValue) (ty : Ty)
    (hl : arg_locs.zip (arg_ptrs.zip args) = [(loc, p, v, ty)]) :
    live_frame_args_pts X86_64 env fr arg_locs arg_ptrs args ⊢@{IProp GF}
      ∃ (id : AllocId) (sz : Size) (al : Align) (cty : Ty),
        ⌜fr.locals.get loc = some p ∧
          fr.func.locals.get loc = some cty ∧
          checkAbiCompatibility ty cty = .ret true ∧
          p.provenance = some (id, ()) ∧
          0 < p.addr ∧
          al.isAligned p.addr = true ∧
          cty.layout? X86_64 = some (.Sized sz al) ∧
          SpecInt.inBounds (p.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
        stackSlotTok X86_64 id .Stack p.addr sz al ∗
        live_place_pts X86_64 env { ptr := p.widen none, aligned := true } (.own 1) v ty := by
  unfold live_frame_args_pts
  rw [hl]
  unfold listSep live_frame_arg_pts
  iintro ⟨H, _⟩
  iexact H

private theorem sc_lvalTypedList_wand {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T)) (ves : List ValueExpr)
    {Φ Ψ : List (MrValue × Ty) → IProp GF} :
    ⊢@{IProp GF}
      (∀ mvs, Φ mvs -∗ Ψ mvs) -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Ψ := by
  unfold LValTypedListWP
  iintro Hwand Hwp Hf Hp
  ihave H := Hwp $$ Hf Hp
  iapply wpi_wand $$ H
  iintro %res
  rcases res with ⟨mvs, th'⟩
  iintro ⟨%hth, Hf', Hp', HΦ⟩
  isplitr; · ipureintro; exact hth
  iframe Hf' Hp'
  iapply Hwand $$ HΦ

private theorem sc_checkAbi_rawPtr :
    checkAbiCompatibility scRawPtrI32Ty scRawPtrI32Ty = .ret true := by
  simp [checkAbiCompatibility, scRawPtrI32Ty]
  rfl

private theorem sc_lvalTypedList_cons {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T)) (e : ValueExpr) (rest : List ValueExpr)
    {Φ : List (MrValue × Ty) → IProp GF} :
    LValWP κ γt γf SpawnOblig NoErrPost tid E F F self e (fun mv mty =>
        LValTypedListWP κ γt γf SpawnOblig NoErrPost tid E F F self rest fun mvs => Φ ((mv, mty) :: mvs)) ⊢
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F F self (e :: rest) Φ :=
  LValTypedListWP_cons κ γt γf SpawnOblig TermPost tid self e rest Φ _ .rfl

private theorem sc_largList_cons {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F : CoPset} (self : Thread (BasicMem T)) (arg : ArgumentExpr) (rest : SpecList ArgumentExpr)
    {Φ : SpecList (MrValue × Ty) → IProp GF} :
    LArgWP κ γt γf SpawnOblig NoErrPost tid ⊤ F F self arg (fun mv mty =>
        LArgListWP κ γt γf SpawnOblig tid F F self rest fun mvs => Φ ((mv, mty) :: mvs)) ⊢
      LArgListWP κ γt γf SpawnOblig tid F F self (arg :: rest) Φ :=
  LArgListWP_cons κ γt γf SpawnOblig tid self arg rest Φ _ .rfl

private theorem sc_specMap_get_of_perm_nodup {K V : Type} [Ord K] [Std.OrientedCmp (compare (α := K))]
    [Std.LawfulEqCmp (compare (α := K))]
    {entries xs : List (K × V)} {k : K} {v : V}
    (hperm : List.Perm entries xs) (hnodup : (xs.map Prod.fst).Nodup) (hmem : (k, v) ∈ xs) :
    ({ entries := entries } : SpecMap K V).get k = some v := by
  have hmem' : (k, v) ∈ entries := hperm.symm.subset hmem
  have hnodup' : (entries.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hnodup
  clear hperm hnodup hmem xs
  induction entries with
  | nil => cases hmem'
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [SpecMap.get, List.find?]
    simp only [List.map_cons, List.nodup_cons] at hnodup'
    simp only [List.mem_cons] at hmem'
    rcases hmem' with h_eq | h_tl
    · cases h_eq
      have hrefl : (compare k k == .eq) = true := beq_iff_eq.mpr Std.ReflCmp.compare_self
      simp only [hrefl]
    · have hk0_ne : (compare k0 k == .eq) = false := by
        apply beq_false_of_ne
        intro hcmp
        have heq := Std.LawfulEqCmp.eq_of_compare hcmp
        subst heq
        exact hnodup'.1 (List.mem_map.mpr ⟨(k0, v), h_tl, rfl⟩)
      simp only [hk0_ne]
      exact ih h_tl hnodup'.2

private theorem sc_return_unit_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (caller_fr callee_fr : StackFrame (BasicMem X86_64))
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (MrValue × Ty))
    (hblk : callee_fr.func.blocks.get callee_fr.next_block = some blk)
    (hstmts : (callee_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : callee_fr.func.locals.get callee_fr.func.ret = some MiniRust.unitTy)
    (hperm : List.Perm callee_fr.locals.entries ((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip arg_ptrs))
    (hnodup : (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip arg_ptrs).map Prod.fst).Nodup)
    (hlen1 : callee_fr.func.args.length = args.length)
    (hlen2 : arg_ptrs.length = args.length)
    (harg_tys : ∀ (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (mty cty : Ty),
      (loc, ptr, v, mty) ∈ callee_fr.func.args.zip (arg_ptrs.zip args) →
      callee_fr.func.locals.get loc = some cty → mty = cty)
    (hret_id : AllocId)
    (hret_prov : ret_ptr.provenance = some (hret_id, ())) :
    stackSlotTok X86_64 hret_id .Stack ret_ptr.addr Size.ZERO Align.ONE ∗
      live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
        unitValue MiniRust.unitTy ∗
      live_frame_args_pts X86_64 pc.env callee_fr callee_fr.func.args arg_ptrs args ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true }
        (.own 1) MiniRust.unitTy ∗
      (∀ caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true }
          (.own 1) unitValue MiniRust.unitTy -∗
        threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨pref, suff, hentries, hrest_perm⟩ := sc_perm_cons_extract_middle hperm
  have hloc : callee_fr.locals.get callee_fr.func.ret = some ret_ptr :=
    sc_specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_self ..)
  have hwf : MiniRust.unitTy.Wf X86_64 pc.env.prog := scUnitTy_wf pc.env.prog
  have hno_unit : MiniRust.unitTy.hasNoSafePtrs = true := scUnitTy_noSafePtrs
  have hderef : (emp : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
      langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _
    iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid
      pc.env unitValue MiniRust.unitTy hno_unit)
    unfold val_valid MiniRust.unitTy unitValue tuple_fields_valid
    isplitr; · ipureintro; rfl
    itrivial
  iintro ⟨Hret_tok, Hret_pts, Hargs, Hdst, Hcont⟩
  iapply (lcfg_return_live scWidePtrWf κ γt γf TermPost tid exits
    caller_fr callee_fr callers up blk nb ub caller_ret_ptr ret_ptr MiniRust.unitTy unitValue
    pref suff (iprop(emp)) hblk hstmts hterm hpop hret hloc hentries hwf hderef)
  isplitr; · itrivial
  isplitl [Hret_tok]
  · iexists hret_id, Size.ZERO, Align.ONE
    isplitr; · ipureintro; exact ⟨hret_prov, scUnitTy_layout⟩
    iexact Hret_tok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hargs]
  · iapply (listSep_perm (live_local_slot_res X86_64 pc.env callee_fr.func) hrest_perm.symm)
    have hslot_conv : ∀ (locs : List LocalName) (ptrs : List (ThinPointer (BasicProvenance Unit)))
        (vals : List (MrValue × Ty)),
        locs.length = vals.length → ptrs.length = vals.length →
        (∀ loc p v mty cty, (loc, p, v, mty) ∈ locs.zip (ptrs.zip vals) →
          callee_fr.func.locals.get loc = some cty → mty = cty) →
        listSep (live_frame_arg_pts X86_64 pc.env callee_fr) (locs.zip (ptrs.zip vals)) ⊢@{IProp GF}
          listSep (live_local_slot_res X86_64 pc.env callee_fr.func) (locs.zip ptrs) := by
      intro locs ptrs vals h1 h2 hty_match
      induction locs generalizing ptrs vals with
      | nil =>
        cases ptrs <;> cases vals <;> simp at h1 h2 ⊢
        exact BI.entails_refl
      | cons a tl ih =>
        cases ptrs with
        | nil => simp at h1 h2; omega
        | cons p ptl =>
          cases vals with
          | nil => simp at h1
          | cons v vtl =>
            rcases v with ⟨mv_a, mty_a⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
            simp only [List.zip_cons_cons, listSep]
            iintro ⟨Hhead, Htail⟩
            isplitl [Hhead]
            · unfold live_frame_arg_pts live_local_slot_res
              icases Hhead with ⟨%id_a, %sz_a, %al_a, %cty_a,
                ⟨_, %hloc_ty, _, %hprov_a, _, _, %hlay_a, _⟩, Htok_a, Hpts_a⟩
              have hmty_eq : mty_a = cty_a :=
                hty_match a p mv_a mty_a cty_a (List.mem_cons_self ..) hloc_ty
              rw [← hmty_eq] at hloc_ty hlay_a
              iexists id_a, sz_a, al_a, mty_a
              isplitr; · ipureintro; exact ⟨hloc_ty, hlay_a, hprov_a⟩
              isplitl [Htok_a]; · iexact Htok_a
              iapply live_place_pts_to_uninit $$ Hpts_a
            · have hty_tail : ∀ loc p' v' mty cty, (loc, p', v', mty) ∈ tl.zip (ptl.zip vtl) →
                  callee_fr.func.locals.get loc = some cty → mty = cty := fun loc p' v' mty cty hm hloc' =>
                hty_match loc p' v' mty cty (List.mem_cons_of_mem _ hm) hloc'
              iapply (ih ptl vtl h1 h2 hty_tail) $$ Htail
    unfold live_frame_args_pts
    iapply (hslot_conv callee_fr.func.args arg_ptrs args hlen1 hlen2 harg_tys) $$ Hargs
  isplitl [Hdst]; · iexact Hdst
  iintro _ Hpool' Hdst'
  iapply Hcont $$ [] Hpool' Hdst'
  ipureintro
  exact Thread.jumpToBlock_append_singleton (M := BasicMem X86_64) callers caller_fr .Enabled up nb

end Part3Helpers

section CounterInvariantAndLinking

def cntN : Namespace := libSyncN .@ "counter"
def spawnN : Namespace := libSyncN .@ "spawn"

/-- Shared `[0..3]` bounded atomic counter invariant payload using `ArcGhostF` quarter shares
    (`scQ1, scQ2, scQ3, 1`) to guarantee `i32` overflow-freedom without any axioms. -/
noncomputable def cntBody {GF : BundledGFunctors} [BasicMemGS X86_64 GF] [ElemG GF ArcGhostF]
    (env : GlobalEnv (BasicMem X86_64)) (p_cnt : MrPlace) (γ_tok : GName) : IProp GF :=
  iprop(∃ k : Int,
    ⌜k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3⌝ ∗
    live_place_pts X86_64 env p_cnt (.own 1) (.Int k) scI32Ty ∗
    arcShare γ_tok (if k = 0 then scQ1 else if k = 1 then scQ2 else if k = 2 then scQ3 else 1))

instance instTimelessCntBody {GF : BundledGFunctors} [BasicMemGS X86_64 GF] [ElemG GF ArcGhostF]
    (env : GlobalEnv (BasicMem X86_64)) (p_cnt : MrPlace) (γ_tok : GName) :
    Timeless (PROP := IProp GF) (cntBody env p_cnt γ_tok) := by
  unfold cntBody; infer_instance

/-- Cancelable counter invariant `CancelableInvariant.cinv cntN γ_cnt (cntBody ...)`. -/
noncomputable def cntCinv {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF]
    [BasicMemGS X86_64 GF] [ElemG GF ArcGhostF]
    (γ_cnt : GName) (env : GlobalEnv (BasicMem X86_64)) (p_cnt : MrPlace) (γ_tok : GName) : IProp GF :=
  CancelableInvariant.cinv cntN γ_cnt (cntBody env p_cnt γ_tok)

instance instPersistentCntCinv {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF]
    [BasicMemGS X86_64 GF] [ElemG GF ArcGhostF]
    (γ_cnt : GName) (env : GlobalEnv (BasicMem X86_64)) (p_cnt : MrPlace) (γ_tok : GName) :
    Persistent (PROP := IProp GF) (cntCinv γ_cnt env p_cnt γ_tok) := by
  unfold cntCinv; infer_instance

private theorem sc_cntCinv_elim {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF]
    [BasicMemGS X86_64 GF] [ElemG GF ArcGhostF]
    (γ_cnt : GName) (env : GlobalEnv (BasicMem X86_64)) (p_cnt : MrPlace) (γ_tok : GName) :
    cntCinv γ_cnt env p_cnt γ_tok ⊢@{IProp GF}
      CancelableInvariant.cinv cntN γ_cnt (cntBody env p_cnt γ_tok) := .rfl

private theorem sc_cntBody_elim {GF : BundledGFunctors} [BasicMemGS X86_64 GF] [ElemG GF ArcGhostF]
    (env : GlobalEnv (BasicMem X86_64)) (p_cnt : MrPlace) (γ_tok : GName) :
    cntBody env p_cnt γ_tok ⊢@{IProp GF}
      ∃ k : Int,
        ⌜k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3⌝ ∗
        live_place_pts X86_64 env p_cnt (.own 1) (.Int k) scI32Ty ∗
        arcShare γ_tok (if k = 0 then scQ1 else if k = 1 then scQ2 else if k = 2 then scQ3 else 1) := .rfl

private theorem scAtomicIncStep {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 ArcShowcaseGF pc}
    (κ : InstCtx X86_64 ArcShowcaseGF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName)
    (ptrIdx oldIdx : Nat) (ptrId oldId : AllocId) (ptrBa oldBa : Int)
    (ptr : MrThinPtr) (γ_tok γ_cnt : GName) (q : Qp)
    (hptr_al : scAl4.isAligned ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic (.AtomicFetchAndOp .Add)
      [.Load (.Local ⟨mkName ptrIdx⟩), .Constant (.Int 1) scI32Ty]
      (.Local ⟨mkName oldIdx⟩) (some nb)) :
    let self : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let p_cnt : MrPlace := { ptr := ptr.widen none, aligned := true }
    cntCinv γ_cnt pc.env p_cnt γ_tok -∗
    CancelableInvariant.own γ_cnt q -∗
    arcShare γ_tok scQ1 -∗
    localPlace X86_64 fr ptrIdx ptrId ptrBa scRawPtrI32Ty scSz8 scAl8 -∗
    live_place_pts X86_64 pc.env (stackPlace ptrId ptrBa) (.own 1) (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
    localPlace X86_64 fr oldIdx oldId oldBa scI32Ty scSz4 scAl4 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace oldId oldBa) (.own 1) scI32Ty -∗
    (∀ oldVal : Int,
      localPlace X86_64 fr ptrIdx ptrId ptrBa scRawPtrI32Ty scSz8 scAl8 -∗
      live_place_pts X86_64 pc.env (stackPlace ptrId ptrBa) (.own 1) (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
      localPlace X86_64 fr oldIdx oldId oldBa scI32Ty scSz4 scAl4 -∗
      live_place_pts X86_64 pc.env (stackPlace oldId oldBa) (.own 1) (.Int oldVal) scI32Ty -∗
      CancelableInvariant.own γ_cnt q -∗
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) -∗
    LCfgWP κ γt γf TermPost tid F exits self := by
  intro self p_cnt
  have hcur : self.curFrame = .ret fr := by
    unfold Thread.curFrame SpecList.last Option.unwrapM
    simp [self, List.getLast?_append]
    rfl
  have hwf_i32 : scI32Ty.Wf X86_64 pc.env.prog := scI32Ty_wf pc.env.prog
  have hwf_ptr : scRawPtrI32Ty.Wf X86_64 pc.env.prog := scRawPtrI32Ty_wf pc.env.prog
  iintro #Hcinv Hown_cnt Htok #Hloc_ptr Hptr_pts #Hloc_old Hold_uninit Hcont
  iapply (lcfg_atomic_fetch_add scWidePtrWf κ γt γf TermPost tid exits callers fr up blk
    [.Load (.Local ⟨mkName ptrIdx⟩), .Constant (.Int 1) scI32Ty]
    (.Local ⟨mkName oldIdx⟩) nb ptr scRawPtrI32Ty scI32IntTy 1 scSz4 scAl4 scAl4
    hwf_i32 scI32Ty_layout_itree scSz4_align scSz4_atomic hptr_al hblk heq hterm
    (iprop(cntCinv γ_cnt pc.env p_cnt γ_tok ∗
      localPlace X86_64 fr ptrIdx ptrId ptrBa scRawPtrI32Ty scSz8 scAl8 ∗
      localPlace X86_64 fr oldIdx oldId oldBa scI32Ty scSz4 scAl4 ∗
      CancelableInvariant.own γ_cnt q ∗ arcShare γ_tok scQ1 ∗
      live_place_pts X86_64 pc.env (stackPlace ptrId ptrBa) (.own 1) (.Ptr (ptr.widen none)) scRawPtrI32Ty ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace oldId oldBa) (.own 1) scI32Ty ∗
      (∀ oldVal : Int,
        localPlace X86_64 fr ptrIdx ptrId ptrBa scRawPtrI32Ty scSz8 scAl8 -∗
        live_place_pts X86_64 pc.env (stackPlace ptrId ptrBa) (.own 1) (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
        localPlace X86_64 fr oldIdx oldId oldBa scI32Ty scSz4 scAl4 -∗
        live_place_pts X86_64 pc.env (stackPlace oldId oldBa) (.own 1) (.Int oldVal) scI32Ty -∗
        CancelableInvariant.own γ_cnt q -∗
        LCfgWP κ γt γf TermPost tid F exits
          { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }))))
  · iintro ⟨#Hcinv', #Hloc_ptr', #Hloc_old', Hown_cnt, Htok, Hptr_pts, Hold_uninit, Hcont⟩
    ihave Hpl := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F)
      self fr oldIdx oldId oldBa scI32Ty scSz4 scAl4 hcur $$ Hloc_old'
    iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
      [Hown_cnt Htok Hptr_pts Hold_uninit Hcont] Hpl
    iintro %ret_place %dst_ty ⟨%hp_eq, %hdst_eq⟩
    subst hp_eq hdst_eq
    isplitr; · ipureintro; rfl
    isplitl [Hold_uninit]
    · rw [← show scI32Ty = .Int scI32IntTy from rfl]
      iexact Hold_uninit
    ihave Hload := lval_load_local_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
      self fr ptrIdx ptrId ptrBa scRawPtrI32Ty scSz8 scAl8 (.own 1) (.Ptr (ptr.widen none))
      hcur hwf_ptr scRawPtrI32Ty_noSafePtrs $$ Hloc_ptr' Hptr_pts
    iapply (sc_lvalTypedList_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid self
      (.Load (.Local ⟨mkName ptrIdx⟩)) [.Constant (.Int 1) scI32Ty])
    iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
      [Hown_cnt Htok Hcont] Hload
    iintro %mv1 %mty1 ⟨⟨%hmv1, %hmty1⟩, Hptr_pts'⟩
    subst hmv1 hmty1
    ihave Hc1 := lval_const_int κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F)
      self 1 scI32Ty $$ []
    · itrivial
    iapply (sc_lvalTypedList_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid self
      (.Constant (.Int 1) scI32Ty) [])
    iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
      [Hown_cnt Htok Hptr_pts' Hcont] Hc1
    iintro %mv2 %mty2 ⟨%hmv2, %hmty2⟩
    subst hmv2 hmty2
    ihave Hnil := LValTypedListWP_nil κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F) self $$ []
    · itrivial
    iapply (sc_lvalTypedList_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid self []) $$
      [Hown_cnt Htok Hptr_pts' Hcont] Hnil
    iintro %mvs %hmvs
    subst hmvs
    isplitr; · ipureintro; rfl
    iexists (⊤ \ ↑cntN)
    ihave Hcinv'' := sc_cntCinv_elim γ_cnt pc.env p_cnt γ_tok $$ Hcinv'
    imod (CancelableInvariant.acc (E := ⊤) (N := cntN) (γ := γ_cnt)
        (P := cntBody pc.env p_cnt γ_tok) (p := q) (by simp)) $$ Hcinv'' Hown_cnt with
      ⟨Hbody, Hown_cnt', Hclose⟩
    icases Hbody with >Hbody
    icases sc_cntBody_elim pc.env p_cnt γ_tok $$ Hbody with ⟨%k, %hk, Hp_pts, Hq_in⟩
    rcases hk with rfl | rfl | rfl | rfl
    · irevert Hq_in
      rw [show (if (0 : Int) = 0 then scQ1 else if (0 : Int) = 1 then scQ2 else if (0 : Int) = 2 then scQ3 else 1) = scQ1 from rfl]
      iintro Hq_in
      imodintro
      iexists 0
      isplitr; · ipureintro; exact scI32_canRep_1
      isplitl [Hp_pts]
      · rw [← show p_cnt = { ptr := ptr.widen none, aligned := true } from rfl,
          ← show scI32Ty = .Int scI32IntTy from rfl]
        iexact Hp_pts
      iintro Hp_pts'
      irevert Hp_pts'
      rw [show (0 + 1 : Int) = 1 from rfl]
      iintro Hp_pts'
      icombine Hq_in Htok as Hq2
      have hq2_eq : scQ1 + scQ1 = scQ2 := scQ1_add_q1
      ihave Hcl := Hclose $$ [Hp_pts' Hq2]
      · inext
        unfold cntBody
        iexists 1
        isplitr; · ipureintro; right; left; rfl
        isplitl [Hp_pts']
        · rw [← show p_cnt = { ptr := ptr.widen none, aligned := true } from rfl,
            ← show scI32Ty = .Int scI32IntTy from rfl]
          iexact Hp_pts'
        have hif : (if (1 : Int) = 0 then scQ1 else if (1 : Int) = 1 then scQ2 else if (1 : Int) = 2 then scQ3 else 1) = scQ2 := rfl
        rw [hif, ← hq2_eq]
        iexact Hq2
      imod Hcl
      imodintro
      iintro Hold_pts
      irevert Hold_pts
      rw [← show scI32Ty = .Int scI32IntTy from rfl]
      iintro Hold_pts
      iapply Hcont $$ Hloc_ptr' Hptr_pts' Hloc_old' Hold_pts Hown_cnt'
    · irevert Hq_in
      rw [show (if (1 : Int) = 0 then scQ1 else if (1 : Int) = 1 then scQ2 else if (1 : Int) = 2 then scQ3 else 1) = scQ2 from rfl]
      iintro Hq_in
      imodintro
      iexists 1
      isplitr; · ipureintro; exact scI32_canRep_2
      isplitl [Hp_pts]
      · rw [← show p_cnt = { ptr := ptr.widen none, aligned := true } from rfl,
          ← show scI32Ty = .Int scI32IntTy from rfl]
        iexact Hp_pts
      iintro Hp_pts'
      icombine Hq_in Htok as Hq3
      ihave Hcl := Hclose $$ [Hp_pts' Hq3]
      · inext
        unfold cntBody
        iexists 2
        isplitr; · ipureintro; right; right; left; rfl
        isplitl [Hp_pts']
        · rw [← show p_cnt = { ptr := ptr.widen none, aligned := true } from rfl,
            ← show scI32Ty = .Int scI32IntTy from rfl,
            ← show (1 + 1 : Int) = 2 from rfl]
          iexact Hp_pts'
        have hif : (if (2 : Int) = 0 then scQ1 else if (2 : Int) = 1 then scQ2 else if (2 : Int) = 2 then scQ3 else 1) = scQ3 := rfl
        rw [hif]
        iexact Hq3
      imod Hcl
      imodintro
      iintro Hold_pts
      irevert Hold_pts
      rw [← show scI32Ty = .Int scI32IntTy from rfl]
      iintro Hold_pts
      iapply Hcont $$ Hloc_ptr' Hptr_pts' Hloc_old' Hold_pts Hown_cnt'
    · irevert Hq_in
      rw [show (if (2 : Int) = 0 then scQ1 else if (2 : Int) = 1 then scQ2 else if (2 : Int) = 2 then scQ3 else 1) = scQ3 from rfl]
      iintro Hq_in
      imodintro
      iexists 2
      isplitr; · ipureintro; exact scI32_canRep_3
      isplitl [Hp_pts]
      · rw [← show p_cnt = { ptr := ptr.widen none, aligned := true } from rfl,
          ← show scI32Ty = .Int scI32IntTy from rfl]
        iexact Hp_pts
      iintro Hp_pts'
      icombine Hq_in Htok as Hq4
      have hq4_eq : scQ3 + scQ1 = (1 : Qp) := scQ3_add_q1
      ihave Hcl := Hclose $$ [Hp_pts' Hq4]
      · inext
        unfold cntBody
        iexists 3
        isplitr; · ipureintro; right; right; right; rfl
        isplitl [Hp_pts']
        · rw [← show p_cnt = { ptr := ptr.widen none, aligned := true } from rfl,
            ← show scI32Ty = .Int scI32IntTy from rfl,
            ← show (2 + 1 : Int) = 3 from rfl]
          iexact Hp_pts'
        have hif : (if (3 : Int) = 0 then scQ1 else if (3 : Int) = 1 then scQ2 else if (3 : Int) = 2 then scQ3 else 1) = (1 : Qp) := rfl
        rw [hif, ← hq4_eq]
        iexact Hq4
      imod Hcl
      imodintro
      iintro Hold_pts
      irevert Hold_pts
      rw [← show scI32Ty = .Int scI32IntTy from rfl]
      iintro Hold_pts
      iapply Hcont $$ Hloc_ptr' Hptr_pts' Hloc_old' Hold_pts Hown_cnt'
    · ihave %hbad := arcShare_valid (GF := ArcShowcaseGF) $$ Hq_in Htok
      exfalso
      have hpos : (0 : Rat) < scQ1.val := scQ1_pos
      have hsum : (1 : Qp).val + scQ1.val ≤ 1 := hbad
      change (1 : Rat) + scQ1.val ≤ 1 at hsum
      have hlt : (1 : Rat) < 1 + scQ1.val := by
        calc (1 : Rat) = 1 + 0 := (Rat.add_zero 1).symm
          _ < 1 + scQ1.val := (Rat.add_lt_add_left (c := (1 : Rat))).mpr hpos
      exact absurd hsum (Rat.not_le.mpr hlt)
  · inext
    isplitr; · iexact Hcinv
    isplitr; · iexact Hloc_ptr
    isplitr; · iexact Hloc_old
    iframe Hown_cnt Htok Hptr_pts Hold_uninit Hcont

def scSafeClientFunId : Nat := 0
def scUnsafeIncFunId : Nat := 1

/-- Monomorphization table mapping `funId 0 ↦ scSafeClientName` and `funId 1 ↦ scUnsafeIncName`. -/
def scTbl : MonoTables where
  fnOfKey k :=
    if k.funId == scSafeClientFunId && k.env.tyArgs.isEmpty && k.env.constArgs.isEmpty && k.env.traitArgs.isEmpty then
      some scSafeClientName
    else if k.funId == scUnsafeIncFunId && k.env.tyArgs.isEmpty && k.env.constArgs.isEmpty && k.env.traitArgs.isEmpty then
      some scUnsafeIncName
    else
      none
  vtOfKey _ := none
  synthVtOf _ _ := none
  builtinVtOf _ _ _ := none
  dropShim _ _ _ := none
  vtableMethodShim _ _ _ _ _ := none
  dynTrampoline _ _ _ _ _ _ := none
  superGetter _ _ := none
  staticGetter _ _ := none
  builtinCopyClone _ _ := none
  staticInitAddr _ _ := none
  staticInitLock := none
  constInitCache _ _ := none
  staticInitData _ := none
  globalOfId _ := none

/-- Specification shared by `scUnsafeIncFn` (unsafe) and `scSafeClientFn` (safe monomorphic
    raw-pointer `PolySpecTable` client over `*raw i32` with 0 type/const/trait params):
    consumes one `arcShare γ_tok scQ1` capability and `CancelableInvariant.own γ_cnt scQ1`,
    atomically increments `*p_cnt`, and returns `CancelableInvariant.own γ_cnt scQ1`. -/
noncomputable def scIncSpec {hlc : HasLC} [InvGS_gen hlc ArcShowcaseGF]
    [BasicMemGS X86_64 ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (p_cnt : MrPlace) (γ_tok γ_cnt : GName) :
    LFnSpec ArcShowcaseGF where
  Pre _ args := iprop(∃ ptr : MrThinPtr,
    ⌜args = [(.Ptr (ptr.widen none), scRawPtrI32Ty)] ∧
      (⟨ptr.widen none, true⟩ : MrPlace) = p_cnt ∧
      scAl4.isAligned ptr.addr = true⌝ ∗
    cntCinv γ_cnt pc.env p_cnt γ_tok ∗
    CancelableInvariant.own γ_cnt scQ1 ∗
    arcShare γ_tok scQ1)
  Post _ rv := iprop(⌜rv = unitValue⌝ ∗ CancelableInvariant.own γ_cnt scQ1)

private theorem sc_incSpec_post_elim {hlc : HasLC} [InvGS_gen hlc ArcShowcaseGF]
    [BasicMemGS X86_64 ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (p_cnt : MrPlace) (γ_tok γ_cnt : GName)
    (γt : LLBCThreadId) (rv : MrValue) :
    (scIncSpec pc p_cnt γ_tok γ_cnt).Post γt rv ⊢@{IProp ArcShowcaseGF}
      ⌜rv = unitValue⌝ ∗ CancelableInvariant.own γ_cnt scQ1 :=
  .rfl

noncomputable def scUnsafeSpecs {hlc : HasLC} [InvGS_gen hlc ArcShowcaseGF]
    [BasicMemGS X86_64 ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (p_cnt : MrPlace) (γ_tok γ_cnt : GName) :
    FnName → Option (LFnSpec ArcShowcaseGF) :=
  fun fnName => if fnName == scUnsafeIncName then some (scIncSpec pc p_cnt γ_tok γ_cnt) else none

noncomputable def scPolySpecs {hlc : HasLC} [InvGS_gen hlc ArcShowcaseGF]
    [BasicMemGS X86_64 ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 ArcShowcaseGF pc)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName) :
    PolySpecTable X86_64 ArcShowcaseGF pc sem :=
  fun funId =>
    if funId == scSafeClientFunId then
      some {
        validInst := fun κ => κ.tyArgs = [] ∧ κ.constArgs = [] ∧ κ.traitArgs = []
        spec := fun _ _ => scIncSpec pc p_cnt γ_tok γ_cnt
      }
    else none

private theorem scUnsafeInc_wp {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName) :
    ⊢@{IProp ArcShowcaseGF} lfn_wp pc TermPost scUnsafeIncFn (scIncSpec pc p_cnt γ_tok γ_cnt) := by
  iapply (lfn_wp_of_LCfgWP (InstCtx.empty (sem := SemCtx.empty)) TermPost scUnsafeIncFn
    (scIncSpec pc p_cnt γ_tok γ_cnt))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro ⟨%hst, %hret_ty, %hfn, %hpop, %hnb, %hnst, %hext, %hperm, %hlen1, %hlen2, _⟩
  dsimp only [scIncSpec]
  iintro ⟨%ptr, ⟨%hargs_eq, %hp_eq, %hptr_al⟩, #Hcinv, Hown_cnt, Htok⟩
  iintro Hret_pts Harg_pts Hcaller_dst Hcont
  subst st hargs_eq hp_eq
  rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩
  · simp at hlen2
  · simp only [List.length_cons, List.length_nil] at hlen2
    have hperm' : List.Perm callee_fr.locals.entries [(scURet, ret_ptr), (scUArg, arg_ptr)] := by
      simpa [hfn, scUnsafeIncFn] using hperm
    have hnodup : ([scURet, scUArg] : List LocalName).Nodup := by decide
    have hnodup' : ([(scURet, ret_ptr), (scUArg, arg_ptr)].map Prod.fst).Nodup := hnodup
    have hloc_ret : callee_fr.locals.get scURet = some ret_ptr :=
      sc_specMap_get_of_perm_nodup hperm' hnodup' (by simp)
    have hloc_arg : callee_fr.locals.get scUArg = some arg_ptr :=
      sc_specMap_get_of_perm_nodup hperm' hnodup' (by simp)
    have hrem_old : callee_fr.locals.remove scUOld = (none, callee_fr.locals) := by
      cases hfr_loc : callee_fr.locals with
      | mk es =>
        have hperm_es : es.Perm [(scURet, ret_ptr), (scUArg, arg_ptr)] := by
          simpa [hfr_loc] using hperm'
        rcases sc_perm_two_cases hperm_es with he | he <;> rw [he] <;> rfl
    irevert Hret_pts
    unfold live_frame_ret_pts
    iintro ⟨%ret_id, %ret_sz, %ret_al, ⟨_, %hret_prov, _, _, %hret_lay, _⟩, Hret_tok, Hret_uninit⟩
    have hret_lay' : ret_sz = Size.ZERO ∧ ret_al = Align.ONE := by
      have hcty : callee_ret_ty = MiniRust.unitTy := Option.some.inj hret_ty.symm
      subst hcty
      rw [scUnitTy_layout] at hret_lay
      cases hret_lay
      exact ⟨rfl, rfl⟩
    rcases hret_lay' with ⟨rfl, rfl⟩
    have hcty : callee_ret_ty = MiniRust.unitTy := Option.some.inj hret_ty.symm
    subst hcty
    ihave Hret_pts := scLivePlace_unit_of_uninit pc.env { ptr := ret_ptr.widen none, aligned := true } $$ Hret_uninit
    have hzip2 : scUnsafeIncFn.args.zip (List.zip [arg_ptr] [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]) =
        [(scUArg, arg_ptr, Value.Ptr (ptr.widen none), scRawPtrI32Ty)] := by
      simp [scUnsafeIncFn]
    icases sc_live_frame_args_single pc.env callee_fr scUnsafeIncFn.args [arg_ptr]
      [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)] scUArg arg_ptr (Value.Ptr (ptr.widen none)) scRawPtrI32Ty
      hzip2 $$ Harg_pts with ⟨%arg_id, %arg_sz, %arg_al, %arg_cty,
      ⟨_, %harg_fty, _, %harg_prov, %harg_pos, %harg_al_ok, %harg_lay, %harg_inb⟩, Harg_tok, Harg_pts⟩
    have harg_cty_eq : arg_cty = scRawPtrI32Ty := by
      rw [hfn] at harg_fty
      exact Option.some.inj harg_fty.symm
    subst harg_cty_eq
    have harg_lay' : arg_sz = scSz8 ∧ arg_al = scAl8 := by
      rw [scRawPtrI32Ty_layout] at harg_lay
      cases harg_lay
      exact ⟨rfl, rfl⟩
    rcases harg_lay' with ⟨rfl, rfl⟩
    let blk0 : BasicBlock := {
      statements := [.StorageLive scUOld]
      terminator := .Intrinsic (.AtomicFetchAndOp .Add)
        [.Load (.Local scUArg), .Constant (.Int 1) scI32Ty]
        (.Local scUOld) (some (scBb 1))
      kind := .Regular
    }
    let blk1 : BasicBlock := {
      statements := [.StorageDead scUOld]
      terminator := .Return
      kind := .Regular
    }
    have hblk0 : callee_fr.func.blocks.get callee_fr.next_block = some blk0 := by
      rw [hfn, hnb]; rfl
    have hstmt0 : blk0.statements.indexAtM callee_fr.next_stmt = .ret (.StorageLive scUOld) := by
      rw [hnst]; rfl
    have hnst0_false : (callee_fr.next_stmt == blk0.statements.len) = false := by
      rw [hnst]; rfl
    -- Step 1: `StorageLive scUOld`
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    iapply (LCfgWP_stmt (InstCtx.empty (sem := SemCtx.empty)) γt γf TermPost tid _
      (callers ++ [caller_fr]) callee_fr up blk0 (.StorageLive scUOld) hblk0 hnst0_false hstmt0)
    inext
    ihave Hsl := sc_lstmt_storageLive (InstCtx.empty (sem := SemCtx.empty)) γt γf TermPost tid
      { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
      (callers ++ [caller_fr]) callee_fr scUOld scI32Ty scSz4 scAl4 callee_fr.locals
      (by simp [List.append_assoc]) (by rw [hfn]; rfl) scI32Ty_layout hrem_old scSz4_valid $$ []
    · itrivial
    iapply (LStmtWP_wand (InstCtx.empty (sem := SemCtx.empty)) γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
      [Hown_cnt Htok Hret_tok Hret_pts Harg_tok Harg_pts Hcaller_dst Hcont] Hsl
    iintro %th1 ⟨%old_id, %old_addr, ⟨%hold_pos, %hold_al, %hold_inb, %hth1⟩, Hold_tok, Hold_uninit⟩
    subst hth1
    let locals1 := callee_fr.locals.insertOnly scUOld { addr := old_addr, provenance := some (old_id, ()) }
    let fr1_pre : StackFrame (BasicMem X86_64) :=
      { callee_fr with locals := locals1 }
    let fr1 : StackFrame (BasicMem X86_64) :=
      { callee_fr with locals := locals1, next_stmt := callee_fr.next_stmt + 1 }
    iexists (callers ++ [caller_fr]), fr1_pre
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    have hfr1_blk : fr1.func.blocks.get fr1.next_block = some blk0 := hblk0
    have hfr1_eq : (fr1.next_stmt == blk0.statements.len) = true := by
      simp [fr1, hnst, blk0, SpecList.len]
    have hfr1_term : blk0.terminator = .Intrinsic (.AtomicFetchAndOp .Add)
        [.Load (.Local scUArg), .Constant (.Int 1) scI32Ty] (.Local scUOld) (some (scBb 1)) := rfl
    have hloc1_arg_2 : fr1.locals.get { raw := mkName 1 } =
        some { addr := arg_ptr.addr, provenance := some (arg_id, ()) } := by
      rcases arg_ptr with ⟨arg_addr, arg_prov⟩
      simp at harg_prov; subst harg_prov
      dsimp only [fr1, locals1]
      cases hfr_loc : callee_fr.locals with
      | mk es =>
        have hperm_es : es.Perm [(scURet, ret_ptr), (scUArg, { addr := arg_addr, provenance := some (arg_id, ()) })] := by
          simpa [hfr_loc] using hperm'
        rcases sc_perm_two_cases hperm_es with he | he <;> (rw [he]; rfl)
    have hloc1_old_2 : fr1.locals.get { raw := mkName 2 } =
        some { addr := old_addr, provenance := some (old_id, ()) } := by
      dsimp only [fr1, locals1]
      cases hfr_loc : callee_fr.locals with
      | mk es =>
        have hperm_es : es.Perm [(scURet, ret_ptr), (scUArg, arg_ptr)] := by
          simpa [hfr_loc] using hperm'
        rcases sc_perm_two_cases hperm_es with he | he <;> (rw [he]; rfl)
    ihave ⟨#Hlp_arg, Harg_tok⟩ := sc_localPlace_of_stackSlotTok fr1 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8
      (by rw [hfn]; rfl) hloc1_arg_2 $$ Harg_tok
    ihave ⟨#Hlp_old, Hold_tok⟩ := sc_localPlace_of_stackSlotTok fr1 2 old_id old_addr scI32Ty scSz4 scAl4
      (by rw [hfn]; rfl) hloc1_old_2 $$ Hold_tok
    -- Step 2: `AtomicFetchAndOp .Add`
    have harg_pt_eq : { ptr := arg_ptr.widen none, aligned := true } = stackPlace arg_id arg_ptr.addr := by
      cases arg_ptr; simp at harg_prov; subst harg_prov; rfl
    have h_old_pt_eq :
        ({ ptr := (⟨old_addr, some (old_id, ())⟩ : MrThinPtr).widen none, aligned := true } : MrPlace) =
          stackPlace old_id old_addr := rfl
    irevert Harg_pts Hold_uninit
    rw [harg_pt_eq, h_old_pt_eq]
    iintro Harg_pts Hold_uninit
    iapply (scAtomicIncStep (InstCtx.empty (sem := SemCtx.empty)) γt γf TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) fr1 up blk0 (scBb 1) 1 2 arg_id old_id arg_ptr.addr old_addr
      ptr γ_tok γ_cnt scQ1 hptr_al hfr1_blk hfr1_eq hfr1_term) $$
      Hcinv Hown_cnt Htok Hlp_arg Harg_pts Hlp_old Hold_uninit
    iintro %oldVal _ Harg_pts' _ Hold_pts Hown_cnt'
    -- Step 3: `StorageDead scUOld` at `bb 1`
    let fr2 := fr1.jumpToBlock (scBb 1)
    have hfr2_blk : fr2.func.blocks.get fr2.next_block = some blk1 := by
      change callee_fr.func.blocks.get (scBb 1) = some blk1
      rw [hfn]; rfl
    have hfr2_eq : (fr2.next_stmt == blk1.statements.len) = false := rfl
    have hfr2_stmt : blk1.statements.indexAtM fr2.next_stmt = .ret (.StorageDead scUOld) := rfl
    have hrem1_old : fr2.locals.remove scUOld = (some { addr := old_addr, provenance := some (old_id, ()) }, callee_fr.locals) := by
      dsimp only [fr2, fr1, StackFrame.jumpToBlock, locals1]
      cases hfr_loc : callee_fr.locals with
      | mk es =>
        have hperm_es : es.Perm [(scURet, ret_ptr), (scUArg, arg_ptr)] := by
          simpa [hfr_loc] using hperm'
        rcases sc_perm_two_cases hperm_es with he | he <;> (rw [he]; rfl)
    iapply (LCfgWP_stmt (InstCtx.empty (sem := SemCtx.empty)) γt γf TermPost tid _
      (callers ++ [caller_fr]) fr2 up blk1 (.StorageDead scUOld) hfr2_blk hfr2_eq hfr2_stmt)
    inext
    irevert Hold_pts
    rw [← h_old_pt_eq]
    iintro Hold_pts
    ihave Hsd := sc_lstmt_storageDead_live (InstCtx.empty (sem := SemCtx.empty)) γt γf TermPost tid
      { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
      (callers ++ [caller_fr]) fr2 scUOld scI32Ty scSz4 scAl4
      { addr := old_addr, provenance := some (old_id, ()) } callee_fr.locals old_id (.Int oldVal)
      rfl (by change callee_fr.func.locals.indexAtM scUOld = .ret scI32Ty; rw [hfn]; rfl)
      scI32Ty_layout hrem1_old rfl $$ [Hold_tok Hold_pts]
    · iframe Hold_tok Hold_pts
    iapply (LStmtWP_wand (InstCtx.empty (sem := SemCtx.empty)) γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
      [Hown_cnt' Hret_tok Hret_pts Harg_tok Harg_pts' Hcaller_dst Hcont] Hsd
    iintro %th2 %hth2
    subst hth2
    iexists (callers ++ [caller_fr]), { fr2 with locals := callee_fr.locals }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    let fr3 : StackFrame (BasicMem X86_64) :=
      { callee_fr with next_block := scBb 1, next_stmt := 1 }
    have hstk3 : ({
        stack := (callers ++ [caller_fr]) ++ [{ fr2 with locals := callee_fr.locals, next_stmt := fr2.next_stmt + 1 }],
        state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)) =
      { stack := callers ++ [caller_fr, fr3], state := .Enabled, unwind_payloads := up } := by
      dsimp only [fr2, fr1, fr3, StackFrame.jumpToBlock]
      simp [List.append_assoc]
    rw [hstk3]
    have hfr3_blk : fr3.func.blocks.get fr3.next_block = some blk1 := by
      dsimp only [fr3]; rw [hfn]; rfl
    have hfr3_ret : fr3.func.locals.get fr3.func.ret = some MiniRust.unitTy := by
      change callee_fr.func.locals.get callee_fr.func.ret = some MiniRust.unitTy
      rw [hfn]; exact hret_ty
    have hfr3_perm : List.Perm fr3.locals.entries ((fr3.func.ret, ret_ptr) :: fr3.func.args.zip [arg_ptr]) := by
      dsimp only [fr3]; rw [hfn]; exact hperm
    have hfr3_nodup : (((fr3.func.ret, ret_ptr) :: fr3.func.args.zip [arg_ptr]).map Prod.fst).Nodup := by
      change (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg_ptr]).map Prod.fst).Nodup
      rw [hfn]; exact hnodup'
    have hfr3_len1 : fr3.func.args.length = [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)].length := by
      change callee_fr.func.args.length = _; rw [hfn]; exact hlen1
    have harg_tys : ∀ loc p v mty cty,
        (loc, p, v, mty) ∈ fr3.func.args.zip ([arg_ptr].zip [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]) →
        fr3.func.locals.get loc = some cty → mty = cty := by
      intro loc p v mty cty hmem hgloc
      have hargs1 : fr3.func.args = [scUArg] := by
        change callee_fr.func.args = _; rw [hfn]; rfl
      rw [hargs1] at hmem
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
      have hgloc' : callee_fr.func.locals.get scUArg = some cty := hgloc
      rw [hfn] at hgloc'
      have : scRawPtrI32Ty = cty := Option.some.inj hgloc'
      exact this
    iapply (sc_return_unit_live (InstCtx.empty (sem := SemCtx.empty)) γt γf TermPost tid (fun _ _ => iprop(False))
      caller_fr fr3 callers up blk1 nb ub caller_ret_ptr ret_ptr [arg_ptr]
      [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]
      hfr3_blk rfl rfl hpop hfr3_ret hfr3_perm hfr3_nodup hfr3_len1 rfl harg_tys ret_id hret_prov)
    isplitl [Hret_tok]; · iexact Hret_tok
    isplitl [Hret_pts]; · iexact Hret_pts
    isplitl [Harg_tok Harg_pts']
    · unfold live_frame_args_pts listSep
      have hzip3 : fr3.func.args.zip (List.zip [arg_ptr] [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]) =
          [(scUArg, arg_ptr, Value.Ptr (ptr.widen none), scRawPtrI32Ty)] := by
        simp [fr3, hfn, scUnsafeIncFn]
      rw [hzip3]
      isplitl [Harg_tok Harg_pts']
      · unfold live_frame_arg_pts
        iexists arg_id, scSz8, scAl8, scRawPtrI32Ty
        isplitr
        · ipureintro
          exact ⟨hloc_arg, by dsimp only [fr1, StackFrame.jumpToBlock]; rw [hfn]; rfl,
            sc_checkAbi_rawPtr, harg_prov, harg_pos, harg_al_ok, scRawPtrI32Ty_layout, harg_inb⟩
        · irevert Harg_pts'; rw [← harg_pt_eq]; iintro Harg_pts'
          iframe Harg_tok Harg_pts'
      · unfold listSep; itrivial
    isplitl [Hcaller_dst]; · iexact Hcaller_dst
    iintro %cth %hjmp Hpool_ret Hdst_ret
    iapply Hcont $$ [] [Hown_cnt'] Hpool_ret Hdst_ret
    · ipureintro; exact hjmp
    · isplitr; · ipureintro; rfl
      iexact Hown_cnt'
  · simp at hlen2

theorem scUnsafeInc_allSpecs {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = showcaseProg)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName) :
    ⊢@{IProp ArcShowcaseGF} LAllFnSpecs pc TermPost (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) := by
  iapply LAllFnSpecs_loeb
  imodintro
  iintro _ %fnName %func %spec ⟨%hget, %hsp⟩
  unfold scUnsafeSpecs at hsp
  by_cases hnm : fnName == scUnsafeIncName
  · simp only [hnm, ↓reduceIte, Option.some.injEq] at hsp
    subst hsp
    have heq_nm : fnName = scUnsafeIncName := beq_iff_eq.mp hnm
    subst heq_nm
    have hfn_eq : func = scUnsafeIncFn := by
      rw [hprog] at hget
      have h0 : showcaseProg.functions.get scUnsafeIncName = some scUnsafeIncFn := rfl
      exact Option.some.inj (hget.symm.trans h0)
    subst hfn_eq
    iapply scUnsafeInc_wp
  · simp [hnm] at hsp

private theorem scSafeClient_call_body {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName)
    (HasSpecs : IProp ArcShowcaseGF) [Persistent HasSpecs]
    (hcall_rule : ∀ (γt : LLBCThreadId) (γf : GName) (tid : ThreadId) (F : CoPset)
        (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
        (callers : SpecList (StackFrame (BasicMem X86_64)))
        (caller_fr : StackFrame (BasicMem X86_64))
        (up : SpecList (ThinPointer (BasicProvenance Unit)))
        (ret_id : AllocId)
        (ret_ptr : ThinPointer (BasicProvenance Unit))
        (arg_id : AllocId) (arg_ptr : ThinPointer (BasicProvenance Unit))
        (ptr : MrThinPtr),
        caller_fr.func = scSafeClientFn →
        caller_fr.next_block = scBb 0 →
        caller_fr.next_stmt = 0 →
        caller_fr.locals.get scCRet = some ret_ptr →
        caller_fr.locals.get scCArg = some arg_ptr →
        ret_ptr.provenance = some (ret_id, ()) →
        arg_ptr.provenance = some (arg_id, ()) →
        scAl4.isAligned ptr.addr = true →
        { ptr := ptr.widen none, aligned := true } = p_cnt →
        HasSpecs ∗
        localPlace X86_64 caller_fr 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
        live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
          unitValue MiniRust.unitTy ∗
        localPlace X86_64 caller_fr 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8 ∗
        live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (ptr.widen none)) scRawPtrI32Ty ∗
        cntCinv γ_cnt pc.env p_cnt γ_tok ∗
        CancelableInvariant.own γ_cnt scQ1 ∗
        arcShare γ_tok scQ1 ∗
        (CancelableInvariant.own γ_cnt scQ1 -∗
          live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
            unitValue MiniRust.unitTy -∗
          live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
            (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
          LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
            { stack := callers ++ [caller_fr.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := up }) ⊢@{IProp ArcShowcaseGF}
        LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
          { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }) :
    HasSpecs ⊢@{IProp ArcShowcaseGF} lfn_wp pc TermPost scSafeClientFn (scIncSpec pc p_cnt γ_tok γ_cnt) := by
  iapply (lfn_wp_of_LCfgWP_ctx (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) TermPost scSafeClientFn
    (scIncSpec pc p_cnt γ_tok γ_cnt) HasSpecs)
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro #Hsp ⟨%hst, %hret_ty, %hfn, %hpop, %hnb, %hnst, %hext, %hperm, %hlen1, %hlen2, _⟩
  dsimp only [scIncSpec]
  iintro ⟨%ptr, ⟨%hargs_eq, %hp_eq, %hptr_al⟩, #Hcinv, Hown_cnt, Htok⟩
  iintro Hret_pts Harg_pts Hcaller_dst Hcont
  subst st hargs_eq hp_eq
  rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩
  · simp at hlen2
  · simp only [List.length_cons, List.length_nil] at hlen2
    have hperm' : List.Perm callee_fr.locals.entries [(scCRet, ret_ptr), (scCArg, arg_ptr)] := by
      simpa [hfn, scSafeClientFn] using hperm
    have hnodup : ([scCRet, scCArg] : List LocalName).Nodup := by decide
    have hnodup' : ([(scCRet, ret_ptr), (scCArg, arg_ptr)].map Prod.fst).Nodup := hnodup
    have hloc_ret : callee_fr.locals.get scCRet = some ret_ptr :=
      sc_specMap_get_of_perm_nodup hperm' hnodup' (by simp)
    have hloc_arg : callee_fr.locals.get scCArg = some arg_ptr :=
      sc_specMap_get_of_perm_nodup hperm' hnodup' (by simp)
    irevert Hret_pts
    unfold live_frame_ret_pts
    iintro ⟨%ret_id, %ret_sz, %ret_al, ⟨_, %hret_prov, _, _, %hret_lay, _⟩, Hret_tok, Hret_uninit⟩
    have hcty : callee_ret_ty = MiniRust.unitTy := Option.some.inj hret_ty.symm
    subst hcty
    have hret_lay' : ret_sz = Size.ZERO ∧ ret_al = Align.ONE := by
      rw [scUnitTy_layout] at hret_lay
      cases hret_lay
      exact ⟨rfl, rfl⟩
    rcases hret_lay' with ⟨rfl, rfl⟩
    ihave Hret_pts := scLivePlace_unit_of_uninit pc.env { ptr := ret_ptr.widen none, aligned := true } $$ Hret_uninit
    have hzip2 : scSafeClientFn.args.zip (List.zip [arg_ptr] [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]) =
        [(scCArg, arg_ptr, Value.Ptr (ptr.widen none), scRawPtrI32Ty)] := by
      simp [scSafeClientFn]
    icases sc_live_frame_args_single pc.env callee_fr scSafeClientFn.args [arg_ptr]
      [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)] scCArg arg_ptr (Value.Ptr (ptr.widen none)) scRawPtrI32Ty
      hzip2 $$ Harg_pts with ⟨%arg_id, %arg_sz, %arg_al, %arg_cty,
      ⟨_, %harg_fty, _, %harg_prov, %harg_pos, %harg_al_ok, %harg_lay, %harg_inb⟩, Harg_tok, Harg_pts⟩
    have harg_cty_eq : arg_cty = scRawPtrI32Ty := by
      rw [hfn] at harg_fty
      exact Option.some.inj harg_fty.symm
    subst harg_cty_eq
    have harg_lay' : arg_sz = scSz8 ∧ arg_al = scAl8 := by
      rw [scRawPtrI32Ty_layout] at harg_lay
      cases harg_lay
      exact ⟨rfl, rfl⟩
    rcases harg_lay' with ⟨rfl, rfl⟩
    have hloc_ret_m : callee_fr.locals.get { raw := mkName 0 } =
        some { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
      cases ret_ptr; simp at hret_prov; rw [← hret_prov]; exact hloc_ret
    have hloc_arg_m : callee_fr.locals.get { raw := mkName 1 } =
        some { addr := arg_ptr.addr, provenance := some (arg_id, ()) } := by
      cases arg_ptr; simp at harg_prov; rw [← harg_prov]; exact hloc_arg
    ihave ⟨#Hlp_ret, Hret_tok⟩ := sc_localPlace_of_stackSlotTok callee_fr 0 ret_id ret_ptr.addr
      MiniRust.unitTy Size.ZERO Align.ONE (by rw [hfn]; rfl) hloc_ret_m $$ Hret_tok
    ihave ⟨#Hlp_arg, Harg_tok⟩ := sc_localPlace_of_stackSlotTok callee_fr 1 arg_id arg_ptr.addr
      scRawPtrI32Ty scSz8 scAl8 (by rw [hfn]; rfl) hloc_arg_m $$ Harg_tok
    let blk1 : BasicBlock := { statements := [], terminator := .Return, kind := .Regular }
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    iapply (hcall_rule γt γf tid F (fun _ _ => iprop(False)) (callers ++ [caller_fr]) callee_fr up
      ret_id ret_ptr arg_id arg_ptr ptr
      hfn hnb hnst hloc_ret hloc_arg hret_prov harg_prov hptr_al rfl)
    isplitr; · iexact Hsp
    isplitr; · iexact Hlp_ret
    isplitl [Hret_pts]; · iexact Hret_pts
    isplitr; · iexact Hlp_arg
    isplitl [Harg_pts]; · iexact Harg_pts
    isplitr; · iexact Hcinv
    isplitl [Hown_cnt]; · iexact Hown_cnt
    isplitl [Htok]; · iexact Htok
    iintro Hown_cnt' Hret_pts' Harg_pts'
    let fr1 := callee_fr.jumpToBlock (scBb 1)
    have hfr1_blk : fr1.func.blocks.get fr1.next_block = some blk1 := by
      change callee_fr.func.blocks.get (scBb 1) = some blk1
      rw [hfn]; rfl
    have hfr1_ret : fr1.func.locals.get fr1.func.ret = some MiniRust.unitTy := by
      change callee_fr.func.locals.get callee_fr.func.ret = some MiniRust.unitTy
      rw [hfn]; exact hret_ty
    have hfr1_perm : List.Perm fr1.locals.entries ((fr1.func.ret, ret_ptr) :: fr1.func.args.zip [arg_ptr]) := by
      dsimp only [fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hperm
    have hfr1_nodup : (((fr1.func.ret, ret_ptr) :: fr1.func.args.zip [arg_ptr]).map Prod.fst).Nodup := by
      change (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg_ptr]).map Prod.fst).Nodup
      rw [hfn]; exact hnodup'
    have hfr1_len1 : fr1.func.args.length = [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)].length := by
      change callee_fr.func.args.length = _; rw [hfn]; exact hlen1
    have harg_tys : ∀ loc p v mty cty,
        (loc, p, v, mty) ∈ fr1.func.args.zip ([arg_ptr].zip [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]) →
        fr1.func.locals.get loc = some cty → mty = cty := by
      intro loc p v mty cty hmem hgloc
      have hargs1 : fr1.func.args = [scCArg] := by
        change callee_fr.func.args = _; rw [hfn]; rfl
      rw [hargs1] at hmem
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
      have hgloc' : callee_fr.func.locals.get scCArg = some cty := hgloc
      rw [hfn] at hgloc'
      have : scRawPtrI32Ty = cty := Option.some.inj hgloc'
      exact this
    rw [show callers ++ [caller_fr] ++ [callee_fr.jumpToBlock (scBb 1)] = callers ++ [caller_fr, fr1] by simp [fr1]]
    iapply (sc_return_unit_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
      (fun _ _ => iprop(False)) caller_fr fr1 callers up blk1 nb ub caller_ret_ptr ret_ptr
      [arg_ptr] [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]
      hfr1_blk rfl rfl hpop hfr1_ret hfr1_perm hfr1_nodup hfr1_len1 rfl harg_tys ret_id hret_prov)
    isplitl [Hret_tok]; · iexact Hret_tok
    isplitl [Hret_pts']; · iexact Hret_pts'
    isplitl [Harg_tok Harg_pts']
    · unfold live_frame_args_pts listSep
      have hzip3 : fr1.func.args.zip (List.zip [arg_ptr] [(Value.Ptr (ptr.widen none), scRawPtrI32Ty)]) =
          [(scCArg, arg_ptr, Value.Ptr (ptr.widen none), scRawPtrI32Ty)] := by
        simp [fr1, StackFrame.jumpToBlock, hfn, scSafeClientFn]
      rw [hzip3]
      isplitl [Harg_tok Harg_pts']
      · unfold live_frame_arg_pts
        iexists arg_id, scSz8, scAl8, scRawPtrI32Ty
        isplitr
        · ipureintro
          exact ⟨hloc_arg, by dsimp only [fr1, StackFrame.jumpToBlock]; rw [hfn]; rfl,
            sc_checkAbi_rawPtr, harg_prov, harg_pos, harg_al_ok, scRawPtrI32Ty_layout, harg_inb⟩
        · iframe Harg_tok Harg_pts'
      · unfold listSep; itrivial
    isplitl [Hcaller_dst]; · iexact Hcaller_dst
    iintro %cth %hjmp Hpool_ret Hdst_ret
    iapply Hcont $$ [] [Hown_cnt'] Hpool_ret Hdst_ret
    · ipureintro; exact hjmp
    · isplitr; · ipureintro; rfl
      iexact Hown_cnt'
  · simp at hlen2

private theorem scSafeClient_call_body_unsafe_rule {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = showcaseProg)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName)
    (fnPtr_unsafe : MrThinPtr) (hdom_unsafe : FnPtrDomValid pc.env scUnsafeIncName fnPtr_unsafe) :
    ∀ (γt : LLBCThreadId) (γf : GName) (tid : ThreadId) (F : CoPset)
      (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
      (callers : SpecList (StackFrame (BasicMem X86_64)))
      (caller_fr : StackFrame (BasicMem X86_64))
      (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (ret_id : AllocId)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_id : AllocId) (arg_ptr : ThinPointer (BasicProvenance Unit))
      (ptr : MrThinPtr),
      caller_fr.func = scSafeClientFn →
      caller_fr.next_block = scBb 0 →
      caller_fr.next_stmt = 0 →
      caller_fr.locals.get scCRet = some ret_ptr →
      caller_fr.locals.get scCArg = some arg_ptr →
      ret_ptr.provenance = some (ret_id, ()) →
      arg_ptr.provenance = some (arg_id, ()) →
      scAl4.isAligned ptr.addr = true →
      { ptr := ptr.widen none, aligned := true } = p_cnt →
      ▷ LAllPolyAndUnsafeSpecs pc SemCtx.empty scTbl TermPost
        (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt)
        (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) ∗
      localPlace X86_64 caller_fr 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
      live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
        unitValue MiniRust.unitTy ∗
      localPlace X86_64 caller_fr 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8 ∗
      live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
        (.Ptr (ptr.widen none)) scRawPtrI32Ty ∗
      cntCinv γ_cnt pc.env p_cnt γ_tok ∗
      CancelableInvariant.own γ_cnt scQ1 ∗
      arcShare γ_tok scQ1 ∗
      (CancelableInvariant.own γ_cnt scQ1 -∗
        live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
          unitValue MiniRust.unitTy -∗
        live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
        LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
          { stack := callers ++ [caller_fr.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := up }) ⊢@{IProp ArcShowcaseGF}
      LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  intro γt γf tid F exits callers caller_fr up ret_id ret_ptr arg_id arg_ptr ptr
    hfn hnb hnst hloc_ret hloc_arg hret_prov harg_prov hptr_al hp_cnt_eq
  have hget_unsafe : pc.env.prog.functions.get scUnsafeIncName = some scUnsafeIncFn := by
    rw [hprog]; rfl
  have hwf_unsafe : scUnsafeIncFn.Wf X86_64 pc.env.prog ∧ scUnsafeIncFn.localsValidSize X86_64 = true := by
    have := function_wf_of_initOk showcaseProg_initOk (fnName := scUnsafeIncName) (fn := scUnsafeIncFn) rfl
    rw [hprog]
    exact this
  have hcur : ({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
      Thread (BasicMem X86_64)).curFrame = .ret caller_fr := by
    unfold Thread.curFrame SpecList.last Option.unwrapM
    simp [List.getLast?_append]
    rfl
  let blk0 : BasicBlock := {
    statements := []
    terminator := .Call (.Constant (.FnPointer scUnsafeIncName) scFnPtrTy) .Rust
      [.ByValue (.Load (.Local scCArg))] (.Local scCRet) (some (scBb 1)) none
    kind := .Regular
  }
  have hblk0 : caller_fr.func.blocks.get caller_fr.next_block = some blk0 := by
    rw [hfn, hnb]; rfl
  have heq0 : (caller_fr.next_stmt == blk0.statements.len) = true := by
    rw [hnst]; rfl
  have hcallee : Poly.CalleeInst X86_64 pc.bundle pc.env.prog scTbl
      (InstCtx.empty (GF := ArcShowcaseGF) (pc := pc) (sem := SemCtx.empty)).monoEnv
      (.Fun { funId := scUnsafeIncFunId, typeArgs := [], constArgs := [], traitRefs := [] })
      (some scUnsafeIncName) := by
    refine .mono _ { funId := scUnsafeIncFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
      scUnsafeIncName scUnsafeIncFn rfl rfl hget_unsafe
  have hsp_unsafe : scUnsafeSpecs pc p_cnt γ_tok γ_cnt scUnsafeIncName = some (scIncSpec pc p_cnt γ_tok γ_cnt) := by
    unfold scUnsafeSpecs; simp
  iintro ⟨#Hlater, #Hlp_ret, Hret_pts, #Hlp_arg, Harg_pts, #Hcinv, Hown_cnt, Htok, Hcont⟩
  have hret_meta : (stackPlace ret_id ret_ptr.addr).aligned = true ∧ (stackPlace ret_id ret_ptr.addr).ptr.metadata = none :=
    ⟨rfl, rfl⟩
  iapply (lcfg_call_poly_unsafe_live scWidePtrWf (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
    exits callers caller_fr up blk0 scTbl
    (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt) (scUnsafeSpecs pc p_cnt γ_tok γ_cnt)
    (.Fun { funId := scUnsafeIncFunId, typeArgs := [], constArgs := [], traitRefs := [] })
    scUnsafeIncName .Rust [.ByValue (.Load (.Local scCArg))] (.Local scCRet) (scBb 1) none
    (scIncSpec pc p_cnt γ_tok γ_cnt) fnPtr_unsafe
    (iprop(LAllPolyAndUnsafeSpecs pc SemCtx.empty scTbl TermPost
      (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt)
      (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) ∗
      localPlace X86_64 caller_fr 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
      localPlace X86_64 caller_fr 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8 ∗
      cntCinv γ_cnt pc.env p_cnt γ_tok ∗
      live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
        unitValue MiniRust.unitTy ∗
      live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
        (.Ptr (ptr.widen none)) scRawPtrI32Ty ∗
      CancelableInvariant.own γ_cnt scQ1 ∗
      arcShare γ_tok scQ1 ∗
      (CancelableInvariant.own γ_cnt scQ1 -∗
        live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
          unitValue MiniRust.unitTy -∗
        live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
        LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
          { stack := callers ++ [caller_fr.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := up })))
    hblk0 heq0 rfl hcallee hsp_unsafe hdom_unsafe)
  · iintro ⟨#Hall, #Hlp_ret', #Hlp_arg', #Hcinv', Hret_pts', Harg_pts', Hown_cnt', Htok', Hcont'⟩
    isplitr; · iexact Hall
    ihave Hpl := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F)
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      caller_fr 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur $$ Hlp_ret'
    rw [show scCRet = ⟨mkName 0⟩ from rfl]
    iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hret_pts' Harg_pts' Hown_cnt' Htok' Hcont'] Hpl
    iintro %ret_place %ret_ty ⟨%hrp_eq, %hrty_eq⟩
    subst hrp_eq hrty_eq
    have hret_pt_eq : stackPlace ret_id ret_ptr.addr = { ptr := ret_ptr.widen none, aligned := true } := by
      cases ret_ptr; simp at hret_prov; subst hret_prov; rfl
    have harg_pt_eq : stackPlace arg_id arg_ptr.addr = { ptr := arg_ptr.widen none, aligned := true } := by
      cases arg_ptr; simp at harg_prov; subst harg_prov; rfl
    iexists unitValue
    isplitr; · ipureintro; exact hret_meta
    isplitl [Hret_pts']
    · rw [hret_pt_eq]; iexact Hret_pts'
    have hwf_ptr : scRawPtrI32Ty.Wf X86_64 pc.env.prog := scRawPtrI32Ty_wf pc.env.prog
    irevert Harg_pts'
    rw [← harg_pt_eq]
    iintro Harg_pts'
    ihave Hload := lval_load_local_noSafePtrs_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (F := F)
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      caller_fr 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8 (.own 1) (.Ptr (ptr.widen none))
      hcur hwf_ptr scRawPtrI32Ty_noSafePtrs $$ Hlp_arg' Harg_pts'
    iapply (sc_largList_cons (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      (.ByValue (.Load (.Local scCArg))) [])
    iapply larg_byValue
    rw [show scCArg = ⟨mkName 1⟩ from rfl]
    iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hown_cnt' Htok' Hcont'] Hload
    iintro %mv1 %mty1 ⟨⟨%hmv1, %hmty1⟩, Harg_pts''⟩
    subst hmv1 hmty1
    ihave Hnil := LArgListWP_nil (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid (F := F)
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } $$ []
    · itrivial
    iapply (LArgListWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid) $$ [Hown_cnt' Htok' Harg_pts'' Hcont'] Hnil
    iintro %evalArgs %heval
    subst heval
    iexists scUnsafeIncFn, MiniRust.unitTy
    isplitr
    · ipureintro
      refine ⟨hget_unsafe, hwf_unsafe.1, hwf_unsafe.2, rfl, rfl, checkAbiCompatibility_unitTy, rfl, ?_⟩
      intro loc cval cty hmem
      simp [scUnsafeIncFn] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨scRawPtrI32Ty, rfl, sc_checkAbi_rawPtr, hwf_ptr⟩
    ihave ⟨#Hv_ptr, Harg_pts3⟩ := scLivePlace_rawPtr_valid pc.env (stackPlace arg_id arg_ptr.addr) (.own 1) ptr $$ Harg_pts''
    isplitr
    · unfold listSep; isplitr; · iexact Hv_ptr
      unfold listSep; itrivial
    isplitl [Hown_cnt' Htok']
    · unfold scIncSpec; dsimp only
      iexists ptr
      isplitr; · ipureintro; exact ⟨rfl, hp_cnt_eq, hptr_al⟩
      isplitr; · iexact Hcinv'
      iframe Hown_cnt' Htok'
    iintro %ret_val %cth %hjmp Hpost Hret_pts2
    icases sc_incSpec_post_elim pc p_cnt γ_tok γ_cnt γt ret_val $$ Hpost with ⟨%hrv_eq, Hown_cnt2⟩
    subst hrv_eq
    have hcth_eq : cth = { stack := callers ++ [caller_fr.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := up } := by
      have hj := Thread.jumpToBlock_append_singleton (M := BasicMem X86_64) callers caller_fr .Enabled up (scBb 1)
      exact (ITree.ret.inj (hj.symm.trans hjmp)).symm
    subst hcth_eq
    irevert Hret_pts2 Harg_pts3
    rw [hret_pt_eq, harg_pt_eq]
    iintro Hret_pts2 Harg_pts3
    iapply Hcont' $$ Hown_cnt2 Hret_pts2 Harg_pts3
  · iapply BI.later_sep.mpr
    isplitr
    · iexact Hlater
    · inext
      isplitr; · iexact Hlp_ret
      isplitr; · iexact Hlp_arg
      isplitr; · iexact Hcinv
      iframe Hret_pts Harg_pts Hown_cnt Htok Hcont

/-- Safe + unsafe mutual linking via `LAllPolyAndUnsafeSpecs_loeb_split`: links
    the monomorphic raw-pointer `PolySpecTable` client `scSafeClientFn` (`scPolySpecs`) with
    unsafe `scUnsafeIncFn` (`scUnsafeSpecs`) via `lcfg_call_poly_unsafe_live`.
    Wired directly into `scMain_bb0_to_bb1` / `showcaseProg_hWP`. -/
theorem scLinkedSpecs_via_loeb {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = showcaseProg)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName)
    (fnPtr_unsafe : MrThinPtr) (hdom_unsafe : FnPtrDomValid pc.env scUnsafeIncName fnPtr_unsafe) :
    ⊢@{IProp ArcShowcaseGF}
      LAllPolyAndUnsafeSpecs pc SemCtx.empty scTbl TermPost
        (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt)
        (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) := by
  iapply LAllPolyAndUnsafeSpecs_loeb_split
  imodintro
  iintro #Hlater
  isplit
  · iintro %funId %pspec %κ %hval %fnName %func ⟨%hpoly, %htbl, %hget⟩
    unfold scPolySpecs at hpoly
    by_cases hfid : funId == scSafeClientFunId
    · simp only [hfid, ↓reduceIte, Option.some.injEq] at hpoly
      subst hpoly
      have hfid_eq : funId = scSafeClientFunId := beq_iff_eq.mp hfid
      subst hfid_eq
      rcases hval with ⟨hty0, hca0, htr0⟩
      have hmono0 : κ.monoEnv = { tyArgs := [], constArgs := [], traitArgs := [] } := by
        unfold InstCtx.monoEnv
        cases h1 : κ.tyArgs <;> simp_all
      have hfn_eq : fnName = scSafeClientName := by
        have ht0 : scTbl.fnOfKey { funId := scSafeClientFunId, env := κ.monoEnv } = some fnName := htbl
        rw [hmono0] at ht0
        simp [scTbl, scSafeClientFunId] at ht0
        exact ht0.symm
      subst hfn_eq
      have hfunc_eq : func = scSafeClientFn := by
        rw [hprog] at hget
        have h0 : showcaseProg.functions.get scSafeClientName = some scSafeClientFn := rfl
        exact Option.some.inj (hget.symm.trans h0)
      subst hfunc_eq
      iapply (scSafeClient_call_body pc TermPost p_cnt γ_tok γ_cnt
        (iprop(▷ LAllPolyAndUnsafeSpecs pc SemCtx.empty scTbl TermPost
          (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt)
          (scUnsafeSpecs pc p_cnt γ_tok γ_cnt)))
        (scSafeClient_call_body_unsafe_rule pc hprog TermPost p_cnt γ_tok γ_cnt fnPtr_unsafe hdom_unsafe))
      iexact Hlater
    · simp [hfid] at hpoly
  · iintro %fnName %func %s ⟨%hget, %hsp⟩
    unfold scUnsafeSpecs at hsp
    by_cases hnm : fnName == scUnsafeIncName
    · simp only [hnm, ↓reduceIte, Option.some.injEq] at hsp
      subst hsp
      have heq_nm : fnName = scUnsafeIncName := beq_iff_eq.mp hnm
      subst heq_nm
      have hfn_eq : func = scUnsafeIncFn := by
        rw [hprog] at hget
        have h0 : showcaseProg.functions.get scUnsafeIncName = some scUnsafeIncFn := rfl
        exact Option.some.inj (hget.symm.trans h0)
      subst hfn_eq
      iapply scUnsafeInc_wp
    · simp [hnm] at hsp

private theorem scSafeClient_call_body_spec_rule {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = showcaseProg)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName)
    (fnPtr_unsafe : MrThinPtr)
    (hget_ptr : pc.env.fn_ptrs.get scUnsafeIncName = some fnPtr_unsafe)
    (hfrom_ptr : ExceptT.run (pc.env.fnFromPtr (.Ptr (fnPtr_unsafe.widen none))) = .ret (.ok scUnsafeIncFn)) :
    ∀ (γt : LLBCThreadId) (γf : GName) (tid : ThreadId) (F : CoPset)
      (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
      (callers : SpecList (StackFrame (BasicMem X86_64)))
      (caller_fr : StackFrame (BasicMem X86_64))
      (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (ret_id : AllocId)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_id : AllocId) (arg_ptr : ThinPointer (BasicProvenance Unit))
      (ptr : MrThinPtr),
      caller_fr.func = scSafeClientFn →
      caller_fr.next_block = scBb 0 →
      caller_fr.next_stmt = 0 →
      caller_fr.locals.get scCRet = some ret_ptr →
      caller_fr.locals.get scCArg = some arg_ptr →
      ret_ptr.provenance = some (ret_id, ()) →
      arg_ptr.provenance = some (arg_id, ()) →
      scAl4.isAligned ptr.addr = true →
      { ptr := ptr.widen none, aligned := true } = p_cnt →
      LAllFnSpecs pc TermPost (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) ∗
      localPlace X86_64 caller_fr 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
      live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
        unitValue MiniRust.unitTy ∗
      localPlace X86_64 caller_fr 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8 ∗
      live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
        (.Ptr (ptr.widen none)) scRawPtrI32Ty ∗
      cntCinv γ_cnt pc.env p_cnt γ_tok ∗
      CancelableInvariant.own γ_cnt scQ1 ∗
      arcShare γ_tok scQ1 ∗
      (CancelableInvariant.own γ_cnt scQ1 -∗
        live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
          unitValue MiniRust.unitTy -∗
        live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
        LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
          { stack := callers ++ [caller_fr.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := up }) ⊢@{IProp ArcShowcaseGF}
      LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  intro γt γf tid F exits callers caller_fr up ret_id ret_ptr arg_id arg_ptr ptr
    hfn hnb hnst hloc_ret hloc_arg hret_prov harg_prov hptr_al hp_cnt_eq
  have hget_unsafe : pc.env.prog.functions.get scUnsafeIncName = some scUnsafeIncFn := by
    rw [hprog]; rfl
  have hwf_unsafe : scUnsafeIncFn.Wf X86_64 pc.env.prog ∧ scUnsafeIncFn.localsValidSize X86_64 = true := by
    have := function_wf_of_initOk showcaseProg_initOk (fnName := scUnsafeIncName) (fn := scUnsafeIncFn) rfl
    rw [hprog]
    exact this
  have hcur : ({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
      Thread (BasicMem X86_64)).curFrame = .ret caller_fr := by
    unfold Thread.curFrame SpecList.last Option.unwrapM
    simp [List.getLast?_append]
    rfl
  let blk0 : BasicBlock := {
    statements := []
    terminator := .Call (.Constant (.FnPointer scUnsafeIncName) scFnPtrTy) .Rust
      [.ByValue (.Load (.Local scCArg))] (.Local scCRet) (some (scBb 1)) none
    kind := .Regular
  }
  have hblk0 : caller_fr.func.blocks.get caller_fr.next_block = some blk0 := by
    rw [hfn, hnb]; rfl
  have heq0 : (caller_fr.next_stmt == blk0.statements.len) = true := by
    rw [hnst]; rfl
  have hsp_unsafe : scUnsafeSpecs pc p_cnt γ_tok γ_cnt scUnsafeIncName = some (scIncSpec pc p_cnt γ_tok γ_cnt) := by
    unfold scUnsafeSpecs; simp
  iintro ⟨#Hall, #Hlp_ret, Hret_pts, #Hlp_arg, Harg_pts, #Hcinv, Hown_cnt, Htok, Hcont⟩
  have hret_meta : (stackPlace ret_id ret_ptr.addr).aligned = true ∧ (stackPlace ret_id ret_ptr.addr).ptr.metadata = none :=
    ⟨rfl, rfl⟩
  iapply (lcfg_call_live_spec scWidePtrWf (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
    exits callers caller_fr up blk0 (.Constant (.FnPointer scUnsafeIncName) scFnPtrTy) .Rust
    [.ByValue (.Load (.Local scCArg))] (.Local scCRet) (scBb 1) none
    (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) scUnsafeIncName scUnsafeIncFn (scIncSpec pc p_cnt γ_tok γ_cnt)
    (iprop(LAllFnSpecs pc TermPost (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) ∗
      localPlace X86_64 caller_fr 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
      live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
        unitValue MiniRust.unitTy ∗
      localPlace X86_64 caller_fr 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8 ∗
      live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
        (.Ptr (ptr.widen none)) scRawPtrI32Ty ∗
      cntCinv γ_cnt pc.env p_cnt γ_tok ∗
      CancelableInvariant.own γ_cnt scQ1 ∗
      arcShare γ_tok scQ1 ∗
      (CancelableInvariant.own γ_cnt scQ1 -∗
        live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
          unitValue MiniRust.unitTy -∗
        live_place_pts X86_64 pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (ptr.widen none)) scRawPtrI32Ty -∗
        LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid F exits
          { stack := callers ++ [caller_fr.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := up })))
    hblk0 heq0 rfl hget_unsafe hsp_unsafe)
  · iintro ⟨#Hall', #Hlp_ret', Hret_pts, #Hlp_arg', Harg_pts, #Hcinv', Hown_cnt, Htok, Hcont⟩
    isplitr; · iexact Hall'
    ihave Hpl := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F)
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      caller_fr 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur $$ Hlp_ret'
    rw [show scCRet = ⟨mkName 0⟩ from rfl]
    iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hret_pts Harg_pts Hown_cnt Htok Hcont] Hpl
    iintro %ret_place %ret_ty ⟨%hrp_eq, %hrty_eq⟩
    subst hrp_eq hrty_eq
    have hret_pt_eq : stackPlace ret_id ret_ptr.addr = { ptr := ret_ptr.widen none, aligned := true } := by
      cases ret_ptr; simp at hret_prov; subst hret_prov; rfl
    have harg_pt_eq : stackPlace arg_id arg_ptr.addr = { ptr := arg_ptr.widen none, aligned := true } := by
      cases arg_ptr; simp at harg_prov; subst harg_prov; rfl
    iexists unitValue
    isplitr; · ipureintro; exact hret_meta
    isplitl [Hret_pts]
    · rw [hret_pt_eq]; iexact Hret_pts
    ihave Hfn_val := lval_const_fnPointer (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := F)
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      scUnsafeIncName scFnPtrTy fnPtr_unsafe hget_ptr $$ []
    · itrivial
    iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Harg_pts Hown_cnt Htok Hcont] Hfn_val
    iintro %cval %cty ⟨%hcval_eq, _⟩
    subst hcval_eq
    isplitr; · ipureintro; exact hfrom_ptr
    have hwf_ptr : scRawPtrI32Ty.Wf X86_64 pc.env.prog := scRawPtrI32Ty_wf pc.env.prog
    irevert Harg_pts
    rw [← harg_pt_eq]
    iintro Harg_pts
    ihave Hload := lval_load_local_noSafePtrs_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (F := F)
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      caller_fr 1 arg_id arg_ptr.addr scRawPtrI32Ty scSz8 scAl8 (.own 1) (.Ptr (ptr.widen none))
      hcur hwf_ptr scRawPtrI32Ty_noSafePtrs $$ Hlp_arg' Harg_pts
    iapply (sc_largList_cons (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      (.ByValue (.Load (.Local scCArg))) [])
    iapply larg_byValue
    rw [show scCArg = ⟨mkName 1⟩ from rfl]
    iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hown_cnt Htok Hcont] Hload
    iintro %mv1 %mty1 ⟨⟨%hmv1, %hmty1⟩, Harg_pts'⟩
    subst hmv1 hmty1
    ihave Hnil := LArgListWP_nil (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid (F := F)
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } $$ []
    · itrivial
    iapply (LArgListWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid) $$ [Hown_cnt Htok Harg_pts' Hcont] Hnil
    iintro %evalArgs %heval
    subst heval
    iexists MiniRust.unitTy
    isplitr
    · ipureintro
      refine ⟨hwf_unsafe.1, hwf_unsafe.2, rfl, rfl, checkAbiCompatibility_unitTy, rfl, ?_⟩
      intro loc cval cty hmem
      simp [scUnsafeIncFn] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨scRawPtrI32Ty, rfl, sc_checkAbi_rawPtr, hwf_ptr⟩
    ihave ⟨#Hv_ptr, Harg_pts''⟩ := scLivePlace_rawPtr_valid pc.env (stackPlace arg_id arg_ptr.addr) (.own 1) ptr $$ Harg_pts'
    isplitr
    · unfold listSep; isplitr; · iexact Hv_ptr
      unfold listSep; itrivial
    isplitl [Hown_cnt Htok]
    · unfold scIncSpec; dsimp only
      iexists ptr
      isplitr; · ipureintro; exact ⟨rfl, hp_cnt_eq, hptr_al⟩
      isplitr; · iexact Hcinv'
      iframe Hown_cnt Htok
    iintro %ret_val %cth %hjmp Hpost Hret_pts'
    icases sc_incSpec_post_elim pc p_cnt γ_tok γ_cnt γt ret_val $$ Hpost with ⟨%hrv_eq, Hown_cnt'⟩
    subst hrv_eq
    have hcth_eq : cth = { stack := callers ++ [caller_fr.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := up } := by
      have hj := Thread.jumpToBlock_append_singleton (M := BasicMem X86_64) callers caller_fr .Enabled up (scBb 1)
      exact (ITree.ret.inj (hj.symm.trans hjmp)).symm
    subst hcth_eq
    irevert Hret_pts' Harg_pts''
    rw [hret_pt_eq, harg_pt_eq]
    iintro Hret_pts' Harg_pts''
    iapply Hcont $$ Hown_cnt' Hret_pts' Harg_pts''
  · inext
    iframe Hall Hlp_ret Hret_pts Hlp_arg Harg_pts Hcinv Hown_cnt Htok Hcont

/-- Alternative non-mutual safe + unsafe linking via `LAllPolyAndUnsafeSpecs_link`: composes
    standalone `LAllPolyFnSpecs` (`scSafeClientFn`) with `LAllFnSpecs` (`scUnsafeIncFn`). -/
theorem scLinkedSpecs_via_link {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = showcaseProg)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (p_cnt : MrPlace) (γ_tok γ_cnt : GName)
    (fnPtr_unsafe : MrThinPtr)
    (hget_ptr : pc.env.fn_ptrs.get scUnsafeIncName = some fnPtr_unsafe)
    (hfrom_ptr : ExceptT.run (pc.env.fnFromPtr (.Ptr (fnPtr_unsafe.widen none))) = .ret (.ok scUnsafeIncFn)) :
    ⊢@{IProp ArcShowcaseGF}
      LAllPolyAndUnsafeSpecs pc SemCtx.empty scTbl TermPost
        (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt)
        (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) := by
  ihave #Hunsafe := scUnsafeInc_allSpecs pc hprog TermPost p_cnt γ_tok γ_cnt
  iapply (LAllPolyAndUnsafeSpecs_link pc SemCtx.empty scTbl TermPost
    (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt)
    (scUnsafeSpecs pc p_cnt γ_tok γ_cnt))
  isplitr
  · iapply LAllPolyFnSpecs_loeb
    imodintro
    iintro _ %funId %pspec %κ %hval %fnName %func ⟨%hpoly, %htbl, %hget⟩
    unfold scPolySpecs at hpoly
    by_cases hfid : funId == scSafeClientFunId
    · simp only [hfid, ↓reduceIte, Option.some.injEq] at hpoly
      subst hpoly
      have hfid_eq : funId = scSafeClientFunId := beq_iff_eq.mp hfid
      subst hfid_eq
      rcases hval with ⟨hty0, hca0, htr0⟩
      have hmono0 : κ.monoEnv = { tyArgs := [], constArgs := [], traitArgs := [] } := by
        unfold InstCtx.monoEnv
        cases h1 : κ.tyArgs <;> simp_all
      have hfn_eq : fnName = scSafeClientName := by
        have ht0 : scTbl.fnOfKey { funId := scSafeClientFunId, env := κ.monoEnv } = some fnName := htbl
        rw [hmono0] at ht0
        simp [scTbl, scSafeClientFunId] at ht0
        exact ht0.symm
      subst hfn_eq
      have hfunc_eq : func = scSafeClientFn := by
        rw [hprog] at hget
        have h0 : showcaseProg.functions.get scSafeClientName = some scSafeClientFn := rfl
        exact Option.some.inj (hget.symm.trans h0)
      subst hfunc_eq
      iapply (scSafeClient_call_body pc TermPost p_cnt γ_tok γ_cnt
        (LAllFnSpecs pc TermPost (scUnsafeSpecs pc p_cnt γ_tok γ_cnt))
        (scSafeClient_call_body_spec_rule pc hprog TermPost p_cnt γ_tok γ_cnt
          fnPtr_unsafe hget_ptr hfrom_ptr))
      iexact Hunsafe
    · simp [hfid] at hpoly
  · iexact Hunsafe

/-- Verification of the spawned worker thread `scWorkerFn(ptr)` (using `scAtomicIncStep`,
    `sc_lstmt_storageDead_live`, and `lcfg_spawn_child_return`). -/
private theorem scWorker_child_wp {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (hterm_dl : ⊢@{IProp ArcShowcaseGF} ▷ TermPost .Deadlock)
    (γt_child : LLBCThreadId) (γf_child : GName) (γ_spawn : GName × GName)
    (n : Nat) (init_frame : StackFrame (BasicMem X86_64))
    (retId argId : AllocId) (retPtr argPtr ptr : MrThinPtr)
    (γ_tok γ_cnt : GName)
    (hptr_al : scAl4.isAligned ptr.addr = true)
    (hret_prov : retPtr.provenance = some (retId, ()))
    (harg_prov : argPtr.provenance = some (argId, ()))
    (hinit : init_frame = {
      func := scWorkerFn
      locals := (SpecMap.empty.insertOnly scWRet retPtr).insertOnly scWArg argPtr
      stack_pop_action := .BottomOfStack
      next_block := scWorkerFn.start
      next_stmt := 0
      extra := ()
    }) :
    let p_cnt : MrPlace := { ptr := ptr.widen none, aligned := true }
    cntCinv γ_cnt pc.env p_cnt γ_tok ∗
    CancelableInvariant.own γ_cnt scQ1 ∗
    arcShare γ_tok scQ1 ∗
    finish_oblig spawnN γ_spawn ↑n (CancelableInvariant.own γ_cnt scQ1) ∗
    stackSlotTok X86_64 retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
    live_place_pts_uninit X86_64 pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
    stackSlotTok X86_64 argId .Stack argPtr.addr scSz8 scAl8 ∗
    live_place_pts X86_64 pc.env { ptr := argPtr.widen none, aligned := true } (.own 1)
      (.Ptr (ptr.widen none)) scRawPtrI32Ty ⊢@{IProp ArcShowcaseGF}
    LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child TermPost ↑n ⊤
      (fun _ _ => iprop(False)) { stack := [init_frame], state := .Enabled, unwind_payloads := [] } := by
  intro p_cnt
  iintro ⟨#Hcinv, Hown_cnt, Htok, Hoblig, Hret_tok, Hret_uninit, Harg_tok, Harg_pts⟩
  have harg_pt_eq : { ptr := argPtr.widen none, aligned := true } = stackPlace argId argPtr.addr := by
    cases argPtr; simp at harg_prov; subst harg_prov; rfl
  irevert Harg_pts; rw [harg_pt_eq]; iintro Harg_pts
  ihave Hret_pts := scLivePlace_unit_of_uninit pc.env { ptr := retPtr.widen none, aligned := true } $$ Hret_uninit
  let blk0 : BasicBlock := {
    statements := [.StorageLive scWOld]
    terminator := .Intrinsic (.AtomicFetchAndOp .Add)
      [.Load (.Local scWArg), .Constant (.Int 1) scI32Ty]
      (.Local scWOld) (some (scBb 1))
    kind := .Regular
  }
  let blk1 : BasicBlock := {
    statements := [.StorageDead scWOld]
    terminator := .Return
    kind := .Regular
  }
  have hblk0 : init_frame.func.blocks.get init_frame.next_block = some blk0 := by
    rw [hinit]; rfl
  have heq0_false : (init_frame.next_stmt == blk0.statements.len) = false := by
    rw [hinit]; rfl
  have hstmt0 : blk0.statements.indexAtM init_frame.next_stmt = .ret (.StorageLive scWOld) := by
    rw [hinit]; rfl
  have hrem0 : init_frame.locals.remove scWOld = (none, init_frame.locals) := by
    rw [hinit]; rfl
  have hstk0 : ({ stack := [init_frame], state := ThreadState.Enabled, unwind_payloads := [] } :
      Thread (BasicMem X86_64)) =
      { stack := [] ++ [init_frame], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk0]
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child TermPost ↑n _
    [] init_frame [] blk0 (.StorageLive scWOld) hblk0 heq0_false hstmt0)
  inext
  ihave Hsl := sc_lstmt_storageLive (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child TermPost ↑n
    { stack := [] ++ [init_frame], state := .Enabled, unwind_payloads := [] }
    [] init_frame scWOld scI32Ty scSz4 scAl4 init_frame.locals
    rfl (by rw [hinit]; rfl) scI32Ty_layout hrem0 scSz4_valid $$ []
  · itrivial
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child
    (threadWP pc.env TermPost) NoErrPost ↑n) $$
    [Hown_cnt Htok Hoblig Hret_tok Hret_pts Harg_tok Harg_pts] Hsl
  iintro %th1 ⟨%old_id, %old_addr, ⟨%hold_pos, %hold_al, %hold_inb, %hth1⟩, Hold_tok, Hold_uninit⟩
  subst hth1
  let locals1 := init_frame.locals.insertOnly scWOld { addr := old_addr, provenance := some (old_id, ()) }
  let fr1_pre : StackFrame (BasicMem X86_64) := { init_frame with locals := locals1 }
  let fr1 : StackFrame (BasicMem X86_64) :=
    { init_frame with locals := locals1, next_stmt := init_frame.next_stmt + 1 }
  iexists [], fr1_pre
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only [fr1_pre]
  have hfr1_blk : fr1.func.blocks.get fr1.next_block = some blk0 := hblk0
  have hfr1_eq : (fr1.next_stmt == blk0.statements.len) = true := by
    simp [fr1, hinit, blk0, SpecList.len]
  have hfr1_arg_ty : fr1.func.locals.get { raw := mkName 1 } = some scRawPtrI32Ty := by
    dsimp only [fr1]; rw [hinit]; rfl
  have hfr1_arg_loc : fr1.locals.get { raw := mkName 1 } =
      some { addr := argPtr.addr, provenance := some (argId, ()) } := by
    cases argPtr; simp at harg_prov; rw [← harg_prov]
    dsimp only [fr1, locals1]; rw [hinit]; rfl
  have hfr1_old_ty : fr1.func.locals.get { raw := mkName 2 } = some scI32Ty := by
    dsimp only [fr1]; rw [hinit]; rfl
  have hfr1_old_loc : fr1.locals.get { raw := mkName 2 } =
      some { addr := old_addr, provenance := some (old_id, ()) } := by
    dsimp only [fr1, locals1]; rw [hinit]; rfl
  ihave ⟨#Hlp_arg, Harg_tok⟩ := sc_localPlace_of_stackSlotTok fr1 1 argId argPtr.addr scRawPtrI32Ty scSz8 scAl8
    hfr1_arg_ty hfr1_arg_loc $$ Harg_tok
  ihave ⟨#Hlp_old, Hold_tok⟩ := sc_localPlace_of_stackSlotTok fr1 2 old_id old_addr scI32Ty scSz4 scAl4
    hfr1_old_ty hfr1_old_loc $$ Hold_tok
  have h_old_pt_eq :
      ({ ptr := (⟨old_addr, some (old_id, ())⟩ : MrThinPtr).widen none, aligned := true } : MrPlace) =
        stackPlace old_id old_addr := rfl
  irevert Hold_uninit
  rw [h_old_pt_eq]
  iintro Hold_uninit
  iapply (scAtomicIncStep (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child TermPost ↑n
    (fun _ _ => iprop(False)) [] fr1 [] blk0 (scBb 1) 1 2 argId old_id argPtr.addr old_addr
    ptr γ_tok γ_cnt scQ1 hptr_al hfr1_blk hfr1_eq rfl) $$
    Hcinv Hown_cnt Htok Hlp_arg Harg_pts Hlp_old Hold_uninit
  iintro %oldVal _ Harg_pts' _ Hold_pts Hown_cnt'
  let fr2 := fr1.jumpToBlock (scBb 1)
  have hfr2_blk : fr2.func.blocks.get fr2.next_block = some blk1 := by
    change init_frame.func.blocks.get (scBb 1) = some blk1
    rw [hinit]; rfl
  have hfr2_eq : (fr2.next_stmt == blk1.statements.len) = false := rfl
  have hfr2_stmt : blk1.statements.indexAtM fr2.next_stmt = .ret (.StorageDead scWOld) := rfl
  have hrem1_old : fr2.locals.remove scWOld =
      (some { addr := old_addr, provenance := some (old_id, ()) }, init_frame.locals) := by
    dsimp only [fr2, fr1, StackFrame.jumpToBlock, locals1]
    rw [hinit]; rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child TermPost ↑n _
    [] fr2 [] blk1 (.StorageDead scWOld) hfr2_blk hfr2_eq hfr2_stmt)
  inext
  irevert Hold_pts
  rw [← h_old_pt_eq]
  iintro Hold_pts
  ihave Hsd := sc_lstmt_storageDead_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child TermPost ↑n
    { stack := [] ++ [fr2], state := .Enabled, unwind_payloads := [] }
    [] fr2 scWOld scI32Ty scSz4 scAl4
    { addr := old_addr, provenance := some (old_id, ()) } init_frame.locals old_id (.Int oldVal)
    rfl (by change init_frame.func.locals.indexAtM scWOld = .ret scI32Ty; rw [hinit]; rfl)
    scI32Ty_layout hrem1_old rfl $$ [Hold_tok Hold_pts]
  · iframe Hold_tok Hold_pts
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child
    (threadWP pc.env TermPost) NoErrPost ↑n) $$
    [Hown_cnt' Hoblig Hret_tok Hret_pts Harg_tok Harg_pts'] Hsd
  iintro %th2 %hth2
  subst hth2
  iexists [], { fr2 with locals := init_frame.locals }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  let fr3 : StackFrame (BasicMem X86_64) :=
    { init_frame with next_block := scBb 1, next_stmt := 1 }
  have hstk3 : ({
      stack := [] ++ [{ fr2 with locals := init_frame.locals, next_stmt := fr2.next_stmt + 1 }],
      state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)) =
    { stack := [fr3], state := .Enabled, unwind_payloads := [] } := by
    dsimp only [fr2, fr1, fr3, StackFrame.jumpToBlock]
    rfl
  dsimp only
  rw [hstk3]
  have hfr3_blk : fr3.func.blocks.get fr3.next_block = some blk1 := by
    dsimp only [fr3]; rw [hinit]; rfl
  have hfr3_locals : fr3.locals = (SpecMap.empty.insertOnly fr3.func.ret retPtr).insertOnly scWArg argPtr := by
    dsimp only [fr3]; rw [hinit]; rfl
  have hfr3_ret : fr3.func.locals.get fr3.func.ret = some MiniRust.unitTy := by
    dsimp only [fr3]; rw [hinit]; rfl
  have hfr3_arg : fr3.func.locals.get scWArg = some scRawPtrI32Ty := by
    dsimp only [fr3]; rw [hinit]; rfl
  have hfr3_ne : fr3.func.ret ≠ scWArg := by
    dsimp only [fr3]; rw [hinit]; exact (by decide : scWorkerFn.ret ≠ scWArg)
  have hfr3_pop : fr3.stack_pop_action = .BottomOfStack := by
    dsimp only [fr3]; rw [hinit]
  irevert Harg_pts'
  rw [← harg_pt_eq]
  iintro Harg_pts'
  ihave Harg_uninit := live_place_pts_to_uninit pc.env { ptr := argPtr.widen none, aligned := true } (.own 1)
    (.Ptr (ptr.widen none)) scRawPtrI32Ty $$ Harg_pts'
  iapply (lcfg_spawn_child_return (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt_child γf_child TermPost
    (fun _ _ => iprop(False)) spawnN γ_spawn ↑n fr3 [] blk1 scWArg scRawPtrI32Ty
    retPtr argPtr retId argId scSz8 scAl8 (CancelableInvariant.own γ_cnt scQ1)
    hfr3_blk rfl rfl hfr3_ne hfr3_pop hfr3_locals hfr3_ret hfr3_arg hret_prov harg_prov
    scRawPtrI32Ty_layout (scUnitTy_wf pc.env.prog))
  isplitl [Hret_tok]; · iexact Hret_tok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Harg_tok]; · iexact Harg_tok
  isplitl [Harg_uninit]; · iexact Harg_uninit
  isplitl [Hoblig]; · iexact Hoblig
  isplitl [Hown_cnt']; · inext; iexact Hown_cnt'
  iapply hterm_dl

end CounterInvariantAndLinking

section MainAndAdequacy

def scTermPost {GF : BundledGFunctors} [InvGS GF] [OutputGS GF]
    (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak => iprop(output_is .Stdout "" ∗ output_is .Stderr "")
  | .Deadlock => iprop(True)
  | _ => iprop(False)

def scTermOk (info : TerminationInfo) (out err : String) : Prop :=
  match info with
  | .MachineStop | .MemoryLeak => out = "" ∧ err = ""
  | .Deadlock => True
  | _ => False

private theorem scTermPost_deadlock {GF : BundledGFunctors} [InvGS GF] [OutputGS GF] :
    ⊢@{IProp GF} ▷ scTermPost .Deadlock := by
  iapply later_intro
  unfold scTermPost
  itrivial

private theorem scTermPost_agree {GF : BundledGFunctors} [InvGS GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ scTermPost info) ⊢@{IProp GF} |={⊤}=> ⌜scTermOk info out err⌝ := by
  unfold scTermPost scTermOk
  cases info with
  | MachineStop =>
    iintro ⟨Hinterp, Hout, Herr⟩
    ihave %h1 := output_agree .Stdout out err "" $$ Hinterp Hout
    ihave %h2 := output_agree .Stderr out err "" $$ Hinterp Herr
    imodintro; ipureintro; exact ⟨h1.symm, h2.symm⟩
  | MemoryLeak =>
    iintro ⟨Hinterp, Hout, Herr⟩
    ihave %h1 := output_agree .Stdout out err "" $$ Hinterp Hout
    ihave %h2 := output_agree .Stderr out err "" $$ Hinterp Herr
    imodintro; ipureintro; exact ⟨h1.symm, h2.symm⟩
  | Deadlock =>
    iintro _
    imodintro; ipureintro; trivial
  | _ =>
    iintro ⟨_, Hbot⟩
    iexfalso
    iexact Hbot

private theorem sc_inBounds_ptr_of_add4 (addr : Int) (hpos : addr > 0)
    (hinb : SpecInt.inBounds (addr + scSz4.bytes) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true := by
  have h8 : (0 : Nat) < (Target.ptrSize X86_64).raw := by decide
  rw [specInt_inBounds_unsigned_iff h8] at hinb ⊢
  have hbytes : scSz4.bytes = 4 := rfl
  rw [hbytes] at hinb
  omega

private theorem scMain_bb0_step_stmts {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (γt : LLBCThreadId) (γf : GName) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
    (fr0 : StackFrame (BasicMem X86_64))
    (retId : AllocId) (retPtr : MrThinPtr)
    (hfr0 : fr0 = {
      func := scMainFn
      locals := SpecMap.empty.insertOnly scMRet retPtr
      stack_pop_action := .BottomOfStack
      next_block := scBb 0
      next_stmt := 0
      extra := ()
    })
    (hret_prov : retPtr.provenance = some (retId, ())) :
    stackSlotTok X86_64 retId .Stack retPtr.addr Size.ZERO Align.ONE -∗
    live_place_pts_uninit X86_64 pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy -∗
    iprop(∀ (cnt_id ptr_id tid_id old_id tmp_id : AllocId)
        (cnt_addr ptr_addr tid_addr old_addr tmp_addr : Int),
      let cnt_thin : MrThinPtr := { addr := cnt_addr, provenance := some (cnt_id, ()) }
      let ptr_thin : MrThinPtr := { addr := ptr_addr, provenance := some (ptr_id, ()) }
      let tid_thin : MrThinPtr := { addr := tid_addr, provenance := some (tid_id, ()) }
      let old_thin : MrThinPtr := { addr := old_addr, provenance := some (old_id, ()) }
      let tmp_thin : MrThinPtr := { addr := tmp_addr, provenance := some (tmp_id, ()) }
      let locals5 :=
        ((((fr0.locals.insertOnly scMCounter cnt_thin).insertOnly scMPtr ptr_thin).insertOnly
          scMTid tid_thin).insertOnly scMOld old_thin).insertOnly scMTmp tmp_thin
      let fr7 : StackFrame (BasicMem X86_64) := { fr0 with locals := locals5, next_stmt := 7 }
      iprop(⌜cnt_addr > 0 ∧ scAl4.isAligned cnt_addr = true ∧
        SpecInt.inBounds cnt_addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr_addr > 0 ∧ scAl8.isAligned ptr_addr = true ∧
        tid_addr > 0 ∧ scAl4.isAligned tid_addr = true ∧
        old_addr > 0 ∧ scAl4.isAligned old_addr = true ∧
        tmp_addr > 0 ∧ Align.ONE.isAligned tmp_addr = true⌝ -∗
      stackSlotTok X86_64 retId .Stack retPtr.addr Size.ZERO Align.ONE -∗
      live_place_pts_uninit X86_64 pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy -∗
      stackSlotTok X86_64 cnt_id .Stack cnt_addr scSz4 scAl4 -∗
      live_place_pts X86_64 pc.env (stackPlace cnt_id cnt_addr) (.own 1) (.Int 0) scI32Ty -∗
      stackSlotTok X86_64 ptr_id .Stack ptr_addr scSz8 scAl8 -∗
      live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
        (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
      stackSlotTok X86_64 tid_id .Stack tid_addr scSz4 scAl4 -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) scU32Ty -∗
      stackSlotTok X86_64 old_id .Stack old_addr scSz4 scAl4 -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace old_id old_addr) (.own 1) scI32Ty -∗
      stackSlotTok X86_64 tmp_id .Stack tmp_addr Size.ZERO Align.ONE -∗
      live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
      LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
        { stack := [fr7], state := .Enabled, unwind_payloads := [] })) -∗
    LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
      { stack := [fr0], state := .Enabled, unwind_payloads := [] } := by
  subst hfr0
  iintro Hret_tok Hret_uninit Hcont
  let blk0 : BasicBlock := {
    statements := [
      .StorageLive scMCounter,
      .StorageLive scMPtr,
      .StorageLive scMTid,
      .StorageLive scMOld,
      .StorageLive scMTmp,
      .Assign (.Local scMCounter) (.Constant (.Int 0) scI32Ty),
      .Assign (.Local scMPtr) (.AddrOf (.Local scMCounter) (.Raw .None))
    ]
    terminator := .Call (.Constant (.FnPointer scSafeClientName) scFnPtrTy) .Rust
      [.ByValue (.Load (.Local scMPtr))] (.Local scMTmp) (some (scBb 1)) none
    kind := .Regular
  }
  have hblk0 : scMainFn.blocks.get (scBb 0) = some blk0 := rfl
  have hret_eq : retPtr = { addr := retPtr.addr, provenance := some (retId, ()) } := by
    cases retPtr; simp at hret_prov; rw [← hret_prov]
  -- Stmt 0: StorageLive scMCounter
  have hrem0 : (SpecMap.empty.insertOnly scMRet retPtr).remove scMCounter =
      (none, SpecMap.empty.insertOnly scMRet retPtr) := rfl
  let fr0' : StackFrame (BasicMem X86_64) := {
    func := scMainFn
    locals := SpecMap.empty.insertOnly scMRet retPtr
    stack_pop_action := .BottomOfStack
    next_block := scBb 0
    next_stmt := 0
    extra := ()
  }
  rw [show ([fr0'] : List (StackFrame (BasicMem X86_64))) = [] ++ [fr0'] from rfl]
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid _
    [] fr0' [] blk0 (.StorageLive scMCounter) hblk0 rfl rfl)
  inext
  ihave Hsl0 := sc_lstmt_storageLive (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
    { stack := [] ++ [fr0'], state := .Enabled, unwind_payloads := [] } [] fr0' scMCounter scI32Ty scSz4 scAl4
    fr0'.locals rfl rfl scI32Ty_layout hrem0 scSz4_valid $$ []
  · itrivial
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid) $$ [Hret_tok Hret_uninit Hcont] Hsl0
  iintro %th1 ⟨%cnt_id, %cnt_addr, ⟨%hcnt_pos, %hcnt_al, %hcnt_inb, %hth1⟩, Hcnt_tok, Hcnt_uninit⟩
  subst hth1
  let cnt_thin : MrThinPtr := { addr := cnt_addr, provenance := some (cnt_id, ()) }
  let locals1 := (SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin
  let fr1 : StackFrame (BasicMem X86_64) := { fr0' with locals := locals1, next_stmt := 1 }
  iexists [], { fr0' with locals := locals1 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk1 : ({
      stack := [] ++ [{ ({ fr0' with locals := locals1 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr0' with locals := locals1 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr0'], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr0'], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr1], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk1]
  have hblk1 : fr1.func.blocks.get fr1.next_block = some blk0 := hblk0
  -- Stmt 1: StorageLive scMPtr
  have hrem1 : fr1.locals.remove scMPtr = (none, fr1.locals) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid _
    [] fr1 [] blk0 (.StorageLive scMPtr) hblk1 rfl rfl)
  inext
  ihave Hsl1 := sc_lstmt_storageLive (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
    { stack := [] ++ [fr1], state := .Enabled, unwind_payloads := [] } [] fr1 scMPtr scRawPtrI32Ty scSz8 scAl8
    fr1.locals rfl rfl scRawPtrI32Ty_layout hrem1 scSz8_valid $$ []
  · itrivial
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid) $$ [Hret_tok Hret_uninit Hcnt_tok Hcnt_uninit Hcont] Hsl1
  iintro %th2 ⟨%ptr_id, %ptr_addr, ⟨%hptr_pos, %hptr_al, _, %hth2⟩, Hptr_tok, Hptr_uninit⟩
  subst hth2
  let ptr_thin : MrThinPtr := { addr := ptr_addr, provenance := some (ptr_id, ()) }
  let locals2 := locals1.insertOnly scMPtr ptr_thin
  let fr2 : StackFrame (BasicMem X86_64) := { fr1 with locals := locals2, next_stmt := 2 }
  iexists [], { fr1 with locals := locals2 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk2 : ({
      stack := [] ++ [{ ({ fr1 with locals := locals2 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr1 with locals := locals2 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr1], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr1], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr2], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk2]
  have hblk2 : fr2.func.blocks.get fr2.next_block = some blk0 := hblk0
  -- Stmt 2: StorageLive scMTid
  have hrem2 : fr2.locals.remove scMTid = (none, fr2.locals) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid _
    [] fr2 [] blk0 (.StorageLive scMTid) hblk2 rfl rfl)
  inext
  ihave Hsl2 := sc_lstmt_storageLive (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
    { stack := [] ++ [fr2], state := .Enabled, unwind_payloads := [] } [] fr2 scMTid scU32Ty scSz4 scAl4
    fr2.locals rfl rfl scU32Ty_layout hrem2 scSz4_valid $$ []
  · itrivial
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid) $$ [Hret_tok Hret_uninit Hcnt_tok Hcnt_uninit Hptr_tok Hptr_uninit Hcont] Hsl2
  iintro %th3 ⟨%tid_id, %tid_addr, ⟨%htid_pos, %htid_al, _, %hth3⟩, Htid_tok, Htid_uninit⟩
  subst hth3
  let tid_thin : MrThinPtr := { addr := tid_addr, provenance := some (tid_id, ()) }
  let locals3 := locals2.insertOnly scMTid tid_thin
  let fr3 : StackFrame (BasicMem X86_64) := { fr2 with locals := locals3, next_stmt := 3 }
  iexists [], { fr2 with locals := locals3 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk3 : ({
      stack := [] ++ [{ ({ fr2 with locals := locals3 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr2 with locals := locals3 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr2], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr2], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr3], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk3]
  have hblk3 : fr3.func.blocks.get fr3.next_block = some blk0 := hblk0
  -- Stmt 3: StorageLive scMOld
  have hrem3 : fr3.locals.remove scMOld = (none, fr3.locals) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid _
    [] fr3 [] blk0 (.StorageLive scMOld) hblk3 rfl rfl)
  inext
  ihave Hsl3 := sc_lstmt_storageLive (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
    { stack := [] ++ [fr3], state := .Enabled, unwind_payloads := [] } [] fr3 scMOld scI32Ty scSz4 scAl4
    fr3.locals rfl rfl scI32Ty_layout hrem3 scSz4_valid $$ []
  · itrivial
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid) $$
    [Hret_tok Hret_uninit Hcnt_tok Hcnt_uninit Hptr_tok Hptr_uninit Htid_tok Htid_uninit Hcont] Hsl3
  iintro %th4 ⟨%old_id, %old_addr, ⟨%hold_pos, %hold_al, _, %hth4⟩, Hold_tok, Hold_uninit⟩
  subst hth4
  let old_thin : MrThinPtr := { addr := old_addr, provenance := some (old_id, ()) }
  let locals4 := locals3.insertOnly scMOld old_thin
  let fr4 : StackFrame (BasicMem X86_64) := { fr3 with locals := locals4, next_stmt := 4 }
  iexists [], { fr3 with locals := locals4 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk4 : ({
      stack := [] ++ [{ ({ fr3 with locals := locals4 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr3 with locals := locals4 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr3], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr3], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr4], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk4]
  have hblk4 : fr4.func.blocks.get fr4.next_block = some blk0 := hblk0
  -- Stmt 4: StorageLive scMTmp
  have hrem4 : fr4.locals.remove scMTmp = (none, fr4.locals) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid _
    [] fr4 [] blk0 (.StorageLive scMTmp) hblk4 rfl rfl)
  inext
  ihave Hsl4 := sc_lstmt_storageLive (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid
    { stack := [] ++ [fr4], state := .Enabled, unwind_payloads := [] } [] fr4 scMTmp MiniRust.unitTy Size.ZERO Align.ONE
    fr4.locals rfl rfl scUnitTy_layout hrem4 scSz0_valid $$ []
  · itrivial
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid) $$
    [Hret_tok Hret_uninit Hcnt_tok Hcnt_uninit Hptr_tok Hptr_uninit Htid_tok Htid_uninit Hold_tok Hold_uninit Hcont] Hsl4
  iintro %th5 ⟨%tmp_id, %tmp_addr, ⟨%htmp_pos, %htmp_al, _, %hth5⟩, Htmp_tok, Htmp_uninit⟩
  subst hth5
  let tmp_thin : MrThinPtr := { addr := tmp_addr, provenance := some (tmp_id, ()) }
  let locals5 := locals4.insertOnly scMTmp tmp_thin
  let fr5 : StackFrame (BasicMem X86_64) := { fr4 with locals := locals5, next_stmt := 5 }
  iexists [], { fr4 with locals := locals5 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk5 : ({
      stack := [] ++ [{ ({ fr4 with locals := locals5 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr4 with locals := locals5 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr4], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr4], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk5]
  have hblk5 : fr5.func.blocks.get fr5.next_block = some blk0 := hblk0
  -- Stmt 5: Assign (.Local scMCounter) (.Constant (.Int 0) scI32Ty)
  have hfr5_cnt_loc : fr5.locals.get { raw := mkName 1 } = some cnt_thin := rfl
  have hfr5_ptr_loc : fr5.locals.get { raw := mkName 2 } = some ptr_thin := rfl
  have hcur5 : ({ stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem X86_64)).curFrame = .ret fr5 :=
    Thread.curFrame_append_singleton [] fr5 .Enabled []
  ihave ⟨#Hlp_cnt5, Hcnt_tok⟩ := sc_localPlace_of_stackSlotTok fr5 1 cnt_id cnt_addr scI32Ty scSz4 scAl4
    rfl hfr5_cnt_loc $$ Hcnt_tok
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid _
    [] fr5 [] blk0 (.Assign (.Local scMCounter) (.Constant (.Int 0) scI32Ty)) hblk5 rfl rfl)
  inext
  irevert Hcnt_uninit
  rw [show ({ ptr := ThinPointer.widen { addr := cnt_addr, provenance := some (cnt_id, ()) } none, aligned := true } : MrPlace) =
    stackPlace cnt_id cnt_addr from rfl]
  iintro Hcnt_uninit
  ihave Hasg0 := lstmt_assign_uninit_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid (F₁ := ⊤) (F₂ := ⊤) (F₃ := ⊤)
    { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] }
    (.Local scMCounter) (.Constant (.Int 0) scI32Ty)
    (fun th => iprop(⌜th = { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] }⌝ ∗
      live_place_pts X86_64 pc.env (stackPlace cnt_id cnt_addr) (.own 1) (.Int 0) scI32Ty))
    (iprop(localPlace X86_64 fr5 1 cnt_id cnt_addr scI32Ty scSz4 scAl4 ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace cnt_id cnt_addr) (.own 1) scI32Ty))
    ?_ $$ [Hcnt_uninit]
  · iintro ⟨#Hlp_cnt5', Hcnt_uninit⟩
    ihave Hpl := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
      { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] }
      fr5 1 cnt_id cnt_addr scI32Ty scSz4 scAl4 hcur5 $$ Hlp_cnt5'
    rw [show scMCounter = ⟨mkName 1⟩ from rfl]
    iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcnt_uninit] Hpl
    iintro %p_dst %ty_dst ⟨%hp_dst, %hty_dst⟩
    subst hp_dst hty_dst
    ihave Hv := lval_const_int (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
      { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] } 0 scI32Ty $$ []
    · itrivial
    iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcnt_uninit] Hv
    iintro %v_src %ty_src ⟨%hv_src, %hty_src⟩
    subst hv_src hty_src
    isplitr; · ipureintro; exact ⟨rfl, scWidePtrWf, scI32Ty_wf pc.env.prog⟩
    isplitl [Hcnt_uninit]; · iexact Hcnt_uninit
    isplitr
    · rw [show scI32Ty = .Int scI32IntTy from rfl]
      iapply (scValValid_int pc.env 0 scI32IntTy scI32_canRep_0); itrivial
    iintro Hcnt_pts
    isplitr; · ipureintro; rfl
    iexact Hcnt_pts
  · isplitr; · iexact Hlp_cnt5
    iexact Hcnt_uninit
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid) $$
    [Hret_tok Hret_uninit Hcnt_tok Hptr_tok Hptr_uninit Htid_tok Htid_uninit Hold_tok Hold_uninit Htmp_tok Htmp_uninit Hcont] Hasg0
  iintro %th6 ⟨%hth6, Hcnt_pts⟩
  subst hth6
  let fr6 : StackFrame (BasicMem X86_64) := { fr5 with next_stmt := 6 }
  iexists [], fr5
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk6 : ({
      stack := [] ++ [{ fr5 with next_stmt := fr5.next_stmt + 1 }],
      state := ({ stack := [] ++ [fr5], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr5], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr6], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk6]
  have hblk6 : fr6.func.blocks.get fr6.next_block = some blk0 := hblk0
  -- Stmt 6: Assign (.Local scMPtr) (.AddrOf (.Local scMCounter) (.Raw .None))
  have hfr6_cnt_loc : fr6.locals.get { raw := mkName 1 } = some cnt_thin := hfr5_cnt_loc
  have hfr6_ptr_loc : fr6.locals.get { raw := mkName 2 } = some ptr_thin := hfr5_ptr_loc
  have hcur6 : ({ stack := [] ++ [fr6], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem X86_64)).curFrame = .ret fr6 :=
    Thread.curFrame_append_singleton [] fr6 .Enabled []
  ihave ⟨#Hlp_cnt6, Hcnt_tok⟩ := sc_localPlace_of_stackSlotTok fr6 1 cnt_id cnt_addr scI32Ty scSz4 scAl4
    rfl hfr6_cnt_loc $$ Hcnt_tok
  ihave ⟨#Hlp_ptr6, Hptr_tok⟩ := sc_localPlace_of_stackSlotTok fr6 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8
    rfl hfr6_ptr_loc $$ Hptr_tok
  have hcnt_inb_ptr : SpecInt.inBounds cnt_addr .Unsigned (Target.ptrSize X86_64) = true :=
    sc_inBounds_ptr_of_add4 cnt_addr hcnt_pos hcnt_inb
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid _
    [] fr6 [] blk0 (.Assign (.Local scMPtr) (.AddrOf (.Local scMCounter) (.Raw .None))) hblk6 rfl rfl)
  inext
  irevert Hptr_uninit
  rw [show ({ ptr := ThinPointer.widen { addr := ptr_addr, provenance := some (ptr_id, ()) } none, aligned := true } : MrPlace) =
    stackPlace ptr_id ptr_addr from rfl]
  iintro Hptr_uninit
  ihave Hasg1 := lstmt_assign_uninit_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid (F₁ := ⊤) (F₂ := ⊤) (F₃ := ⊤)
    { stack := [] ++ [fr6], state := .Enabled, unwind_payloads := [] }
    (.Local scMPtr) (.AddrOf (.Local scMCounter) (.Raw .None))
    (fun th => iprop(⌜th = { stack := [] ++ [fr6], state := .Enabled, unwind_payloads := [] }⌝ ∗
      live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
        (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty))
    (iprop(localPlace X86_64 fr6 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 ∗
      localPlace X86_64 fr6 1 cnt_id cnt_addr scI32Ty scSz4 scAl4 ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1) scRawPtrI32Ty))
    ?_ $$ [Hptr_uninit]
  · iintro ⟨#Hlp_ptr6', #Hlp_cnt6', Hptr_uninit⟩
    ihave Hpl := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
      { stack := [] ++ [fr6], state := .Enabled, unwind_payloads := [] }
      fr6 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 hcur6 $$ Hlp_ptr6'
    rw [show scMPtr = ⟨mkName 2⟩ from rfl]
    iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hptr_uninit] Hpl
    iintro %p_dst %ty_dst ⟨%hp_dst, %hty_dst⟩
    subst hp_dst hty_dst
    ihave Haddr := lval_addrOf_raw (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F₁ := ⊤) (F₂ := ⊤)
      { stack := [] ++ [fr6], state := .Enabled, unwind_payloads := [] }
      (.Local scMCounter) .None
      (fun mv mty => iprop(⌜mv = .Ptr (cnt_thin.widen none) ∧ mty = scRawPtrI32Ty⌝))
      (localPlace X86_64 fr6 1 cnt_id cnt_addr scI32Ty scSz4 scAl4) ?_ $$ Hlp_cnt6'
    · iintro #Hlp_c
      ihave Hpl_c := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
        (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
        { stack := [] ++ [fr6], state := .Enabled, unwind_payloads := [] }
        fr6 1 cnt_id cnt_addr scI32Ty scSz4 scAl4 hcur6 $$ Hlp_c
      rw [show scMCounter = ⟨mkName 1⟩ from rfl]
      iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
        (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl_c
      iintro %p_c %ty_c ⟨%hp_c, %hty_c⟩
      subst hp_c hty_c
      isplitr; · ipureintro; exact ⟨by simp, hcnt_inb_ptr, trivial⟩
      ipureintro; exact ⟨rfl, rfl⟩
    iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hptr_uninit] Haddr
    iintro %v_src %ty_src ⟨%hv_src, %hty_src⟩
    subst hv_src hty_src
    isplitr; · ipureintro; exact ⟨rfl, scWidePtrWf, scRawPtrI32Ty_wf pc.env.prog⟩
    isplitl [Hptr_uninit]; · iexact Hptr_uninit
    isplitr
    · iapply (scValValid_rawPtr pc.env cnt_thin hcnt_inb_ptr); itrivial
    iintro Hptr_pts
    isplitr; · ipureintro; rfl
    iexact Hptr_pts
  · isplitr; · iexact Hlp_ptr6
    isplitr; · iexact Hlp_cnt6
    iexact Hptr_uninit
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env TermPost) NoErrPost tid) $$
    [Hret_tok Hret_uninit Hcnt_tok Hcnt_pts Hptr_tok Htid_tok Htid_uninit Hold_tok Hold_uninit Htmp_tok Htmp_uninit Hcont] Hasg1
  iintro %th7 ⟨%hth7, Hptr_pts⟩
  subst hth7
  let fr7 : StackFrame (BasicMem X86_64) := { fr0' with locals := locals5, next_stmt := 7 }
  iexists [], fr6
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk7 : ({
      stack := [] ++ [{ fr6 with next_stmt := fr6.next_stmt + 1 }],
      state := ({ stack := [] ++ [fr6], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr6], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [fr7], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk7]
  irevert Htid_uninit Hold_uninit Htmp_uninit
  rw [
    show ({ ptr := ThinPointer.widen { addr := tid_addr, provenance := some (tid_id, ()) } none, aligned := true } : MrPlace) =
      stackPlace tid_id tid_addr from rfl,
    show ({ ptr := ThinPointer.widen { addr := old_addr, provenance := some (old_id, ()) } none, aligned := true } : MrPlace) =
      stackPlace old_id old_addr from rfl,
    show ({ ptr := ThinPointer.widen { addr := tmp_addr, provenance := some (tmp_id, ()) } none, aligned := true } : MrPlace) =
      stackPlace tmp_id tmp_addr from rfl]
  iintro Htid_uninit Hold_uninit Htmp_uninit
  ihave Htmp_pts := scLivePlace_unit_of_uninit pc.env (stackPlace tmp_id tmp_addr) $$ Htmp_uninit
  ihave Hcont' := Hcont $$ %cnt_id %ptr_id %tid_id %old_id %tmp_id %cnt_addr %ptr_addr %tid_addr %old_addr %tmp_addr
  iapply Hcont' $$ [] Hret_tok Hret_uninit Hcnt_tok Hcnt_pts Hptr_tok Hptr_pts
    Htid_tok Htid_uninit Hold_tok Hold_uninit Htmp_tok Htmp_pts
  ipureintro
  exact ⟨hcnt_pos, hcnt_al, hcnt_inb_ptr, hptr_pos, hptr_al,
    htid_pos, htid_al, hold_pos, hold_al, htmp_pos, htmp_al⟩

private theorem scMain_bb0_to_bb1 {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = showcaseProg)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (γt : LLBCThreadId) (γf : GName) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
    (retPtr : MrThinPtr)
    (cnt_id ptr_id tid_id old_id tmp_id : AllocId)
    (cnt_addr ptr_addr tid_addr old_addr tmp_addr : Int)
    (fnPtr_safe fnPtr_unsafe : MrThinPtr)
    (hcnt_al : scAl4.isAligned cnt_addr = true)
    (hdom_safe : FnPtrDomValid pc.env scSafeClientName fnPtr_safe)
    (hdom_unsafe : FnPtrDomValid pc.env scUnsafeIncName fnPtr_unsafe) :
    let cnt_thin : MrThinPtr := { addr := cnt_addr, provenance := some (cnt_id, ()) }
    let ptr_thin : MrThinPtr := { addr := ptr_addr, provenance := some (ptr_id, ()) }
    let tid_thin : MrThinPtr := { addr := tid_addr, provenance := some (tid_id, ()) }
    let old_thin : MrThinPtr := { addr := old_addr, provenance := some (old_id, ()) }
    let tmp_thin : MrThinPtr := { addr := tmp_addr, provenance := some (tmp_id, ()) }
    let locals5 :=
      (((((SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin).insertOnly
        scMPtr ptr_thin).insertOnly scMTid tid_thin).insertOnly scMOld old_thin).insertOnly scMTmp tmp_thin
    let fr7 : StackFrame (BasicMem X86_64) := {
      func := scMainFn
      locals := locals5
      stack_pop_action := .BottomOfStack
      next_block := scBb 0
      next_stmt := 7
      extra := ()
    }
    let p_cnt : MrPlace := stackPlace cnt_id cnt_addr
    live_place_pts X86_64 pc.env p_cnt (.own 1) (.Int 0) scI32Ty -∗
    localPlace X86_64 fr7 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 -∗
    live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
      (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
    localPlace X86_64 fr7 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE -∗
    live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
    (∀ γ_tok γ_cnt,
      cntCinv γ_cnt pc.env p_cnt γ_tok -∗
      CancelableInvariant.own γ_cnt 1 -∗
      arcShare γ_tok scQ2 -∗
      live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
        (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
      live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
      LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
        { stack := [fr7.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := [] }) -∗
    LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
      { stack := [fr7], state := .Enabled, unwind_payloads := [] } := by
  intro cnt_thin ptr_thin tid_thin old_thin tmp_thin locals5 fr7 p_cnt
  iintro Hcnt_pts #Hlp_ptr Hptr_pts #Hlp_tmp Htmp_pts Hcont
  iapply (LCfgWP_fupd (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid (F := ⊤) exits)
  imod (arcGhost_alloc (GF := ArcShowcaseGF)) with ⟨%γ_tok, Hshare_1, _Hexcl⟩
  icases Hshare_1 with ⟨Htok_a, Htok_b⟩
  icases Htok_a with ⟨Htok_0, Htok_safe⟩
  ihave Hcinv_mod := CancelableInvariant.alloc (GF := ArcShowcaseGF) ⊤ cntN (cntBody pc.env p_cnt γ_tok)
    $$ [Hcnt_pts Htok_0]
  · inext
    unfold cntBody
    iexists 0
    isplitr; · ipureintro; left; rfl
    isplitl [Hcnt_pts]; · iexact Hcnt_pts
    have hif0 : (if (0 : Int) = 0 then scQ1 else if (0 : Int) = 1 then scQ2 else if (0 : Int) = 2 then scQ3 else 1) = scQ1 := rfl
    rw [hif0]
    iexact Htok_0
  imod Hcinv_mod with ⟨%γ_cnt, #Hcinv, Hown_1⟩
  icases Hown_1 with ⟨Hown_q2, Hown_q2'⟩
  icases Hown_q2' with ⟨Hown_safe, Hown_keep1⟩
  icases scLinkedSpecs_via_loeb pc hprog TermPost p_cnt γ_tok γ_cnt fnPtr_unsafe hdom_unsafe with #Hspecs
  imodintro
  have hcur : ({ stack := [] ++ [fr7], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem X86_64)).curFrame = .ret fr7 :=
    Thread.curFrame_append_singleton [] fr7 .Enabled []
  let blk0 : BasicBlock := {
    statements := [
      .StorageLive scMCounter,
      .StorageLive scMPtr,
      .StorageLive scMTid,
      .StorageLive scMOld,
      .StorageLive scMTmp,
      .Assign (.Local scMCounter) (.Constant (.Int 0) scI32Ty),
      .Assign (.Local scMPtr) (.AddrOf (.Local scMCounter) (.Raw .None))
    ]
    terminator := .Call (.Constant (.FnPointer scSafeClientName) scFnPtrTy) .Rust
      [.ByValue (.Load (.Local scMPtr))] (.Local scMTmp) (some (scBb 1)) none
    kind := .Regular
  }
  have hblk0 : fr7.func.blocks.get fr7.next_block = some blk0 := rfl
  have heq7 : (fr7.next_stmt == blk0.statements.len) = true := rfl
  have hget_safe : pc.env.prog.functions.get scSafeClientName = some scSafeClientFn := by
    rw [hprog]; rfl
  have hwf_safe : scSafeClientFn.Wf X86_64 pc.env.prog ∧ scSafeClientFn.localsValidSize X86_64 = true := by
    have := function_wf_of_initOk showcaseProg_initOk (fnName := scSafeClientName) (fn := scSafeClientFn) rfl
    rw [hprog]; exact this
  have hci : Poly.CalleeInst X86_64 pc.bundle pc.env.prog scTbl
      (InstCtx.empty (GF := ArcShowcaseGF) (pc := pc) (sem := SemCtx.empty)).monoEnv
      (.Fun { funId := scSafeClientFunId, typeArgs := [], constArgs := [], traitRefs := [] })
      (some scSafeClientName) := by
    refine .mono _ { funId := scSafeClientFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
      scSafeClientName scSafeClientFn rfl rfl hget_safe
  have hres : Poly.resolveCalleeFull? X86_64 pc.bundle
      (InstCtx.empty (GF := ArcShowcaseGF) (pc := pc) (sem := SemCtx.empty)).monoEnv
      (.Fun { funId := scSafeClientFunId, typeArgs := [], constArgs := [], traitRefs := [] }) =
      .ok (.mono { funId := scSafeClientFunId, env := (InstCtx.empty (GF := ArcShowcaseGF) (pc := pc) (sem := SemCtx.empty)).monoEnv }) := rfl
  let pspec : PolyFnSpec X86_64 ArcShowcaseGF pc SemCtx.empty := {
    validInst := fun κ => κ.tyArgs = [] ∧ κ.constArgs = [] ∧ κ.traitArgs = []
    spec := fun _ _ => scIncSpec pc p_cnt γ_tok γ_cnt
  }
  have hpoly : scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt scSafeClientFunId = some pspec := by
    unfold scPolySpecs; simp [pspec]
  have hval_spec : pspec.validInst
      (InstCtx.empty (GF := ArcShowcaseGF) (pc := pc) (sem := SemCtx.empty)) := ⟨rfl, rfl, rfl⟩
  rw [show ([fr7] : List (StackFrame (BasicMem X86_64))) = [] ++ [fr7] from rfl]
  iapply (lcfg_call_poly_direct_live scWidePtrWf (pc := pc) (sem := SemCtx.empty)
    (InstCtx.empty) (InstCtx.empty) γt γf TermPost tid exits [] fr7 [] blk0 scTbl
    (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt) (scUnsafeSpecs pc p_cnt γ_tok γ_cnt)
    scSafeClientFunId [] [] [] scSafeClientName .Rust
    [.ByValue (.Load (.Local scMPtr))] (.Local scMTmp) (scBb 1) none
    pspec hval_spec fnPtr_safe
    (iprop(LAllPolyAndUnsafeSpecs pc SemCtx.empty scTbl TermPost
      (scPolySpecs pc SemCtx.empty p_cnt γ_tok γ_cnt) (scUnsafeSpecs pc p_cnt γ_tok γ_cnt) ∗
      localPlace X86_64 fr7 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE ∗
      localPlace X86_64 fr7 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 ∗
      live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy ∗
      live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
        (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty ∗
      cntCinv γ_cnt pc.env p_cnt γ_tok ∗
      CancelableInvariant.own γ_cnt scQ1 ∗
      arcShare γ_tok scQ1 ∗
      (CancelableInvariant.own γ_cnt scQ1 -∗
        live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
          (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
        live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
        LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
          { stack := [] ++ [fr7.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := [] })))
    hblk0 heq7 rfl hci hres hpoly hdom_safe)
  · iintro ⟨#Hall, #Hlp_t, #Hlp_p, Htmp_p, Hptr_p, #Hci, Hown_s, Htok_s, Hk⟩
    isplitr; · iexact Hall
    ihave Hpl := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
      { stack := [] ++ [fr7], state := .Enabled, unwind_payloads := [] }
      fr7 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE hcur $$ Hlp_t
    rw [show scMTmp = ⟨mkName 5⟩ from rfl]
    iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Htmp_p Hptr_p Hown_s Htok_s Hk] Hpl
    iintro %ret_place %ret_ty ⟨%hrp, %hrty⟩
    subst hrp hrty
    iexists unitValue
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Htmp_p]; · iexact Htmp_p
    ihave Hld := lval_load_local_noSafePtrs_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (F := ⊤)
      { stack := [] ++ [fr7], state := .Enabled, unwind_payloads := [] }
      fr7 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 (.own 1) (.Ptr (cnt_thin.widen none))
      hcur (scRawPtrI32Ty_wf pc.env.prog) scRawPtrI32Ty_noSafePtrs $$ Hlp_p Hptr_p
    iapply (sc_largList_cons (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid
      { stack := [] ++ [fr7], state := .Enabled, unwind_payloads := [] }
      (.ByValue (.Load (.Local scMPtr))) [])
    iapply larg_byValue
    rw [show scMPtr = ⟨mkName 2⟩ from rfl]
    iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$ [Hown_s Htok_s Hk] Hld
    iintro %av %aty ⟨⟨%hav, %haty⟩, Hptr_p4⟩
    subst hav haty
    ihave Hnil := LArgListWP_nil (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid (F := ⊤)
      { stack := [] ++ [fr7], state := .Enabled, unwind_payloads := [] } $$ []
    · itrivial
    iapply (LArgListWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) tid) $$ [Hptr_p4 Hown_s Htok_s Hk] Hnil
    iintro %evalRest %heval
    subst heval
    iexists scSafeClientFn, MiniRust.unitTy
    isplitr
    · ipureintro
      refine ⟨hget_safe, hwf_safe.1, hwf_safe.2, rfl, rfl, checkAbiCompatibility_unitTy, rfl, ?_⟩
      intro loc cval cty hmem
      simp [scSafeClientFn] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨scRawPtrI32Ty, rfl, sc_checkAbi_rawPtr, scRawPtrI32Ty_wf pc.env.prog⟩
    ihave ⟨#Hv_ptr, Hptr_p5⟩ := scLivePlace_rawPtr_valid pc.env (stackPlace ptr_id ptr_addr) (.own 1) cnt_thin $$ Hptr_p4
    isplitr
    · unfold listSep; isplitr; · iexact Hv_ptr
      unfold listSep; itrivial
    isplitl [Hown_s Htok_s]
    · dsimp only [pspec, scIncSpec]
      iexists cnt_thin
      isplitr; · ipureintro; exact ⟨rfl, rfl, hcnt_al⟩
      isplitr; · unfold cntCinv; iexact Hci
      iframe Hown_s Htok_s
    iintro %ret_val %cth %hjmp Hpost Htmp_p'
    icases sc_incSpec_post_elim pc p_cnt γ_tok γ_cnt γt ret_val $$ Hpost with ⟨%hrv, Hown_s'⟩
    subst hrv
    have hcth_eq : cth = { stack := [] ++ [fr7.jumpToBlock (scBb 1)], state := .Enabled, unwind_payloads := [] } := by
      have hj := Thread.jumpToBlock_append_singleton (M := BasicMem X86_64) [] fr7 .Enabled [] (scBb 1)
      exact (ITree.ret.inj (hj.symm.trans hjmp)).symm
    subst hcth_eq
    iapply Hk $$ Hown_s' Hptr_p5 Htmp_p'
  · inext
    isplitr; · iexact Hspecs
    isplitr; · iexact Hlp_tmp
    isplitr; · iexact Hlp_ptr
    isplitl [Htmp_pts]; · iexact Htmp_pts
    isplitl [Hptr_pts]; · iexact Hptr_pts
    isplitr; · unfold cntCinv; iexact Hcinv
    isplitl [Hown_safe]; · iexact Hown_safe
    isplitl [Htok_safe]; · iexact Htok_safe
    iintro Hown_s' Hptr_pts' Htmp_pts'
    icombine Hown_keep1 Hown_s' as Hown_q2''
    icombine Hown_q2 Hown_q2'' as Hown_1'
    ihave Hcont' := Hcont $$ %γ_tok %γ_cnt
    rw [List.nil_append]
    iapply Hcont' $$ [] Hown_1' Htok_b Hptr_pts' Htmp_pts'
    unfold cntCinv; iexact Hcinv

private theorem sc_localPlace_jumpToBlock {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (fr : StackFrame (BasicMem X86_64)) (nb : BbName) (idx : Nat) (id : AllocId) (ba : Int)
    (ty : Ty) (sz : Size) (al : Align) :
    localPlace X86_64 fr idx id ba ty sz al ⊢@{IProp GF}
      localPlace X86_64 (fr.jumpToBlock nb) idx id ba ty sz al := by
  unfold localPlace StackFrame.jumpToBlock
  iintro H; iexact H

private theorem scMain_bb1_to_bb4 {hlc : HasLC}
    [InvGS_gen hlc ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = showcaseProg)
    (TermPost : TerminationInfo → IProp ArcShowcaseGF)
    (hterm_dl : ⊢@{IProp ArcShowcaseGF} ▷ TermPost .Deadlock)
    (γt : LLBCThreadId) (γf : GName) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
    (retPtr : MrThinPtr)
    (cnt_id ptr_id tid_id old_id tmp_id : AllocId)
    (cnt_addr ptr_addr tid_addr old_addr tmp_addr : Int)
    (fnPtr_worker : MrThinPtr)
    (hcnt_al : scAl4.isAligned cnt_addr = true)
    (hcnt_inb : SpecInt.inBounds cnt_addr .Unsigned (Target.ptrSize X86_64) = true)
    (hdom_worker : FnPtrDomValid pc.env scWorkerName fnPtr_worker)
    (γ_tok γ_cnt : GName) :
    let cnt_thin : MrThinPtr := { addr := cnt_addr, provenance := some (cnt_id, ()) }
    let ptr_thin : MrThinPtr := { addr := ptr_addr, provenance := some (ptr_id, ()) }
    let tid_thin : MrThinPtr := { addr := tid_addr, provenance := some (tid_id, ()) }
    let old_thin : MrThinPtr := { addr := old_addr, provenance := some (old_id, ()) }
    let tmp_thin : MrThinPtr := { addr := tmp_addr, provenance := some (tmp_id, ()) }
    let locals5 :=
      (((((SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin).insertOnly
        scMPtr ptr_thin).insertOnly scMTid tid_thin).insertOnly scMOld old_thin).insertOnly scMTmp tmp_thin
    let fr_bb1 : StackFrame (BasicMem X86_64) := {
      func := scMainFn
      locals := locals5
      stack_pop_action := .BottomOfStack
      next_block := scBb 1
      next_stmt := 0
      extra := ()
    }
    let p_cnt : MrPlace := stackPlace cnt_id cnt_addr
    thread_count 1 -∗
    cntCinv γ_cnt pc.env p_cnt γ_tok -∗
    CancelableInvariant.own γ_cnt 1 -∗
    arcShare γ_tok scQ2 -∗
    localPlace X86_64 fr_bb1 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 -∗
    live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
      (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
    localPlace X86_64 fr_bb1 3 tid_id tid_addr scU32Ty scSz4 scAl4 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) scU32Ty -∗
    localPlace X86_64 fr_bb1 4 old_id old_addr scI32Ty scSz4 scAl4 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace old_id old_addr) (.own 1) scI32Ty -∗
    localPlace X86_64 fr_bb1 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE -∗
    live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
    (∀ oldVal : Int,
      thread_count 2 -∗
      CancelableInvariant.own γ_cnt scQ2 -∗
      CancelableInvariant.own γ_cnt scQ1 -∗
      ▷ CancelableInvariant.own γ_cnt scQ1 -∗
      live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
        (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
      live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty -∗
      live_place_pts X86_64 pc.env (stackPlace old_id old_addr) (.own 1) (.Int oldVal) scI32Ty -∗
      live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
      LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
        { stack := [fr_bb1.jumpToBlock (scBb 4)], state := .Enabled, unwind_payloads := [] }) -∗
    LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
      { stack := [fr_bb1], state := .Enabled, unwind_payloads := [] } := by
  intro cnt_thin ptr_thin tid_thin old_thin tmp_thin locals5 fr_bb1 p_cnt
  iintro Htc1 #Hcinv Hown_1 Htok_q2 #Hlp_ptr1 Hptr_pts #Hlp_tid1 Htid_uninit
    #Hlp_old1 Hold_uninit #Hlp_tmp1 Htmp_pts Hcont
  icases Htok_q2 with ⟨Htok_child, Htok_main⟩
  icases Hown_1 with ⟨Hown_q2, Hown_q2'⟩
  icases Hown_q2' with ⟨Hown_child, Hown_keep⟩
  have hget_worker : pc.env.prog.functions.get scWorkerName = some scWorkerFn := by
    rw [hprog]; rfl
  have hfrom_worker := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env scWorkerName scWorkerFn fnPtr_worker
    hget_worker hdom_worker.1 hdom_worker.2
  have hwf_ptr : scRawPtrI32Ty.Wf X86_64 pc.env.prog := scRawPtrI32Ty_wf pc.env.prog
  have hwf_u32 : scU32Ty.Wf X86_64 pc.env.prog := scU32Ty_wf pc.env.prog
  have hwf_unit : MiniRust.unitTy.Wf X86_64 pc.env.prog := scUnitTy_wf pc.env.prog
  let blk1 : BasicBlock := {
    statements := []
    terminator := .Intrinsic .Spawn
      [.Constant (.FnPointer scWorkerName) scFnPtrTy, .Load (.Local scMPtr)]
      (.Local scMTid) (some (scBb 2))
    kind := .Regular
  }
  let blk2 : BasicBlock := {
    statements := []
    terminator := .Intrinsic (.AtomicFetchAndOp .Add)
      [.Load (.Local scMPtr), .Constant (.Int 1) scI32Ty]
      (.Local scMOld) (some (scBb 3))
    kind := .Regular
  }
  let blk3 : BasicBlock := {
    statements := []
    terminator := .Intrinsic .Join [.Load (.Local scMTid)] (.Local scMTmp) (some (scBb 4))
    kind := .Regular
  }
  have hblk1 : fr_bb1.func.blocks.get fr_bb1.next_block = some blk1 := rfl
  have hcur1 : ({ stack := [] ++ [fr_bb1], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem X86_64)).curFrame = .ret fr_bb1 :=
    Thread.curFrame_append_singleton [] fr_bb1 .Enabled []
  let Qspawn : ThreadId → IProp ArcShowcaseGF := fun _ => CancelableInvariant.own γ_cnt scQ1
  -- Block 1: Intrinsic .Spawn
  rw [show ([fr_bb1] : List (StackFrame (BasicMem X86_64))) = [] ++ [fr_bb1] from rfl]
  iapply (lcfg_spawn scWidePtrWf (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid exits
    [] fr_bb1 [] blk1 [.Constant (.FnPointer scWorkerName) scFnPtrTy, .Load (.Local scMPtr)]
    (.Local scMTid) (scBb 2) spawnN 1 Qspawn (.Ptr (fnPtr_worker.widen none)) scFnPtrTy scWorkerFn
    scWArg scRawPtrI32Ty (.Ptr (cnt_thin.widen none)) (.Raw .None) scU32IntTy scSz8 scAl8
    hfrom_worker rfl rfl (by decide : scWorkerFn.ret ≠ scWArg) rfl rfl sc_checkAbi_rawPtr
    scRawPtrI32Ty_layout hwf_ptr hwf_u32 scU32_canRep_1 scSz0_valid scSz8_valid hblk1 rfl rfl
    (iprop(thread_count 1 ∗
      cntCinv γ_cnt pc.env p_cnt γ_tok ∗
      CancelableInvariant.own γ_cnt scQ2 ∗
      CancelableInvariant.own γ_cnt scQ1 ∗
      CancelableInvariant.own γ_cnt scQ1 ∗
      arcShare γ_tok scQ1 ∗
      arcShare γ_tok scQ1 ∗
      localPlace X86_64 fr_bb1 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 ∗
      live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
        (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty ∗
      localPlace X86_64 fr_bb1 3 tid_id tid_addr scU32Ty scSz4 scAl4 ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) scU32Ty ∗
      localPlace X86_64 fr_bb1 4 old_id old_addr scI32Ty scSz4 scAl4 ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace old_id old_addr) (.own 1) scI32Ty ∗
      localPlace X86_64 fr_bb1 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE ∗
      live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy ∗
      (∀ oldVal : Int,
        thread_count 2 -∗
        CancelableInvariant.own γ_cnt scQ2 -∗
        CancelableInvariant.own γ_cnt scQ1 -∗
        ▷ CancelableInvariant.own γ_cnt scQ1 -∗
        live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
          (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
        live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty -∗
        live_place_pts X86_64 pc.env (stackPlace old_id old_addr) (.own 1) (.Int oldVal) scI32Ty -∗
        live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
        LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
          { stack := [fr_bb1.jumpToBlock (scBb 4)], state := .Enabled, unwind_payloads := [] }))))
  · iintro ⟨Htc, #Hci, Hq2, Hch, Hkp, Htk_ch, Htk_mn, #Hlp_p, Hptr_p, #Hlp_t, Htid_u,
      #Hlp_o, Hold_u, #Hlp_tmp, Htmp_p, Hk⟩
    ihave Hpl_t := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
      { stack := [] ++ [fr_bb1], state := .Enabled, unwind_payloads := [] }
      fr_bb1 3 tid_id tid_addr scU32Ty scSz4 scAl4 hcur1 $$ Hlp_t
    rw [show scMTid = ⟨mkName 3⟩ from rfl]
    iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid) $$
      [Htc Hch Htk_ch Hq2 Hkp Htk_mn Hptr_p Htid_u Hold_u Htmp_p Hk] Hpl_t
    iintro %ret_p %dst_ty ⟨%hrp, %hty⟩
    subst hrp hty
    isplitr; · ipureintro; rfl
    isplitl [Htid_u]; · rw [← show scU32Ty = .Int scU32IntTy from rfl]; iexact Htid_u
    iapply (LValTypedListWP_cons (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
      (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F₁ := ⊤) (F₂ := ⊤) (F₃ := ⊤)
      { stack := [] ++ [fr_bb1], state := .Enabled, unwind_payloads := [] }
      (.Constant (.FnPointer scWorkerName) scFnPtrTy) [.Load (.Local scMPtr)] _
      (iprop(thread_count 1 ∗ cntCinv γ_cnt pc.env p_cnt γ_tok ∗
        CancelableInvariant.own γ_cnt scQ2 ∗ CancelableInvariant.own γ_cnt scQ1 ∗
        CancelableInvariant.own γ_cnt scQ1 ∗ arcShare γ_tok scQ1 ∗ arcShare γ_tok scQ1 ∗
        localPlace X86_64 fr_bb1 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 ∗
        live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
          (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty ∗
        localPlace X86_64 fr_bb1 3 tid_id tid_addr scU32Ty scSz4 scAl4 ∗
        localPlace X86_64 fr_bb1 4 old_id old_addr scI32Ty scSz4 scAl4 ∗
        live_place_pts_uninit X86_64 pc.env (stackPlace old_id old_addr) (.own 1) scI32Ty ∗
        localPlace X86_64 fr_bb1 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE ∗
        live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy ∗
        (∀ oldVal : Int,
          thread_count 2 -∗ CancelableInvariant.own γ_cnt scQ2 -∗ CancelableInvariant.own γ_cnt scQ1 -∗
          ▷ CancelableInvariant.own γ_cnt scQ1 -∗
          live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
            (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
          live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty -∗
          live_place_pts X86_64 pc.env (stackPlace old_id old_addr) (.own 1) (.Int oldVal) scI32Ty -∗
          live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
          LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
            { stack := [fr_bb1.jumpToBlock (scBb 4)], state := .Enabled, unwind_payloads := [] }))))
    · iintro ⟨Htc2, #Hci2, Hq2_2, Hch2, Hkp2, Htk_ch2, Htk_mn2, #Hlp_p2, Hptr_p2,
        #Hlp_t2, #Hlp_o2, Hold_u2, #Hlp_tmp2, Htmp_p2, Hk2⟩
      ihave Hfn_v := lval_const_fnPointer (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
        (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
        { stack := [] ++ [fr_bb1], state := .Enabled, unwind_payloads := [] }
        scWorkerName scFnPtrTy fnPtr_worker hdom_worker.1 $$ []
      · itrivial
      iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
        (threadWP pc.env TermPost) NoErrPost tid) $$
        [Htc2 Hq2_2 Hch2 Hkp2 Htk_ch2 Htk_mn2 Hptr_p2 Hold_u2 Htmp_p2 Hk2] Hfn_v
      iintro %fnv %fnty ⟨%hfnv, %hfnty⟩
      subst hfnv hfnty
      iapply (LValTypedListWP_cons (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
        (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F₁ := ⊤) (F₂ := ⊤) (F₃ := ⊤)
        { stack := [] ++ [fr_bb1], state := .Enabled, unwind_payloads := [] }
        (.Load (.Local scMPtr)) [] _
        (iprop(thread_count 1 ∗ cntCinv γ_cnt pc.env p_cnt γ_tok ∗
          CancelableInvariant.own γ_cnt scQ2 ∗ CancelableInvariant.own γ_cnt scQ1 ∗
          CancelableInvariant.own γ_cnt scQ1 ∗ arcShare γ_tok scQ1 ∗ arcShare γ_tok scQ1 ∗
          localPlace X86_64 fr_bb1 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 ∗
          live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
            (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty ∗
          localPlace X86_64 fr_bb1 3 tid_id tid_addr scU32Ty scSz4 scAl4 ∗
          localPlace X86_64 fr_bb1 4 old_id old_addr scI32Ty scSz4 scAl4 ∗
          live_place_pts_uninit X86_64 pc.env (stackPlace old_id old_addr) (.own 1) scI32Ty ∗
          localPlace X86_64 fr_bb1 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE ∗
          live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy ∗
          (∀ oldVal : Int,
            thread_count 2 -∗ CancelableInvariant.own γ_cnt scQ2 -∗ CancelableInvariant.own γ_cnt scQ1 -∗
            ▷ CancelableInvariant.own γ_cnt scQ1 -∗
            live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
              (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
            live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty -∗
            live_place_pts X86_64 pc.env (stackPlace old_id old_addr) (.own 1) (.Int oldVal) scI32Ty -∗
            live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
            LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
              { stack := [fr_bb1.jumpToBlock (scBb 4)], state := .Enabled, unwind_payloads := [] }))))
      · iintro ⟨Htc3, #Hci3, Hq2_3, Hch3, Hkp3, Htk_ch3, Htk_mn3, #Hlp_p3, Hptr_p3,
          #Hlp_t3, #Hlp_o3, Hold_u3, #Hlp_tmp3, Htmp_p3, Hk3⟩
        ihave Hld := lval_load_local_noSafePtrs_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
          (threadWP pc.env TermPost) NoErrPost tid (F := ⊤)
          { stack := [] ++ [fr_bb1], state := .Enabled, unwind_payloads := [] }
          fr_bb1 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 (.own 1) (.Ptr (cnt_thin.widen none))
          hcur1 hwf_ptr scRawPtrI32Ty_noSafePtrs $$ Hlp_p3 Hptr_p3
        rw [show scMPtr = ⟨mkName 2⟩ from rfl]
        iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
          (threadWP pc.env TermPost) NoErrPost tid) $$
          [Htc3 Hq2_3 Hch3 Hkp3 Htk_ch3 Htk_mn3 Hold_u3 Htmp_p3 Hk3] Hld
        iintro %dv %dty ⟨⟨%hdv, %hdty⟩, Hptr_p4⟩
        subst hdv hdty
        ihave Hnil := LValTypedListWP_nil (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
          (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
          { stack := [] ++ [fr_bb1], state := .Enabled, unwind_payloads := [] } $$ []
        · itrivial
        iapply (LValTypedListWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
          (threadWP pc.env TermPost) NoErrPost tid) $$
          [Htc3 Hq2_3 Hch3 Hkp3 Htk_ch3 Htk_mn3 Hptr_p4 Hold_u3 Htmp_p3 Hk3] Hnil
        iintro %evalRest %heval
        subst heval
        isplitr; · ipureintro; rfl
        isplitr
        · rw [show (Ty.Ptr (PtrType.Raw PointerMetaKind.None)) = scRawPtrI32Ty from rfl]
          iapply (scValValid_rawPtr pc.env cnt_thin hcnt_inb); itrivial
        isplitl [Htc3]; · iexact Htc3
        have hpc_eq : p_cnt = { ptr := cnt_thin.widen none, aligned := true } := rfl
        ihave #Hci3' : cntCinv γ_cnt pc.env { ptr := cnt_thin.widen none, aligned := true } γ_tok $$ []
        · rw [← hpc_eq]; iexact Hci3
        isplitl [Hch3 Htk_ch3]
        · iintro %γt_child %γf_child %γ_sp %init_frame %c_retId %c_retPtr %c_argId %c_argPtr
            ⟨%hn_pos, %hcret_p, %hcarg_p, %hcret_addr, %hcret_al, %hcarg_addr, %hcarg_al, %hinit_eq⟩
            Hoblig Hc_ret_tok Hc_ret_uninit Hc_arg_tok Hc_arg_pts
          iapply (scWorker_child_wp pc TermPost hterm_dl γt_child γf_child γ_sp 1 init_frame
            c_retId c_argId c_retPtr c_argPtr cnt_thin γ_tok γ_cnt
            hcnt_al hcret_p hcarg_p hinit_eq)
          isplitr; · iexact Hci3'
          isplitl [Hch3]; · iexact Hch3
          isplitl [Htk_ch3]; · iexact Htk_ch3
          isplitl [Hoblig]; · iexact Hoblig
          isplitl [Hc_ret_tok]; · iexact Hc_ret_tok
          isplitl [Hc_ret_uninit]; · iexact Hc_ret_uninit
          isplitl [Hc_arg_tok]; · iexact Hc_arg_tok
          rw [← show scRawPtrI32Ty = .Ptr (.Raw .None) from rfl]
          iexact Hc_arg_pts
        iintro %γ_spawn %_ Htc2 Hjoin Htid_pts
        irevert Htid_pts
        rw [show (↑(1 : Nat) : Int) = (1 : Int) from rfl,
          show (Ty.Int scU32IntTy) = scU32Ty from rfl]
        iintro Htid_pts
        -- Block 2: AtomicFetchAndOp .Add
        let fr_bb2 := fr_bb1.jumpToBlock (scBb 2)
        have hblk2 : fr_bb2.func.blocks.get fr_bb2.next_block = some blk2 := rfl
        ihave #Hlp_ptr2 := sc_localPlace_jumpToBlock fr_bb1 (scBb 2) 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 $$ Hlp_p3
        ihave #Hlp_old2 := sc_localPlace_jumpToBlock fr_bb1 (scBb 2) 4 old_id old_addr scI32Ty scSz4 scAl4 $$ Hlp_o3
        rw [show ([] ++ [fr_bb1.jumpToBlock (scBb 2)] : List (StackFrame (BasicMem X86_64))) =
          [] ++ [fr_bb2] from rfl]
        iapply (scAtomicIncStep (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid exits
          [] fr_bb2 [] blk2 (scBb 3) 2 4 ptr_id old_id ptr_addr old_addr cnt_thin γ_tok γ_cnt scQ2
          hcnt_al hblk2 rfl rfl) $$ Hci3' Hq2_3 Htk_mn3 Hlp_ptr2 Hptr_p4 Hlp_old2 Hold_u3
        iintro %oldVal _ Hptr_p5 _ Hold_pts Hq2_4
        -- Block 3: Intrinsic .Join
        let fr_bb3 := fr_bb2.jumpToBlock (scBb 3)
        have hblk3 : fr_bb3.func.blocks.get fr_bb3.next_block = some blk3 := rfl
        have hcur3 : ({ stack := [] ++ [fr_bb3], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).curFrame = .ret fr_bb3 :=
          Thread.curFrame_append_singleton [] fr_bb3 .Enabled []
        ihave #Hlp_tmp3 := sc_localPlace_jumpToBlock fr_bb1 (scBb 3) 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE $$ Hlp_tmp3
        ihave #Hlp_t3' := sc_localPlace_jumpToBlock fr_bb1 (scBb 3) 3 tid_id tid_addr scU32Ty scSz4 scAl4 $$ Hlp_t3
        ihave Htmp_u3 := live_place_pts_to_uninit pc.env (stackPlace tmp_id tmp_addr) (.own 1)
          unitValue MiniRust.unitTy $$ Htmp_p3
        rw [show ([] ++ [fr_bb2.jumpToBlock (scBb 3)] : List (StackFrame (BasicMem X86_64))) =
          [] ++ [fr_bb3] from rfl]
        iapply (lcfg_join scWidePtrWf (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid exits
          [] fr_bb3 [] blk3 [.Load (.Local scMTid)] (.Local scMTmp) (scBb 4)
          spawnN γ_spawn 1 scU32Ty (CancelableInvariant.own γ_cnt scQ1) hwf_unit
          hblk3 rfl rfl
          (iprop(join_handle spawnN γ_spawn 1 (CancelableInvariant.own γ_cnt scQ1) ∗
            localPlace X86_64 fr_bb3 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE ∗
            live_place_pts_uninit X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) MiniRust.unitTy ∗
            localPlace X86_64 fr_bb3 3 tid_id tid_addr scU32Ty scSz4 scAl4 ∗
            live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty ∗
            (live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty -∗
              ▷ CancelableInvariant.own γ_cnt scQ1 -∗
              live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
              LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
                { stack := [] ++ [fr_bb3.jumpToBlock (scBb 4)], state := .Enabled, unwind_payloads := [] }))))
        · iintro ⟨Hjn_j, #Hlp_tmp_j, Htmp_u_j, #Hlp_tid_j, Htid_p_j, Hk_j⟩
          ihave Hpl_tmp := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
            (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
            { stack := [] ++ [fr_bb3], state := .Enabled, unwind_payloads := [] }
            fr_bb3 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE hcur3 $$ Hlp_tmp_j
          rw [show scMTmp = ⟨mkName 5⟩ from rfl]
          iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
            (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hjn_j Htmp_u_j Htid_p_j Hk_j] Hpl_tmp
          iintro %rp_j %dty_j ⟨%hrp_j, %hdty_j⟩
          subst hrp_j hdty_j
          isplitr; · ipureintro; rfl
          isplitl [Htmp_u_j]; · iexact Htmp_u_j
          iapply (LValTypedListWP_cons (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
            (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F₁ := ⊤) (F₂ := ⊤) (F₃ := ⊤)
            { stack := [] ++ [fr_bb3], state := .Enabled, unwind_payloads := [] }
            (.Load (.Local scMTid)) [] _
            (iprop(join_handle spawnN γ_spawn 1 (CancelableInvariant.own γ_cnt scQ1) ∗
              localPlace X86_64 fr_bb3 3 tid_id tid_addr scU32Ty scSz4 scAl4 ∗
              live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty ∗
              (live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty -∗
                ▷ CancelableInvariant.own γ_cnt scQ1 -∗
                live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
                LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf TermPost tid ⊤ exits
                  { stack := [] ++ [fr_bb3.jumpToBlock (scBb 4)], state := .Enabled, unwind_payloads := [] }))))
          · iintro ⟨Hjn_j2, #Hlp_tid_j2, Htid_p_j2, Hk_j2⟩
            ihave Hld_t := lval_load_local_noSafePtrs_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
              (threadWP pc.env TermPost) NoErrPost tid (F := ⊤)
              { stack := [] ++ [fr_bb3], state := .Enabled, unwind_payloads := [] }
              fr_bb3 3 tid_id tid_addr scU32Ty scSz4 scAl4 (.own 1) (.Int 1)
              hcur3 hwf_u32 scU32Ty_noSafePtrs $$ Hlp_tid_j2 Htid_p_j2
            rw [show scMTid = ⟨mkName 3⟩ from rfl]
            iapply (LValWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
              (threadWP pc.env TermPost) NoErrPost tid) $$ [Hjn_j2 Hk_j2] Hld_t
            iintro %tv %tty ⟨⟨%htv, %htty⟩, Htid_p_j3⟩
            subst htv htty
            ihave Hnil_j := LValTypedListWP_nil (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
              (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F := ⊤)
              { stack := [] ++ [fr_bb3], state := .Enabled, unwind_payloads := [] } $$ []
            · itrivial
            iapply (LValTypedListWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
              (threadWP pc.env TermPost) NoErrPost tid) $$ [Hjn_j2 Htid_p_j3 Hk_j2] Hnil_j
            iintro %evalR %hevalR
            subst hevalR
            isplitr; · ipureintro; rfl
            isplitl [Hjn_j2]; · iexact Hjn_j2
            iapply Hk_j2 $$ Htid_p_j3
          · isplitl [Hjn_j]; · iexact Hjn_j
            isplitr; · iexact Hlp_tid_j
            iframe Htid_p_j Hk_j
        · isplitr []
          · inext
            isplitl [Hjoin]; · iexact Hjoin
            isplitr; · rw [show fr_bb3 = fr_bb1.jumpToBlock (scBb 3) from rfl]; iexact Hlp_tmp3
            isplitl [Htmp_u3]; · iexact Htmp_u3
            isplitr; · rw [show fr_bb3 = fr_bb1.jumpToBlock (scBb 3) from rfl]; iexact Hlp_t3'
            isplitl [Htid_pts]; · iexact Htid_pts
            iintro Htid_pts_after Hq1_late Htmp_pts_final
            ihave Hk3' := Hk3 $$ %oldVal
            rw [show ([] ++ [fr_bb3.jumpToBlock (scBb 4)] : List (StackFrame (BasicMem X86_64))) =
              [fr_bb1.jumpToBlock (scBb 4)] from rfl]
            iapply Hk3' $$ Htc2 Hq2_4 Hkp3 Hq1_late Hptr_p5 Htid_pts_after Hold_pts Htmp_pts_final
          · iapply hterm_dl
      · isplitl [Htc2]; · iexact Htc2
        isplitr; · iexact Hci2
        iframe Hq2_2 Hch2 Hkp2 Htk_ch2 Htk_mn2 Hlp_p2 Hptr_p2 Hlp_t2 Hlp_o2 Hold_u2 Hlp_tmp2 Htmp_p2 Hk2
    · isplitl [Htc]; · iexact Htc
      isplitr; · iexact Hci
      iframe Hq2 Hch Hkp Htk_ch Htk_mn Hlp_p Hptr_p Hlp_t Hlp_o Hold_u Hlp_tmp Htmp_p Hk
  · inext
    isplitl [Htc1]; · iexact Htc1
    isplitr; · iexact Hcinv
    iframe Hown_q2 Hown_child Hown_keep Htok_child Htok_main Hlp_ptr1 Hptr_pts
      Hlp_tid1 Htid_uninit Hlp_old1 Hold_uninit Hlp_tmp1 Htmp_pts Hcont

private theorem scMain_bb4_exit
    [InvGS ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
    [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF]
    [ParLockGS ArcShowcaseGF] [LLBCBaseGS ArcShowcaseGF]
    (pc : ProgCtx X86_64)
    (γt : LLBCThreadId) (γf : GName) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp ArcShowcaseGF)
    (retId : AllocId) (retPtr : MrThinPtr)
    (cnt_id ptr_id tid_id old_id tmp_id : AllocId)
    (cnt_addr ptr_addr tid_addr old_addr tmp_addr : Int)
    (γ_tok γ_cnt : GName) (oldVal : Int)
    (hret_prov : retPtr.provenance = some (retId, ())) :
    let cnt_thin : MrThinPtr := { addr := cnt_addr, provenance := some (cnt_id, ()) }
    let ptr_thin : MrThinPtr := { addr := ptr_addr, provenance := some (ptr_id, ()) }
    let tid_thin : MrThinPtr := { addr := tid_addr, provenance := some (tid_id, ()) }
    let old_thin : MrThinPtr := { addr := old_addr, provenance := some (old_id, ()) }
    let tmp_thin : MrThinPtr := { addr := tmp_addr, provenance := some (tmp_id, ()) }
    let locals5 :=
      (((((SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin).insertOnly
        scMPtr ptr_thin).insertOnly scMTid tid_thin).insertOnly scMOld old_thin).insertOnly scMTmp tmp_thin
    let fr_bb4 : StackFrame (BasicMem X86_64) := {
      func := scMainFn
      locals := locals5
      stack_pop_action := .BottomOfStack
      next_block := scBb 4
      next_stmt := 0
      extra := ()
    }
    let p_cnt : MrPlace := stackPlace cnt_id cnt_addr
    cntCinv γ_cnt pc.env p_cnt γ_tok -∗
    CancelableInvariant.own γ_cnt scQ2 -∗
    CancelableInvariant.own γ_cnt scQ1 -∗
    ▷ CancelableInvariant.own γ_cnt scQ1 -∗
    output_is .Stdout "" -∗
    output_is .Stderr "" -∗
    stackSlotTok X86_64 retId .Stack retPtr.addr Size.ZERO Align.ONE -∗
    stackSlotTok X86_64 cnt_id .Stack cnt_addr scSz4 scAl4 -∗
    stackSlotTok X86_64 ptr_id .Stack ptr_addr scSz8 scAl8 -∗
    live_place_pts X86_64 pc.env (stackPlace ptr_id ptr_addr) (.own 1)
      (.Ptr (cnt_thin.widen none)) scRawPtrI32Ty -∗
    stackSlotTok X86_64 tid_id .Stack tid_addr scSz4 scAl4 -∗
    live_place_pts X86_64 pc.env (stackPlace tid_id tid_addr) (.own 1) (.Int 1) scU32Ty -∗
    stackSlotTok X86_64 old_id .Stack old_addr scSz4 scAl4 -∗
    live_place_pts X86_64 pc.env (stackPlace old_id old_addr) (.own 1) (.Int oldVal) scI32Ty -∗
    stackSlotTok X86_64 tmp_id .Stack tmp_addr Size.ZERO Align.ONE -∗
    live_place_pts X86_64 pc.env (stackPlace tmp_id tmp_addr) (.own 1) unitValue MiniRust.unitTy -∗
    LCfgWP (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid ⊤ exits
      { stack := [fr_bb4], state := .Enabled, unwind_payloads := [] } := by
  intro cnt_thin ptr_thin tid_thin old_thin tmp_thin locals5 fr_bb4 p_cnt
  iintro #Hcinv Hq2 Hq1 Hq1_late Hout Herr Hret_tok Hcnt_tok Hptr_tok Hptr_pts
    Htid_tok Htid_pts Hold_tok Hold_pts Htmp_tok Htmp_pts
  let locals4 :=
    ((((SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin).insertOnly
      scMPtr ptr_thin).insertOnly scMTid tid_thin).insertOnly scMOld old_thin
  let locals3 :=
    (((SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin).insertOnly
      scMPtr ptr_thin).insertOnly scMTid tid_thin
  let locals2 :=
    ((SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin).insertOnly scMPtr ptr_thin
  let locals1 := (SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin
  let locals0 := SpecMap.empty.insertOnly scMRet retPtr
  let blk4 : BasicBlock := {
    statements := [
      .StorageDead scMTmp,
      .StorageDead scMOld,
      .StorageDead scMTid,
      .StorageDead scMPtr,
      .StorageDead scMCounter
    ]
    terminator := .Intrinsic .Exit [] (.Local scMRet) (some (scBb 4))
    kind := .Regular
  }
  have hblk4 : fr_bb4.func.blocks.get fr_bb4.next_block = some blk4 := rfl
  -- Stmt 0: StorageDead scMTmp
  have hrem_tmp : fr_bb4.locals.remove scMTmp = (some tmp_thin, locals4) := rfl
  rw [show ([fr_bb4] : List (StackFrame (BasicMem X86_64))) = [] ++ [fr_bb4] from rfl]
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid _
    [] fr_bb4 [] blk4 (.StorageDead scMTmp) hblk4 rfl rfl)
  inext
  ihave Hsd_tmp := sc_lstmt_storageDead_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid
    { stack := [] ++ [fr_bb4], state := .Enabled, unwind_payloads := [] } [] fr_bb4 scMTmp
    MiniRust.unitTy Size.ZERO Align.ONE tmp_thin locals4 tmp_id unitValue
    rfl rfl scUnitTy_layout hrem_tmp rfl $$ [Htmp_tok Htmp_pts]
  · isplitl [Htmp_tok]; · iexact Htmp_tok
    rw [show ({ ptr := ThinPointer.widen tmp_thin none, aligned := true } : MrPlace) =
      stackPlace tmp_id tmp_addr from rfl]
    iexact Htmp_pts
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid) $$
    [Hq2 Hq1 Hq1_late Hout Herr Hret_tok Hcnt_tok Hptr_tok Hptr_pts Htid_tok Htid_pts Hold_tok Hold_pts] Hsd_tmp
  iintro %th1 %hth1
  subst hth1
  let fr1 : StackFrame (BasicMem X86_64) := { fr_bb4 with locals := locals4, next_stmt := 1 }
  iexists [], { fr_bb4 with locals := locals4 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk1 : ({
      stack := [] ++ [{ ({ fr_bb4 with locals := locals4 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr_bb4 with locals := locals4 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr_bb4], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr_bb4], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr1], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk1]
  -- Stmt 1: StorageDead scMOld
  have hrem_old : fr1.locals.remove scMOld = (some old_thin, locals3) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid _
    [] fr1 [] blk4 (.StorageDead scMOld) hblk4 rfl rfl)
  inext
  ihave Hsd_old := sc_lstmt_storageDead_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid
    { stack := [] ++ [fr1], state := .Enabled, unwind_payloads := [] } [] fr1 scMOld
    scI32Ty scSz4 scAl4 old_thin locals3 old_id (.Int oldVal)
    rfl rfl scI32Ty_layout hrem_old rfl $$ [Hold_tok Hold_pts]
  · isplitl [Hold_tok]; · iexact Hold_tok
    rw [show ({ ptr := ThinPointer.widen old_thin none, aligned := true } : MrPlace) =
      stackPlace old_id old_addr from rfl]
    iexact Hold_pts
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid) $$
    [Hq2 Hq1 Hq1_late Hout Herr Hret_tok Hcnt_tok Hptr_tok Hptr_pts Htid_tok Htid_pts] Hsd_old
  iintro %th2 %hth2
  subst hth2
  let fr2 : StackFrame (BasicMem X86_64) := { fr1 with locals := locals3, next_stmt := 2 }
  iexists [], { fr1 with locals := locals3 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk2 : ({
      stack := [] ++ [{ ({ fr1 with locals := locals3 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr1 with locals := locals3 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr1], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr1], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr2], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk2]
  -- Stmt 2: StorageDead scMTid
  have hrem_tid : fr2.locals.remove scMTid = (some tid_thin, locals2) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid _
    [] fr2 [] blk4 (.StorageDead scMTid) hblk4 rfl rfl)
  inext
  ihave Hsd_tid := sc_lstmt_storageDead_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid
    { stack := [] ++ [fr2], state := .Enabled, unwind_payloads := [] } [] fr2 scMTid
    scU32Ty scSz4 scAl4 tid_thin locals2 tid_id (.Int 1)
    rfl rfl scU32Ty_layout hrem_tid rfl $$ [Htid_tok Htid_pts]
  · isplitl [Htid_tok]; · iexact Htid_tok
    rw [show ({ ptr := ThinPointer.widen tid_thin none, aligned := true } : MrPlace) =
      stackPlace tid_id tid_addr from rfl]
    iexact Htid_pts
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid) $$
    [Hq2 Hq1 Hq1_late Hout Herr Hret_tok Hcnt_tok Hptr_tok Hptr_pts] Hsd_tid
  iintro %th3 %hth3
  subst hth3
  let fr3 : StackFrame (BasicMem X86_64) := { fr2 with locals := locals2, next_stmt := 3 }
  iexists [], { fr2 with locals := locals2 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk3 : ({
      stack := [] ++ [{ ({ fr2 with locals := locals2 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr2 with locals := locals2 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr2], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr2], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr3], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk3]
  -- Stmt 3: StorageDead scMPtr
  have hrem_ptr : fr3.locals.remove scMPtr = (some ptr_thin, locals1) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid _
    [] fr3 [] blk4 (.StorageDead scMPtr) hblk4 rfl rfl)
  inext
  ihave Hsd_ptr := sc_lstmt_storageDead_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid
    { stack := [] ++ [fr3], state := .Enabled, unwind_payloads := [] } [] fr3 scMPtr
    scRawPtrI32Ty scSz8 scAl8 ptr_thin locals1 ptr_id (.Ptr (cnt_thin.widen none))
    rfl rfl scRawPtrI32Ty_layout hrem_ptr rfl $$ [Hptr_tok Hptr_pts]
  · isplitl [Hptr_tok]; · iexact Hptr_tok
    rw [show ({ ptr := ThinPointer.widen ptr_thin none, aligned := true } : MrPlace) =
      stackPlace ptr_id ptr_addr from rfl]
    iexact Hptr_pts
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid) $$
    [Hq2 Hq1 Hq1_late Hout Herr Hret_tok Hcnt_tok] Hsd_ptr
  iintro %th4 %hth4
  subst hth4
  let fr4 : StackFrame (BasicMem X86_64) := { fr3 with locals := locals1, next_stmt := 4 }
  iexists [], { fr3 with locals := locals1 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk4 : ({
      stack := [] ++ [{ ({ fr3 with locals := locals1 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr3 with locals := locals1 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr3], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr3], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr4], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk4]
  -- Cancel cntCinv to reclaim live_place_pts for scMCounter
  iapply (LCfgWP_fupd (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid (F := ⊤) exits)
  icombine Hq1 Hq1_late as Hq2_r
  icombine Hq2 Hq2_r as Hown_1
  ihave #Hcinv' := sc_cntCinv_elim γ_cnt pc.env p_cnt γ_tok $$ Hcinv
  ihave Hcancel_mod := CancelableInvariant.cancel (GF := ArcShowcaseGF) ⊤
    (N := cntN) (γ := γ_cnt) (P := cntBody pc.env p_cnt γ_tok) (fun x h => CoPset.subseteq_top x h) $$ Hcinv' Hown_1
  imod Hcancel_mod with Hbody
  imod Hbody with Hbody
  icases sc_cntBody_elim pc.env p_cnt γ_tok $$ Hbody with ⟨%k, %_, Hcnt_pts, _⟩
  imodintro
  -- Stmt 4: StorageDead scMCounter
  have hrem_cnt : fr4.locals.remove scMCounter = (some cnt_thin, locals0) := rfl
  iapply (LCfgWP_stmt (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid _
    [] fr4 [] blk4 (.StorageDead scMCounter) hblk4 rfl rfl)
  inext
  ihave Hsd_cnt := sc_lstmt_storageDead_live (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid
    { stack := [] ++ [fr4], state := .Enabled, unwind_payloads := [] } [] fr4 scMCounter
    scI32Ty scSz4 scAl4 cnt_thin locals0 cnt_id (.Int k)
    rfl rfl scI32Ty_layout hrem_cnt rfl $$ [Hcnt_tok Hcnt_pts]
  · isplitl [Hcnt_tok]; · iexact Hcnt_tok
    rw [show ({ ptr := ThinPointer.widen cnt_thin none, aligned := true } : MrPlace) = p_cnt from rfl]
    iexact Hcnt_pts
  iapply (LStmtWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid) $$ [Hout Herr Hret_tok] Hsd_cnt
  iintro %th5 %hth5
  subst hth5
  let fr5 : StackFrame (BasicMem X86_64) := { fr4 with locals := locals0, next_stmt := 5 }
  iexists [], { fr4 with locals := locals0 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  have hstk5 : ({
      stack := [] ++ [{ ({ fr4 with locals := locals0 } : StackFrame (BasicMem X86_64)) with
        next_stmt := ({ fr4 with locals := locals0 } : StackFrame (BasicMem X86_64)).next_stmt + 1 }],
      state := ({ stack := [] ++ [fr4], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).state,
      unwind_payloads := ({ stack := [] ++ [fr4], state := ThreadState.Enabled, unwind_payloads := [] } :
        Thread (BasicMem X86_64)).unwind_payloads } : Thread (BasicMem X86_64)) =
    { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] } := rfl
  rw [hstk5]
  -- Terminator: Intrinsic .Exit
  have hret_loc5 : fr5.locals.get { raw := mkName 0 } = some { addr := retPtr.addr, provenance := some (retId, ()) } := by
    cases retPtr; simp at hret_prov; subst hret_prov; rfl
  ihave ⟨#Hlp_ret5, _⟩ := sc_localPlace_of_stackSlotTok fr5 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE
    rfl hret_loc5 $$ Hret_tok
  have hcur5 : ({ stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem X86_64)).curFrame = .ret fr5 :=
    Thread.curFrame_append_singleton [] fr5 .Enabled []
  iapply (lcfg_intrinsic_exit (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf scTermPost tid
    (F₁ := ⊤) (F₂ := ⊤) (F₃ := ⊤) exits [] fr5 [] blk4 [] (.Local scMRet) (some (scBb 4)) rfl rfl rfl)
  inext
  ihave Hpl_ret := lplace_local (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid (E := ⊤) (F := ⊤)
    { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] }
    fr5 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur5 $$ Hlp_ret5
  rw [show scMRet = ⟨mkName 0⟩ from rfl]
  iapply (LPlaceWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid) $$ [Hout Herr] Hpl_ret
  iintro %_ %_ _
  ihave Hnil_e := LValTypedListWP_nil (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid (E := ⊤) (F := ⊤)
    { stack := [] ++ [fr5], state := .Enabled, unwind_payloads := [] } $$ []
  · itrivial
  iapply (LValTypedListWP_wand (pc := pc) (sem := SemCtx.empty) (InstCtx.empty) γt γf
    (threadWP pc.env scTermPost) NoErrPost tid) $$ [Hout Herr] Hnil_e
  iintro %_ _
  isplit
  · unfold scTermPost
    isplitl [Hout]
    · iexact Hout
    · iexact Herr
  · unfold scTermPost
    isplitl [Hout]
    · iexact Hout
    · iexact Herr

private theorem showcaseProg_hWP :
    ∀ [InvGS ArcShowcaseGF] [BasicMemGS X86_64 ArcShowcaseGF]
      [OutputGS ArcShowcaseGF] [ThreadStatusGS ArcShowcaseGF] [ParLockGS ArcShowcaseGF]
      (γt : LLBCThreadId) (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
      (t₀ : Thread (BasicMem X86_64)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
    ⊢@{IProp ArcShowcaseGF} NaPool γt ⊤ -∗
      ⌜MachineNewPost X86_64 showcaseProg .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
      prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId -∗
      thread_count 1 -∗
      par_lock_count 0 -∗
      output_is .Stdout "" -∗
      output_is .Stderr "" -∗
      threadWP m₀.toGlobalEnv scTermPost 0 t₀ := by
  intro Hinv Hmem Hout Hts Hlk γt m₀ start_fn ret_ty t₀ retPtr retId
  iintro Hpool %hpost Hres Htc1 _Hpar Hout0 Herr0
  irevert Hres
  unfold prog_init_resources
  iintro ⟨Hret_info, Hret_alive, _Huninit_ret, _Hglobs, Hfns, _Hvt⟩
  let pc : ProgCtx X86_64 := mkShowcaseProgCtx m₀.toGlobalEnv hpost.prog_eq
  have hmain_get : showcaseProg.functions.get scMainName = some scMainFn := rfl
  have hsafe_get : showcaseProg.functions.get scSafeClientName = some scSafeClientFn := rfl
  have huns_get : showcaseProg.functions.get scUnsafeIncName = some scUnsafeIncFn := rfl
  have hwrk_get : showcaseProg.functions.get scWorkerName = some scWorkerFn := rfl
  have hstart_eq : start_fn = scMainFn :=
    Option.some.inj (hpost.start_fn_eq.symm.trans hmain_get)
  irevert Hfns
  rw [show m₀.toGlobalEnv.prog = showcaseProg from hpost.prog_eq]
  iintro Hfns
  icases fn_init_res_extract_fnFromPtr hpost hsafe_get $$ Hfns with
    ⟨%fnPtr_safe, ⟨%hsafe_ptr, _, %hsafe_inj, _⟩, Hfns⟩
  icases fn_init_res_extract_fnFromPtr hpost huns_get $$ Hfns with
    ⟨%fnPtr_unsafe, ⟨%huns_ptr, _, %huns_inj, _⟩, Hfns⟩
  icases fn_init_res_extract_fnFromPtr hpost hwrk_get $$ Hfns with
    ⟨%fnPtr_worker, ⟨%hwrk_ptr, _, %hwrk_inj, _⟩, _Hfns⟩
  have hdom_safe : FnPtrDomValid pc.env scSafeClientName fnPtr_safe := ⟨hsafe_ptr, hsafe_inj⟩
  have hdom_unsafe : FnPtrDomValid pc.env scUnsafeIncName fnPtr_unsafe := ⟨huns_ptr, huns_inj⟩
  have hdom_worker : FnPtrDomValid pc.env scWorkerName fnPtr_worker := ⟨hwrk_ptr, hwrk_inj⟩
  let fr0 : StackFrame (BasicMem X86_64) := {
    func := scMainFn
    locals := SpecMap.empty.insertOnly scMRet retPtr
    stack_pop_action := .BottomOfStack
    next_block := scBb 0
    next_stmt := 0
    extra := ()
  }
  have ht0_eq : t₀ = { stack := [fr0], state := .Enabled, unwind_payloads := [] } := by
    rcases t₀ with ⟨stk, st, up⟩
    have h1 := hpost.t0_stack_eq
    have h2 := hpost.t0_state_eq
    have h3 := hpost.t0_unwind_eq
    rw [hstart_eq] at h1
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  have hret_ty_unit : ret_ty = MiniRust.unitTy := by
    have h1 := hpost.ret_ty_eq
    rw [hstart_eq] at h1
    exact Option.some.inj h1.symm
  subst hret_ty_unit
  iapply (threadWP_fupd m₀.toGlobalEnv scTermPost 0 t₀)
  imod (LLBCFrame.alloc_empty (InstCtx.empty (GF := ArcShowcaseGF) (pc := pc) (sem := SemCtx.empty)) γt) with
    ⟨%γf, Hframe⟩
  imodintro
  rw [ht0_eq, show m₀.toGlobalEnv = pc.env from rfl]
  iapply (LCfgWP_adequacy (InstCtx.empty (GF := ArcShowcaseGF) (pc := pc) (sem := SemCtx.empty))
    γt γf scTermPost 0 (F := ⊤) (fun _ _ => iprop(False)))
  isplitr [Hframe Hpool]
  · ihave Hret_tok : stackSlotTok X86_64 retId .Stack retPtr.addr Size.ZERO Align.ONE $$ [Hret_info Hret_alive]
    · unfold stackSlotTok
      isplitl [Hret_info]; · iexact Hret_info
      rw [show Size.ZERO.bytesNat = 0 from rfl]
      simp only [↓reduceIte]
      iexact Hret_alive
    ihave Hret_u : live_place_pts_uninit X86_64 pc.env { ptr := retPtr.widen none, aligned := true }
        (.own 1) MiniRust.unitTy $$ [_Huninit_ret]
    · iapply (live_place_pts_uninit_zst pc.env _ (.own 1) MiniRust.unitTy Size.ZERO Align.ONE
        scUnitTy_layout rfl).mpr
      iexact _Huninit_ret
    iapply (scMain_bb0_step_stmts pc scTermPost γt γf 0 (fun _ _ => iprop(False)) fr0 retId retPtr
      rfl hpost.retPtr_prov) $$ Hret_tok Hret_u
    iintro %cnt_id %ptr_id %tid_id %old_id %tmp_id %cnt_addr %ptr_addr %tid_addr %old_addr %tmp_addr
      ⟨%hcnt_pos, %hcnt_al, %hcnt_inb, %hptr_pos, %hptr_al, %htid_pos, %htid_al,
        %hold_pos, %hold_al, %htmp_pos, %htmp_al⟩
      Hret_tok Hret_u Hcnt_tok Hcnt_pts Hptr_tok Hptr_pts Htid_tok Htid_u Hold_tok Hold_u Htmp_tok Htmp_pts
    let cnt_thin : MrThinPtr := { addr := cnt_addr, provenance := some (cnt_id, ()) }
    let ptr_thin : MrThinPtr := { addr := ptr_addr, provenance := some (ptr_id, ()) }
    let tid_thin : MrThinPtr := { addr := tid_addr, provenance := some (tid_id, ()) }
    let old_thin : MrThinPtr := { addr := old_addr, provenance := some (old_id, ()) }
    let tmp_thin : MrThinPtr := { addr := tmp_addr, provenance := some (tmp_id, ()) }
    let locals5 :=
      (((((SpecMap.empty.insertOnly scMRet retPtr).insertOnly scMCounter cnt_thin).insertOnly
        scMPtr ptr_thin).insertOnly scMTid tid_thin).insertOnly scMOld old_thin).insertOnly scMTmp tmp_thin
    let fr7 : StackFrame (BasicMem X86_64) := {
      func := scMainFn
      locals := locals5
      stack_pop_action := .BottomOfStack
      next_block := scBb 0
      next_stmt := 7
      extra := ()
    }
    ihave ⟨#Hlp_ptr7, Hptr_tok⟩ := sc_localPlace_of_stackSlotTok fr7 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8
      rfl rfl $$ Hptr_tok
    ihave ⟨#Hlp_tmp7, Htmp_tok⟩ := sc_localPlace_of_stackSlotTok fr7 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE
      rfl rfl $$ Htmp_tok
    iapply (scMain_bb0_to_bb1 pc hpost.prog_eq scTermPost γt γf 0 (fun _ _ => iprop(False)) retPtr
      cnt_id ptr_id tid_id old_id tmp_id cnt_addr ptr_addr tid_addr old_addr tmp_addr
      fnPtr_safe fnPtr_unsafe hcnt_al hdom_safe hdom_unsafe) $$
      Hcnt_pts Hlp_ptr7 Hptr_pts Hlp_tmp7 Htmp_pts
    iintro %γ_tok %γ_cnt #Hcinv Hown_1 Htok_q2 Hptr_pts Htmp_pts
    let fr_bb1 := fr7.jumpToBlock (scBb 1)
    ihave #Hlp_ptr1 := sc_localPlace_jumpToBlock fr7 (scBb 1) 2 ptr_id ptr_addr scRawPtrI32Ty scSz8 scAl8 $$ Hlp_ptr7
    ihave ⟨#Hlp_tid1, Htid_tok⟩ := sc_localPlace_of_stackSlotTok fr_bb1 3 tid_id tid_addr scU32Ty scSz4 scAl4
      rfl rfl $$ Htid_tok
    ihave ⟨#Hlp_old1, Hold_tok⟩ := sc_localPlace_of_stackSlotTok fr_bb1 4 old_id old_addr scI32Ty scSz4 scAl4
      rfl rfl $$ Hold_tok
    ihave #Hlp_tmp1 := sc_localPlace_jumpToBlock fr7 (scBb 1) 5 tmp_id tmp_addr MiniRust.unitTy Size.ZERO Align.ONE $$ Hlp_tmp7
    irevert Hlp_ptr1 Hlp_tid1 Hlp_old1 Hlp_tmp1 Hptr_pts
    dsimp only [fr_bb1, fr7, locals5, cnt_thin, ptr_thin, tid_thin, old_thin, tmp_thin, StackFrame.jumpToBlock]
    iintro #Hlp_ptr1 #Hlp_tid1 #Hlp_old1 #Hlp_tmp1 Hptr_pts
    iapply (scMain_bb1_to_bb4 pc hpost.prog_eq scTermPost scTermPost_deadlock γt γf 0 (fun _ _ => iprop(False)) retPtr
      cnt_id ptr_id tid_id old_id tmp_id cnt_addr ptr_addr tid_addr old_addr tmp_addr
      fnPtr_worker hcnt_al hcnt_inb hdom_worker γ_tok γ_cnt) $$
      Htc1 Hcinv Hown_1 Htok_q2 Hlp_ptr1 Hptr_pts Hlp_tid1 Htid_u Hlp_old1 Hold_u Hlp_tmp1 Htmp_pts
    iintro %oldVal Htc2 Hq2 Hq1 Hq1_late Hptr_pts Htid_pts Hold_pts Htmp_pts
    rw [StackFrame.jumpToBlock]
    iapply (scMain_bb4_exit pc γt γf 0 (fun _ _ => iprop(False)) retId retPtr
      cnt_id ptr_id tid_id old_id tmp_id cnt_addr ptr_addr tid_addr old_addr tmp_addr
      γ_tok γ_cnt oldVal hpost.retPtr_prov) $$
      Hcinv Hq2 Hq1 Hq1_late Hout0 Herr0 Hret_tok Hcnt_tok Hptr_tok Hptr_pts
      Htid_tok Htid_pts Hold_tok Hold_pts Htmp_tok Htmp_pts
  · isplitl [Hframe]; · iexact Hframe
    isplitl [Hpool]; · iexact Hpool
    iintro %_ %_ _ _ _ Hbot
    iexfalso; iexact Hbot

/-- Top-level **Part 3 Concurrent I/O Partial-Correctness Adequacy** theorem for the
    hand-constructed `showcaseProg` under `BasicMem X86_64` over `ArcShowcaseGF := extendLLBCGF arcExtraGF`:
    closed, parameter-free `SafeStepsIO` witness exercising `scLinkedSpecs_via_loeb`
    (`scSafeClientFn` calling `scUnsafeIncFn` via `lcfg_call_poly_unsafe_live`), concurrent
    `AtomicFetchAndOp .Add` across `Spawn`/`Join`, and clean memory/stack teardown.
    (`scTermOk` permits `.MachineStop` and `.MemoryLeak` with empty I/O, and `.Deadlock`,
    excluding `.Ub`, `.Abort`, `.IllFormed`, and Specr panic.) -/
theorem showcaseProg_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) scTermOk "" ""
      (Machine.new (BasicMem X86_64) showcaseProg () .Stdout .Stderr).run :=
  LLBC.llbc_par_verify_io_step_gen (GF := ArcShowcaseGF)
    showcaseProg showcaseProg_initOk scTermPost scTermOk scTermPost_agree showcaseProg_hWP

/-- Closed, parameter-free raw 1-step machine-safety partial-correctness corollary for the
    hand-constructed `showcaseProg` under `BasicMem X86_64` over `ArcShowcaseGF := extendLLBCGF arcExtraGF`:
    there exists an angelic `.predict` resolver such that for every demonic resolution and every
    `k`-step `RawMachineTrace` from `Machine.new (BasicMem X86_64) showcaseProg () .Stdout .Stderr`,
    no Specr spec-panic or stuck angelic choice occurs, every terminated execution satisfies
    `scTermOk` (`.MachineStop` / `.MemoryLeak` with empty I/O, or `.Deadlock`) and never terminates
    with `.Ub`, `.Abort`, or `.IllFormed`, and every running state after `k` steps has a
    spec-panic-free next `Machine.step` excluding `.Ub`, `.Abort`, and `.IllFormed`. -/
theorem showcaseProg_no_ub_panic_abort :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) showcaseProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          scTermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              scTermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine LLBC.llbc_verified_program_no_ub_panic_abort_gen (GF := ArcShowcaseGF)
    showcaseProg showcaseProg_initOk scTermPost scTermOk scTermPost_agree ?_ showcaseProg_hWP
  intro info out err h
  cases info <;> simp [scTermOk] at h ⊢

end MainAndAdequacy

end Part3SafeUnsafeLinkAndAdequacy

end LLBC.Showcases.UnsafeCellAndArc
