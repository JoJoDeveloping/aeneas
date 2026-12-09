import Proofs.LLBC.Adequacy
import Proofs.LLBC.ImportedAdequacy
import Proofs.LLBC.Reorg

/-!
# Wave 5 Flagship Showcase #2: Trait-Bounded Generics & `dyn Trait` VTable Dispatch

End-to-end validation of LLBC polymorphism, trait clauses, associated-type coherence,
and `dyn Trait` vtable dispatch over MiniRust:

1. **Part 1 — Trait-Bounded Generic Function & Associated-Type Coherence**:
   - Hand-constructed polymorphic bundle `polyTraitBundle` with trait `MyTrait` (method `get`,
     associated type `Out`), `impl MyTrait for u32`, and generic `call_method<T: MyTrait>(x: &T) -> u32`.
   - Generic `PolyFnSpec` (`callMethodPolySpec`) parameterized over ANY `κ : InstCtx` carrying a
     `TraitClauseSpec` (including `assocSem` coherence via `TraitClauseSpec.assocSem_coherent`),
     verified over the `u32`-instantiated `polyTraitTbl` via `LAllPolyAndUnsafeSpecs_loeb_split`,
     `lcfg_call_poly_trait_static_uninit`, and `lcfg_call_poly_trait_static_live`.
   - Concrete instantiation at `u32` (`evalPolyTySem`) via `buildCalleeInstCtx`,
     `LAllPolyAndUnsafeSpecs_lookup_poly`, `callMethod_shrValPlace_transport_u32`
     (`buildCalleeInstCtx_shrValPlace_transport_of_noAlias`), and `polyMain_call_callMethod_u32_step`
     (`lcfg_call_poly_direct_uninit`) through the polymorphic `PolyFnSpec`/`shrValPlace` interface.
2. **Part 2 — `dyn Trait` VTable Dispatch & By-Value `dyn` Wrapping (`R12-M3`)**:
   - Hand-constructed MiniRust `Program` `dynDispatchProg` with trait `MyTrait`, implementation
     `impl_fn(self: *const ()) -> u32`, vtable `vt0`, dispatcher
     `dyn_dispatch(d: &dyn MyTrait) -> u32` using `GetMetadata`, `VTableMethodLookup`,
     `GetThinPointer`, and `CallCoreWP.lcfg_call_dyn_vtable_of_vtableFromPtr`, plus `main`
     constructing the wide pointer (`ConstructWidePointer`), checking `res == 42`, printing `"42\n"`,
     and exiting cleanly.
   - Demonstration of `CallWP.lcfg_call_poly_dyn_byval_uninit` on a `TermInst.callDynByVal` step
     against `dtDynByValProg` (populated with concrete `dtDynByValVTable` and non-vacuity witness).
3. **Part 3 — Closed End-to-End `SafeStepsIO` & Raw Trace Adequacy Theorems**:
   - `dynDispatchProg_safe_io` (via `LLBC.llbc_par_verify_io_step`) and closed Iris-free
     `dynDispatchProg_no_ub_panic_abort` (via `LLBC.llbc_verified_program_no_ub_panic_abort_x86_64`),
     proving partial correctness under `BasicMem X86_64` with strictly standard axioms
     `[propext, Classical.choice, Quot.sound]`.
-/

local stepindex Nat

namespace LLBC.Showcases.DynTraitDispatch

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 1: Polymorphic Bundle & Static/Dynamic Foundations -/

section PolyTraitBundle

def dtU32Int : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩
def dtU32Ty : MiniRust.Ty := .Int dtU32Int
def dtSz4 : Size := Size.fromBytesConst 4
def dtAl4 : Align := ⟨2⟩

def dtTraitName : TraitName := ⟨mkName 0⟩
def dtU32RefPointee : PointeeInfo := (intResolvedTy dtU32Int dtAl4).pointee
def dtU32RefPtrTy : PtrType := .Ref .Immutable dtU32RefPointee

def polyTraitBundle : PolyBundle where
  crateName := "dyn_trait_showcase"
  targetTriple := "x86_64-unknown-linux-gnu"
  targetPtrBytes := 8
  cEnumMinBytes := 4
  polyTypes := #[
    .TypeVar 0 0,                         -- 0: T
    .Int dtU32Int,                        -- 1: u32
    .Ref .Immutable 0,                    -- 2: &T
    .TraitType 0 0 [] [] [],              -- 3: <T as MyTrait>::Out
    .Ref .Immutable 1,                    -- 4: &u32
    .DynTrait 0 [] true true,             -- 5: dyn MyTrait
    .Ref .Immutable 5,                    -- 6: &dyn MyTrait
    .FnDef                                -- 7: () (unit layout via FnDef)
  ]
  monoTypes := #[]
  traitRefs := #[
    .Clause 0 0 0,                        -- 0: T : MyTrait
    .TraitImpl 0 0 [] [] [],              -- 1: impl MyTrait for u32
    .Dyn 0 [] []                          -- 2: dyn MyTrait
  ]
  oracle := { entries := [] }
  adts := #[]
  traits := #[{
    id := 0
    name := "MyTrait"
    methods := ["get", "byval"]
    vtableMethodSlots := some [0, 1]
    methodSigs := [
      some { inputs := [2], output := 1, abi := .Rust },
      some { inputs := [0], output := 1, abi := .Rust }
    ]
    vtableMethodMap := [(0, 0), (1, 1)]
    impliedFreeze := true
    impliedUnpin := true
  }]
  traitImpls := #[{
    id := 0
    name := "impl_MyTrait_u32"
    traitId := 0
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    implTypeArgs := [1]
    types := [(0, 1)]
    methods := [
      (0, { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }),
      (1, { funId := 2, typeArgs := [], constArgs := [], traitRefs := [] })
    ]
  }]
  globals := #[]
  vtables := #[]
  functions := #[
    -- 0: impl_get_u32(x: &u32) -> u32
    {
      id := 0
      name := "impl_get_u32"
      safety := .Safe
      numTypeVars := 0
      numConstVars := 0
      numTraitClauses := 0
      locals := [(0, 1), (1, 4)]
      args := [1]
      ret := 0
      callingConvention := .Rust
      implicitWrites := false
      blocks := [
        (0, {
          statements := [.Assign (.Local 0) (.Load (.Deref (.Load (.Local 1)) 1))]
          terminator := .Return
          kind := .Regular
        })
      ]
      start := 0
    },
    -- 1: call_method<T: MyTrait>(x: &T) -> u32
    {
      id := 1
      name := "call_method"
      safety := .Safe
      numTypeVars := 1
      numConstVars := 0
      numTraitClauses := 1
      locals := [(0, 1), (1, 2)]
      args := [1]
      ret := 0
      callingConvention := .Rust
      implicitWrites := false
      blocks := [
        (0, {
          statements := []
          terminator := .Call (.Trait 0 0 [] [] []) .Rust [.ByValue (.Load (.Local 1))] (.Local 0) (some 1) none
          kind := .Regular
        }),
        (1, {
          statements := []
          terminator := .Call (.Trait 0 0 [] [] []) .Rust [.ByValue (.Load (.Local 1))] (.Local 0) (some 2) none
          kind := .Regular
        }),
        (2, {
          statements := []
          terminator := .Return
          kind := .Regular
        })
      ]
      start := 0
    },
    -- 2: impl_byval_u32(x: u32) -> u32
    {
      id := 2
      name := "impl_byval_u32"
      safety := .Safe
      numTypeVars := 0
      numConstVars := 0
      numTraitClauses := 0
      locals := [(0, 1), (1, 1)]
      args := [1]
      ret := 0
      callingConvention := .Rust
      implicitWrites := false
      blocks := [
        (0, {
          statements := [.Assign (.Local 0) (.Load (.Local 1))]
          terminator := .Return
          kind := .Regular
        })
      ]
      start := 0
    },
    -- 3: poly_main() -> ()
    {
      id := 3
      name := "poly_main"
      safety := .Safe
      numTypeVars := 0
      numConstVars := 0
      numTraitClauses := 0
      locals := [(0, 7), (1, 1), (2, 4), (3, 1)]
      args := []
      ret := 0
      callingConvention := .Rust
      implicitWrites := false
      blocks := [
        (0, {
          statements := [
            .StorageLive 1,
            .Assign (.Local 1) (.Constant (.Int 42 dtU32Int) 1),
            .StorageLive 2,
            .Assign (.Local 2) (.AddrOf (.Local 1) 4),
            .StorageLive 3
          ]
          terminator := .Call (.Fun { funId := 1, typeArgs := [1], constArgs := [], traitRefs := [1] })
            .Rust [.ByValue (.Load (.Local 2))] (.Local 3) (some 1) none
          kind := .Regular
        }),
        (1, {
          statements := [
            .StorageDead 3,
            .StorageDead 2,
            .StorageDead 1,
            .Assign (.Local 0) (.Tuple [] 7)
          ]
          terminator := .Return
          kind := .Regular
        })
      ]
      start := 0
    }
  ]
  startFn := some 3

def dtU32Resolved : ResolvedTy := intResolvedTy dtU32Int dtAl4

def dtImplGetU32MonoFn : Function := {
  locals := SpecMap.mk [(⟨mkName 0⟩, dtU32Ty), (⟨mkName 1⟩, .Ptr dtU32RefPtrTy)]
  args := [⟨mkName 1⟩]
  ret := ⟨mkName 0⟩
  calling_convention := .Rust
  blocks := SpecMap.mk [
    (⟨mkName 0⟩, {
      statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) dtU32Ty))]
      terminator := .Return
      kind := .Regular
    })
  ]
  start := ⟨mkName 0⟩
  implicit_writes := false
}

def dtCallMethodU32MonoFn : Function := {
  locals := SpecMap.mk [(⟨mkName 0⟩, dtU32Ty), (⟨mkName 1⟩, .Ptr dtU32RefPtrTy)]
  args := [⟨mkName 1⟩]
  ret := ⟨mkName 0⟩
  calling_convention := .Rust
  blocks := SpecMap.mk [
    (⟨mkName 0⟩, {
      statements := []
      terminator := .Call (.Constant (.FnPointer ⟨mkName 2⟩) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    }),
    (⟨mkName 1⟩, {
      statements := []
      terminator := .Call (.Constant (.FnPointer ⟨mkName 2⟩) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 2⟩) none
      kind := .Regular
    }),
    (⟨mkName 2⟩, {
      statements := []
      terminator := .Return
      kind := .Regular
    })
  ]
  start := ⟨mkName 0⟩
  implicit_writes := false
}

def dtPolyMainMonoFn : Function := {
  locals := SpecMap.mk [
    (⟨mkName 0⟩, MiniRust.Poly.unitTy),
    (⟨mkName 1⟩, dtU32Ty),
    (⟨mkName 2⟩, .Ptr dtU32RefPtrTy),
    (⟨mkName 3⟩, dtU32Ty)
  ]
  args := []
  ret := ⟨mkName 0⟩
  calling_convention := .Rust
  blocks := SpecMap.mk [
    (⟨mkName 0⟩, {
      statements := [
        .StorageLive ⟨mkName 1⟩,
        .Assign (.Local ⟨mkName 1⟩) (.Constant (.Int 42) dtU32Ty),
        .StorageLive ⟨mkName 2⟩,
        .Assign (.Local ⟨mkName 2⟩) (.AddrOf (.Local ⟨mkName 1⟩) dtU32RefPtrTy),
        .StorageLive ⟨mkName 3⟩
      ]
      terminator := .Call (.Constant (.FnPointer ⟨mkName 1⟩) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 2⟩))] (.Local ⟨mkName 3⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    }),
    (⟨mkName 1⟩, {
      statements := [
        .StorageDead ⟨mkName 3⟩,
        .StorageDead ⟨mkName 2⟩,
        .StorageDead ⟨mkName 1⟩,
        .Assign (.Local ⟨mkName 0⟩) (.Tuple [] MiniRust.Poly.unitTy)
      ]
      terminator := .Return
      kind := .Regular
    })
  ]
  start := ⟨mkName 0⟩
  implicit_writes := false
}

def polyTraitProg : Program where
  functions := SpecMap.mk [
    (⟨mkName 0⟩, dtPolyMainMonoFn),
    (⟨mkName 1⟩, dtCallMethodU32MonoFn),
    (⟨mkName 2⟩, dtImplGetU32MonoFn),
    (⟨mkName 3⟩, makeStartFunction ⟨mkName 0⟩)
  ]
  start := ⟨mkName 3⟩
  globals := SpecMap.empty
  traits := buildTraitsMap polyTraitBundle
  vtables := SpecMap.empty

def polyTraitTbl : MonoTables where
  fnOfKey k :=
    if k == { funId := 3, env := { tyArgs := [], constArgs := [], traitArgs := [] } } then some ⟨mkName 0⟩
    else if k == { funId := 1, env := { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] } } then some ⟨mkName 1⟩
    else if k == { funId := 0, env := { tyArgs := [], constArgs := [], traitArgs := [] } } then some ⟨mkName 2⟩
    else none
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

theorem polyTraitProg_initOk : polyTraitProg.InitOk X86_64 = true := by
  cbv

theorem polyTrait_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

theorem polyTrait_oracleValid :
    OracleValid X86_64 polyTraitProg polyTraitBundle :=
  ⟨by simp [OracleNoConflicts, polyTraitBundle], fun _ h => by simp [polyTraitBundle] at h⟩

theorem polyTrait_bundlePolyTysWf :
    BundlePolyTysWf X86_64 polyTraitProg polyTraitBundle where
  target_wf := by decide
  int_wf it hit := by
    simp only [polyTraitBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hit
    rcases hit with h | h | h | h | h | h | h | h <;> cases h
    decide
  dyn_trait_wf tid assocs isFreeze isUnpin {assocTraitArgs} hdyn := by
    change PolyTyDef.DynTrait tid assocs isFreeze isUnpin assocTraitArgs ∈ [
      .TypeVar 0 0, .Int dtU32Int, .Ref .Immutable 0, .TraitType 0 0 [] [] [],
      .Ref .Immutable 1, .DynTrait 0 [] true true, .Ref .Immutable 5, .FnDef] at hdyn
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hdyn
    rcases hdyn with h | h | h | h | h | h | h | h <;> cases h
    have htr : polyTraitProg.traits.containsKey ⟨mkName 0⟩ = true := by cbv
    exact htr
  vtable_ptr_wf tid hvt := by
    simp only [polyTraitBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hvt
    rcases hvt with h | h | h | h | h | h | h | h <;> cases h
  adt_vtable_wf adt _ hadt := by simp [polyTraitBundle] at hadt
  pattern_wf base pat hpat := by
    simp only [polyTraitBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpat
    rcases hpat with h | h | h | h | h | h | h | h <;> cases h

theorem polyTrait_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 polyTraitProg polyTraitBundle declId :=
  fun _ => OracleDeclExactNonLegacy.of_no_adt (fun _ hadt => by simp [findAdt?, polyTraitBundle] at hadt)

private theorem getPolyTy?_ge8 (n : Nat) :
    getPolyTy? polyTraitBundle (n + 8) = .error s!"invalid PolyTyId {n + 8}" := by
  unfold getPolyTy?
  have hlt : ¬(n + 8 < polyTraitBundle.polyTypes.size) := by
    change ¬(n + 8 < 8); omega
  simp [hlt]; rfl

private theorem getTraitRefDef?_ge3 (n : Nat) :
    getTraitRefDef? polyTraitBundle (n + 3) = .error s!"invalid TraitRefId {n + 3}" := by
  unfold getTraitRefDef?
  have hlt : ¬(n + 3 < polyTraitBundle.traitRefs.size) := by
    change ¬(n + 3 < 3); omega
  simp [hlt]; rfl

private theorem findTraitImpl?_0 :
    MiniRust.Poly.findTraitImpl? polyTraitBundle 0 =
      .ok {
        id := 0, name := "impl_MyTrait_u32", traitId := 0,
        numTypeVars := 0, numConstVars := 0, numTraitClauses := 0,
        implTypeArgs := [1], types := [(0, 1)],
        methods := [
          (0, { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }),
          (1, { funId := 2, typeArgs := [], constArgs := [], traitRefs := [] })
        ]
      } := rfl

private theorem findTraitImpl?_succ (n : Nat) :
    MiniRust.Poly.findTraitImpl? polyTraitBundle (n + 1) =
      .error s!"missing PolyTraitImpl {n + 1}" := rfl

private theorem getPolyTy?_0 : getPolyTy? polyTraitBundle 0 = .ok (.TypeVar 0 0) := rfl
theorem getPolyTy?_1 : getPolyTy? polyTraitBundle 1 = .ok (.Int dtU32Int) := rfl
private theorem getPolyTy?_2 : getPolyTy? polyTraitBundle 2 = .ok (.Ref .Immutable 0) := rfl
private theorem getPolyTy?_3 : getPolyTy? polyTraitBundle 3 = .ok (.TraitType 0 0 [] [] []) := rfl
private theorem getPolyTy?_4 : getPolyTy? polyTraitBundle 4 = .ok (.Ref .Immutable 1) := rfl
private theorem getPolyTy?_5 : getPolyTy? polyTraitBundle 5 = .ok (.DynTrait 0 [] true true) := rfl
private theorem getPolyTy?_6 : getPolyTy? polyTraitBundle 6 = .ok (.Ref .Immutable 5) := rfl
private theorem getPolyTy?_7 : getPolyTy? polyTraitBundle 7 = .ok .FnDef := rfl

private theorem getTraitRefDef?_0 : getTraitRefDef? polyTraitBundle 0 = .ok (.Clause 0 0 0) := rfl
private theorem getTraitRefDef?_1 : getTraitRefDef? polyTraitBundle 1 = .ok (.TraitImpl 0 0 [] [] []) := rfl
private theorem getTraitRefDef?_2 : getTraitRefDef? polyTraitBundle 2 = .ok (.Dyn 0 [] []) := rfl

private theorem resolveTraitRef?_polyTraitBundle_step (env : MonoEnv) (id m : Nat) :
    MiniRust.Poly.resolveTraitRef? X86_64 polyTraitBundle env id (m + 2) =
      MiniRust.Poly.resolveTraitRef? X86_64 polyTraitBundle env id 2 := by
  match id with
  | 0 =>
    unfold MiniRust.Poly.resolveTraitRef?
    rw [getTraitRefDef?_0]; rfl
  | 1 =>
    unfold MiniRust.Poly.resolveTraitRef?
    rw [getTraitRefDef?_1]
    simp only [bind, Except.bind, List.forIn_nil, Pure.pure, Except.pure]
  | 2 =>
    unfold MiniRust.Poly.resolveTraitRef?
    rw [getTraitRefDef?_2]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure, List.forIn_nil]
    rw [List.drop_nil]
    have hk : ∀ k, MiniRust.Poly.evalPolyTraitArgKey? X86_64 polyTraitBundle env [] [] (k + 1) = some ([], []) := by
      intro k
      unfold MiniRust.Poly.evalPolyTraitArgKey?
      rfl
    rw [hk m, hk 0]
  | n + 3 =>
    unfold MiniRust.Poly.resolveTraitRef?
    rw [getTraitRefDef?_ge3 n]
    rfl

private theorem resolvePoly?_0_step (env : MonoEnv) (allowPo : Bool) (m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 0 allowPo (m + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 0 allowPo 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_0]; rfl

private theorem resolvePoly?_1_step (env : MonoEnv) (allowPo : Bool) (m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 1 allowPo (m + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 1 allowPo 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_1]; rfl

private theorem resolvePoly?_5_step (env : MonoEnv) (allowPo : Bool) (m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 5 allowPo (m + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 5 allowPo 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_5]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  simp only [List.forIn_nil]
  rfl

private theorem resolvePoly?_3_step (env : MonoEnv) (allowPo : Bool) (m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 3 allowPo (m + 4) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 3 allowPo 4 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_3]
  dsimp only [bind, Except.bind]
  rw [resolveTraitRef?_polyTraitBundle_step env 0 (m + 1),
    ← resolveTraitRef?_polyTraitBundle_step env 0 1]
  cases MiniRust.Poly.resolveTraitRef? X86_64 polyTraitBundle env 0 3 with
  | error _ => rfl
  | ok rRef =>
    cases rRef with
    | Impl implId implTys implConsts implTrs =>
      cases implId with
      | zero =>
        dsimp only [bind, Except.bind]
        rw [findTraitImpl?_0]
        dsimp only [bind, Except.bind, List.find?, List.forIn_nil, Pure.pure, Except.pure]
        rw [show ((0 : Nat) == 0) = true from rfl]
        dsimp only
        rw [resolvePoly?_1_step _ allowPo (m + 2) nst nnt, resolvePoly?_1_step _ allowPo 2 nst nnt]
      | succ n =>
        dsimp only [bind, Except.bind]
        rw [findTraitImpl?_succ n]
    | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ => rfl

private theorem resolvePoly?_polyTraitBundle_step (env : MonoEnv) (allowPo : Bool) (id m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env id allowPo (m + 5) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env id allowPo 5 nst nnt := by
  match id with
  | 0 => exact (resolvePoly?_0_step env allowPo (m + 4) nst nnt).trans (resolvePoly?_0_step env allowPo 4 nst nnt).symm
  | 1 => exact (resolvePoly?_1_step env allowPo (m + 4) nst nnt).trans (resolvePoly?_1_step env allowPo 4 nst nnt).symm
  | 2 =>
    unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_2]
    dsimp only [bind, Except.bind]
    rw [resolvePoly?_0_step env true (m + 3) false false, resolvePoly?_0_step env true 3 false false]
  | 3 => exact (resolvePoly?_3_step env allowPo (m + 1) nst nnt).trans (resolvePoly?_3_step env allowPo 1 nst nnt).symm
  | 4 =>
    unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_4]
    dsimp only [bind, Except.bind]
    rw [resolvePoly?_1_step env true (m + 3) false false, resolvePoly?_1_step env true 3 false false]
  | 5 => exact (resolvePoly?_5_step env allowPo (m + 4) nst nnt).trans (resolvePoly?_5_step env allowPo 4 nst nnt).symm
  | 6 =>
    unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_6]
    dsimp only [bind, Except.bind]
    rw [resolvePoly?_5_step env true (m + 3) false false, resolvePoly?_5_step env true 3 false false]
  | 7 => unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_7]; rfl
  | n + 8 => unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_ge8 n]; rfl

theorem polyTrait_bundleFuelStable :
    BundleFuelStable X86_64 polyTraitBundle := by
  intro env id allowPo fuel needSelfTrees needNicheTree r hge hres
  obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 5 := ⟨fuel - 5, by omega⟩
  rw [show m + 5 + 1 = (m + 1) + 5 from by omega,
    resolvePoly?_polyTraitBundle_step env allowPo id (m + 1) needSelfTrees needNicheTree,
    ← resolvePoly?_polyTraitBundle_step env allowPo id m needSelfTrees needNicheTree]
  exact hres

end PolyTraitBundle

/-! ## Section 2: Part 1 — Trait-Bounded Generic `call_method<T: MyTrait>`, Associated-Type Coherence, & Instantiation -/

section Part1PolyTraitStatic

theorem dtU32Ty_wf (prog : Program) : dtU32Ty.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf dtU32Ty dtU32Int IntType.checkWf
  rfl

theorem dtU32Ty_layout :
    dtU32Ty.layout? X86_64 = some (.Sized (Size.fromBytesConst 4) dtAl4) := by
  rfl

theorem dtU32RefPointee_wf (prog : Program) :
    dtU32RefPointee.checkWf X86_64 prog = .ok () := by
  unfold dtU32RefPointee intResolvedTy PointeeInfo.checkWf LayoutStrategy.checkWf
    UnsafeCellStrategy.checkWf
  rfl

theorem dtU32Resolved_wf (prog : Program) :
    LLBC.Poly.ResolvedTyWf X86_64 prog dtU32Resolved := by
  refine ⟨dtU32Ty_wf prog, rfl, dtU32RefPointee_wf prog, ?_⟩
  simp [dtU32Resolved, intResolvedTy, LLBC.Poly.DynAssocListAll]

theorem dtU32RefPtrTy_wf (prog : Program) :
    (Ty.Ptr dtU32RefPtrTy).Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf dtU32RefPtrTy PtrType.checkWf
  dsimp only
  rw [dtU32RefPointee_wf prog]
  rfl

theorem dtImpl0Ref_wf :
    LLBC.Poly.ResolvedTraitRefWf X86_64 polyTraitProg (.Impl 0 [] [] []) := by
  simp [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll]

private theorem resolvePoly?_polyTraitBundle_u32 (env : MonoEnv) (allowPo : Bool := false) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 1 allowPo 64 = .ok dtU32Resolved := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_1]
  rfl

private theorem resolvePoly?_polyTraitBundle_u32_ref (env : MonoEnv) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 4 false 64 =
      .ok {
        ty := .Ptr dtU32RefPtrTy,
        pointee := {
          layout := .Sized (Size.fromBytesConst 8) (Target.ptrAlign X86_64),
          inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
        },
        nominalKey := .ref .Immutable (.int dtU32Int)
      } := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_4]
  dsimp only [bind, Except.bind]
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_1]
  rfl

private theorem resolvePoly?_polyTraitBundle_unit (env : MonoEnv) :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle env 7 false 64 =
      .ok unitResolvedTy := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_7]
  rfl

private theorem resolvePoly?_polyTraitBundle_tv0 :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle
      { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] } 0 false 64 =
      .ok dtU32Resolved := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_0]
  rfl

private theorem resolvePoly?_polyTraitBundle_ref_tv0 :
    MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle
      { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] } 2 false 64 =
      .ok {
        ty := .Ptr dtU32RefPtrTy,
        pointee := {
          layout := .Sized (Size.fromBytesConst 8) (Target.ptrAlign X86_64),
          inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
        },
        nominalKey := .ref .Immutable (.int dtU32Int)
      } := by
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_2]
  dsimp only [bind, Except.bind]
  unfold MiniRust.Poly.resolvePoly?
  rw [getPolyTy?_0]
  rfl

theorem resolveCalleeFull?_polyTrait_trait0 :
    resolveCalleeFull? X86_64 polyTraitBundle
      { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] }
      (.Trait 0 0 [] [] []) =
      .ok (.mono { funId := 0, env := { tyArgs := [], constArgs := [], traitArgs := [] } }) := by
  unfold resolveCalleeFull?
  dsimp only [bind, Except.bind]
  rw [resolveTraitRef?_polyTraitBundle_step _ 0 62]
  unfold MiniRust.Poly.resolveTraitRef?
  rw [getTraitRefDef?_0]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rw [show ((0 : Nat) != 0) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [List.getElem?_cons_zero]
  rw [findTraitImpl?_0]
  dsimp only [List.find?, resolveConstsAndTraits, List.mapM, List.mapM.loop,
    List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure]
  rw [show ((0 : Nat) == 0) = true from rfl]
  rfl

private def polyTraitKey3 : MonoKey :=
  { funId := 3, env := { tyArgs := [], constArgs := [], traitArgs := [] } }

private def polyTraitKey1 : MonoKey :=
  { funId := 1, env := { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] } }

private def polyTraitKey0 : MonoKey :=
  { funId := 0, env := { tyArgs := [], constArgs := [], traitArgs := [] } }

private theorem polyTraitKey0_noCycle : EnvNoCycleStubs polyTraitKey0.env :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem polyTraitKey0_dynNorm : EnvDynKeysNorm polyTraitKey0.env :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem polyTraitKey3_noCycle : EnvNoCycleStubs polyTraitKey3.env :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem polyTraitKey3_dynNorm : EnvDynKeysNorm polyTraitKey3.env :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem polyTraitKey1_noCycle : EnvNoCycleStubs polyTraitKey1.env := by
  refine ⟨fun r hr => ?_, fun tr htr => ?_⟩
  · simp only [polyTraitKey1, List.mem_singleton] at hr; rw [hr]; rfl
  · simp only [polyTraitKey1, List.mem_singleton] at htr; rw [htr]
    simp [TraitRefAllTy]

private theorem polyTraitKey1_dynNorm : EnvDynKeysNorm polyTraitKey1.env := by
  refine ⟨fun r hr => ?_, fun tr htr => ?_⟩
  · simp only [polyTraitKey1, List.mem_singleton] at hr; rw [hr]
    simp [ResolvedTyDynKeysNorm, dtU32Resolved, intResolvedTy, normDynAssocArgKeys,
      normDynAssocValKeys, DynAssocListDynKeysNorm]
  · simp only [polyTraitKey1, List.mem_singleton] at htr; rw [htr]
    simp [TraitRefDynKeysNorm]

private theorem polyTraitKey_eq_of_beq {k1 k2 : MonoKey}
    (hc1 : EnvNoCycleStubs k1.env) (hc2 : EnvNoCycleStubs k2.env)
    (hn1 : EnvDynKeysNorm k1.env) (hn2 : EnvDynKeysNorm k2.env)
    (hbeq : (k1 == k2) = true) : k1 = k2 := by
  cases k1 with | mk fid1 env1 isi1 cg1 nr1 =>
  cases k2 with | mk fid2 env2 isi2 cg2 nr2 =>
  change (fid1 == fid2 && env1 == env2 && isi1 == isi2 && cg1 == cg2 && nr1 == nr2) = true at hbeq
  simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
  rcases hbeq with ⟨⟨⟨⟨rfl, henv⟩, rfl⟩, rfl⟩, rfl⟩
  have henv_eq := monoEnv_eq_of_beq_noCycleStubs_norm hc1 hc2 hn1 hn2 henv
  dsimp only at henv_eq
  rw [henv_eq]

private def polyTraitInitSt : MonoState where
  worklist := []
  assigned := [
    (polyTraitKey0, ⟨mkName 2⟩),
    (polyTraitKey1, ⟨mkName 1⟩),
    (polyTraitKey3, ⟨mkName 0⟩)
  ]
  assignedByFun :=
    (({} : Std.HashMap Nat (List (MonoKey × FnName))).insert 3 [(polyTraitKey3, ⟨mkName 0⟩)]).insert 1 [(polyTraitKey1, ⟨mkName 1⟩)]
      |>.insert 0 [(polyTraitKey0, ⟨mkName 2⟩)]
  functions := SpecMap.mk [
    (⟨mkName 0⟩, dtPolyMainMonoFn),
    (⟨mkName 1⟩, dtCallMethodU32MonoFn),
    (⟨mkName 2⟩, dtImplGetU32MonoFn)
  ]
  nextFnId := 3
  nextPromotedGlobalId := bundleBasePromId polyTraitBundle

private theorem polyTraitInitSt_wf :
    MonoState.Wf X86_64 polyTraitBundle polyTraitInitSt where
  assigned_nodup := by
    simp only [polyTraitInitSt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, _root_.or_false, not_or, not_false_eq_true, _root_.and_true, List.nodup_nil]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  assigned_beq_pw := by
    simp only [polyTraitInitSt, List.pairwise_cons, List.mem_cons, List.not_mem_nil, _root_.or_false,
      List.Pairwise.nil, _root_.and_true]
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun _ h => by cases h⟩
    · rcases ha with rfl | rfl <;> rfl
    · rcases ha with rfl; rfl
  assigned_ids := by
    intro p hp
    simp only [polyTraitInitSt, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  assignedByFun_sub := by
    intro fid p hp
    rcases fid with _ | _ | _ | _ | fid'
    · dsimp only [polyTraitInitSt] at hp
      rw [Std.HashMap.getD_insert] at hp
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact ⟨by simp [polyTraitInitSt], rfl⟩
    · dsimp only [polyTraitInitSt] at hp
      rw [Std.HashMap.getD_insert, Std.HashMap.getD_insert] at hp
      simp only [show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, List.mem_singleton] at hp
      subst hp; exact ⟨by simp [polyTraitInitSt], rfl⟩
    · dsimp only [polyTraitInitSt] at hp
      rw [Std.HashMap.getD_insert, Std.HashMap.getD_insert, Std.HashMap.getD_insert] at hp
      simp at hp
    · dsimp only [polyTraitInitSt] at hp
      rw [Std.HashMap.getD_insert, Std.HashMap.getD_insert, Std.HashMap.getD_insert] at hp
      simp only [show ((0 : Nat) == 3) = false from rfl, show ((1 : Nat) == 3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.mem_singleton] at hp
      subst hp; exact ⟨by simp [polyTraitInitSt], rfl⟩
    · dsimp only [polyTraitInitSt] at hp
      have hne0 : ((0 : Nat) == fid' + 4) = false := beq_false_of_ne (by omega)
      have hne1 : ((1 : Nat) == fid' + 4) = false := beq_false_of_ne (by omega)
      have hne3 : ((3 : Nat) == fid' + 4) = false := beq_false_of_ne (by omega)
      rw [Std.HashMap.getD_insert, hne0, Std.HashMap.getD_insert, hne1,
        Std.HashMap.getD_insert, hne3] at hp
      simp at hp
  assignedByFun_compl := by
    intro p hp
    simp only [polyTraitInitSt, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl
    · dsimp only [polyTraitInitSt, polyTraitKey0]
      rw [Std.HashMap.getD_insert]
      simp
    · dsimp only [polyTraitInitSt, polyTraitKey1]
      rw [Std.HashMap.getD_insert, Std.HashMap.getD_insert]
      simp [show ((0 : Nat) == 1) = false from rfl]
    · dsimp only [polyTraitInitSt, polyTraitKey3]
      rw [Std.HashMap.getD_insert, Std.HashMap.getD_insert, Std.HashMap.getD_insert]
      simp [show ((0 : Nat) == 3) = false from rfl, show ((1 : Nat) == 3) = false from rfl]
  worklist_sub _ h := by simp [polyTraitInitSt] at h
  worklist_nodup := by simp [polyTraitInitSt]
  worklist_notin_funs _ h := by simp [polyTraitInitSt] at h
  funs_ids fnName fn hget := by
    change SpecMap.get (SpecMap.mk [(⟨mkName 0⟩, dtPolyMainMonoFn), (⟨mkName 1⟩, dtCallMethodU32MonoFn), (⟨mkName 2⟩, dtImplGetU32MonoFn)]) fnName = some fn at hget
    unfold SpecMap.get at hget; dsimp only [List.find?] at hget
    cases h0 : (compare (⟨mkName 0⟩ : FnName) fnName == .eq)
    · rw [h0] at hget
      cases h1 : (compare (⟨mkName 1⟩ : FnName) fnName == .eq)
      · rw [h1] at hget
        cases h2 : (compare (⟨mkName 2⟩ : FnName) fnName == .eq)
        · rw [h2] at hget; cases hget
        · rw [h2] at hget; cases hget
          exact ⟨2, by decide, (Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp h2)).symm⟩
      · rw [h1] at hget; cases hget
        exact ⟨1, by decide, (Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp h1)).symm⟩
    · rw [h0] at hget; cases hget
      exact ⟨0, by decide, (Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp h0)).symm⟩
  assigned_compl p hp := by
    simp only [polyTraitInitSt, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inr ⟨dtImplGetU32MonoFn, rfl⟩
    · exact Or.inr ⟨dtCallMethodU32MonoFn, rfl⟩
    · exact Or.inr ⟨dtPolyMainMonoFn, rfl⟩
  dropShims_nodup := by simp [polyTraitInitSt]
  dropShims_beq_pw := by simp [polyTraitInitSt]
  dropShims_funs _ h := by simp [polyTraitInitSt] at h
  vtableMethodShims_nodup := by simp [polyTraitInitSt]
  vtableMethodShims_funs _ h := by simp [polyTraitInitSt] at h
  superGetters_nodup := by simp [polyTraitInitSt]
  superGetters_funs _ h := by simp [polyTraitInitSt] at h
  dynTramp_nodup := by simp [polyTraitInitSt]
  dynTramp_funs _ h := by simp [polyTraitInitSt] at h
  staticGetters_nodup := by simp [polyTraitInitSt]
  staticGetters_funs _ h := by simp [polyTraitInitSt] at h
  staticGetters_globals _ h := by simp [polyTraitInitSt] at h
  staticInitAddrs_funs _ h := by simp [polyTraitInitSt] at h
  staticInitAddrs_nodup := by simp [polyTraitInitSt]
  builtinCopyClones_funs _ h := by simp [polyTraitInitSt] at h
  builtinCopyClones_beq_pw := by simp [polyTraitInitSt]
  constInitCaches_beq_pw := by simp [polyTraitInitSt]
  staticInitData_nodup := by simp [polyTraitInitSt]
  promoted_ids _ h := by simp [polyTraitInitSt] at h
  promoted_nodup := by simp [polyTraitInitSt]
  staticInitLock_prom _ h := by simp [polyTraitInitSt] at h
  staticInitData_prom _ _ _ h := by simp [polyTraitInitSt] at h
  constInitCaches_prom _ _ _ _ h := by simp [polyTraitInitSt] at h
  promoted_cache_disj := by simp [polyTraitInitSt]
  assigned_env_noCycle p hp := by
    simp only [polyTraitInitSt, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact polyTraitKey0_noCycle
    · exact polyTraitKey1_noCycle
    · exact polyTraitKey3_noCycle
  assigned_env_norm p hp := by
    simp only [polyTraitInitSt, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact polyTraitKey0_dynNorm
    · exact polyTraitKey1_dynNorm
    · exact polyTraitKey3_dynNorm
  vtAssigned_nodup := by simp [polyTraitInitSt]
  vtAssigned_beq_pw := by simp [polyTraitInitSt]
  vtAssigned_ids _ h := by simp [polyTraitInitSt] at h
  synthVt_nodup := by simp [polyTraitInitSt]
  synthVt_beq_pw := by simp [polyTraitInitSt]
  synthVt_ids _ h := by simp [polyTraitInitSt] at h
  builtinVt_nodup := by simp [polyTraitInitSt]
  builtinVt_beq_pw := by simp [polyTraitInitSt]
  builtinVt_ids _ h := by simp [polyTraitInitSt] at h
  vtables_ids _ _ h := by simp [polyTraitInitSt, SpecMap.get, SpecMap.empty] at h
  pending_ids _ h := by cases h
  vtAssigned_compl _ h := by simp [polyTraitInitSt] at h
  synthVt_compl _ h := by simp [polyTraitInitSt] at h
  builtinVt_compl _ h := by simp [polyTraitInitSt] at h

private theorem polyTraitInitSt_embedded :
    MonoTables.Embedded polyTraitInitSt polyTraitProg polyTraitTbl where
  fn_sub k nm h := by
    simp only [polyTraitInitSt, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.find?] at h
    cases hk3 : (polyTraitKey3 == k)
    · rw [hk3] at h
      cases hk1 : (polyTraitKey1 == k)
      · rw [hk1] at h
        cases hk0 : (polyTraitKey0 == k)
        · rw [hk0] at h; cases h
        · rw [hk0] at h; cases h
          have hk0' : (k == polyTraitKey0) = true := BEq.symm hk0
          have hk3' : (k == polyTraitKey3) = false := by
            cases h3 : (k == polyTraitKey3)
            · rfl
            · exact absurd (BEq.symm h3) (by rw [hk3]; decide)
          have hk1' : (k == polyTraitKey1) = false := by
            cases h1 : (k == polyTraitKey1)
            · rfl
            · exact absurd (BEq.symm h1) (by rw [hk1]; decide)
          dsimp [polyTraitTbl, polyTraitKey3, polyTraitKey1, polyTraitKey0] at hk3' hk1' hk0' ⊢
          rw [hk3', hk1', hk0']; rfl
      · rw [hk1] at h; cases h
        have hk1' : (k == polyTraitKey1) = true := BEq.symm hk1
        have hk3' : (k == polyTraitKey3) = false := by
          cases h3 : (k == polyTraitKey3)
          · rfl
          · exact absurd (BEq.symm h3) (by rw [hk3]; decide)
        dsimp [polyTraitTbl, polyTraitKey3, polyTraitKey1] at hk3' hk1' ⊢
        rw [hk3', hk1']; rfl
    · rw [hk3] at h; cases h
      have hk3' : (k == polyTraitKey3) = true := BEq.symm hk3
      dsimp [polyTraitTbl, polyTraitKey3] at hk3' ⊢
      rw [hk3']; rfl
  vt_sub _ _ h := by simp [polyTraitInitSt] at h
  synth_sub _ _ _ h := by simp [polyTraitInitSt] at h
  builtin_sub _ _ _ _ h := by simp [polyTraitInitSt] at h
  dropShim_sub _ _ _ _ h := by simp [polyTraitInitSt] at h
  vtableMethodShim_sub _ _ _ _ _ _ h := by simp [polyTraitInitSt] at h
  dyn_sub _ _ _ _ _ _ _ h := by simp [polyTraitInitSt] at h
  super_sub _ _ _ h := by simp [polyTraitInitSt] at h
  static_sub _ _ _ h := by simp [polyTraitInitSt] at h
  builtinCopyClone_sub _ _ _ h := by simp [polyTraitInitSt] at h
  staticInitAddr_sub _ _ _ h := by simp [polyTraitInitSt] at h
  staticInitLock_sub _ h := by simp [polyTraitInitSt] at h
  constInitCaches_sub _ _ _ h := by simp [polyTraitInitSt] at h
  staticInitData_sub _ _ h := by simp [polyTraitInitSt] at h
  used_globals_sub _ h := by simp [polyTraitInitSt] at h
  promoted_sub _ _ h := by simp [polyTraitInitSt] at h
  funs_sub fnName fn hget := by
    change SpecMap.get (SpecMap.mk [(⟨mkName 0⟩, dtPolyMainMonoFn), (⟨mkName 1⟩, dtCallMethodU32MonoFn), (⟨mkName 2⟩, dtImplGetU32MonoFn)]) fnName = some fn at hget
    change SpecMap.get (SpecMap.mk [(⟨mkName 0⟩, dtPolyMainMonoFn), (⟨mkName 1⟩, dtCallMethodU32MonoFn), (⟨mkName 2⟩, dtImplGetU32MonoFn), (⟨mkName 3⟩, makeStartFunction ⟨mkName 0⟩)]) fnName = some fn
    unfold SpecMap.get at hget ⊢; dsimp only [List.find?] at hget ⊢
    cases h0 : (compare (⟨mkName 0⟩ : FnName) fnName == .eq)
    · rw [h0] at hget
      cases h1 : (compare (⟨mkName 1⟩ : FnName) fnName == .eq)
      · rw [h1] at hget
        cases h2 : (compare (⟨mkName 2⟩ : FnName) fnName == .eq)
        · rw [h2] at hget; cases hget
        · rw [h2] at hget; exact hget
      · rw [h1] at hget; exact hget
    · rw [h0] at hget; exact hget
  vtables_sub _ _ h := by cases h

private theorem instantiatePolyFunction?_key3 :
    instantiatePolyFunction? X86_64 polyTraitBundle polyTraitBundle.functions[3] polyTraitKey3 polyTraitInitSt =
      .ok (dtPolyMainMonoFn, polyTraitInitSt) := by
  have hpf3 : polyTraitBundle.functions[3] = {
      id := 3
      name := "poly_main"
      safety := .Safe
      numTypeVars := 0
      numConstVars := 0
      numTraitClauses := 0
      locals := [(0, 7), (1, 1), (2, 4), (3, 1)]
      args := []
      ret := 0
      callingConvention := .Rust
      implicitWrites := false
      blocks := [
        (0, {
          statements := [
            .StorageLive 1,
            .Assign (.Local 1) (.Constant (.Int 42 dtU32Int) 1),
            .StorageLive 2,
            .Assign (.Local 2) (.AddrOf (.Local 1) 4),
            .StorageLive 3
          ]
          terminator := .Call (.Fun { funId := 1, typeArgs := [1], constArgs := [], traitRefs := [1] })
            .Rust [.ByValue (.Load (.Local 2))] (.Local 3) (some 1) none
          kind := .Regular
        }),
        (1, {
          statements := [
            .StorageDead 3,
            .StorageDead 2,
            .StorageDead 1,
            .Assign (.Local 0) (.Tuple [] 7)
          ]
          terminator := .Return
          kind := .Regular
        })
      ]
      start := 0
    } := rfl
  rw [hpf3]
  unfold instantiatePolyFunction?
  dsimp only [polyTraitKey3]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.forIn_cons, List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure]
  rw [resolvePoly?_polyTraitBundle_unit, resolvePoly?_polyTraitBundle_u32,
    resolvePoly?_polyTraitBundle_u32_ref]
  have hpo0 : (unitResolvedTy.poTree != PointeeOnlyTree.plain) = false := rfl
  have hpo1 : (dtU32Resolved.poTree != PointeeOnlyTree.plain) = false := rfl
  have hpo_pl : (PointeeOnlyTree.plain != PointeeOnlyTree.plain) = false := rfl
  have hcik : (ConstInitKind.None == ConstInitKind.ConstOrPromoted) = false := rfl
  have hcn : (ConstInitKind.None != ConstInitKind.None) = false := rfl
  have hne : (({} : Std.HashSet Nat).isEmpty) = true := Std.HashSet.isEmpty_emptyWithCapacity
  simp only [hpo0, hpo1, hpo_pl, hcik, hcn, hne, Bool.not_true, Bool.false_and, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, lowerStmt?, lowerValue?, lowerPlace?, lowerPlaceCore?,
    lowerTerm?, lowerArgsAndRet?, lowerArg?]
  simp only [List.any_nil, Bool.not_false, ↓reduceIte, List.forIn_cons, List.forIn_nil,
    bind, Except.bind, Pure.pure, Except.pure]
  cbv

private theorem instantiatePolyFunction?_key1 :
    instantiatePolyFunction? X86_64 polyTraitBundle polyTraitBundle.functions[1] polyTraitKey1 polyTraitInitSt =
      .ok (dtCallMethodU32MonoFn, polyTraitInitSt) := by
  have hpf1 : polyTraitBundle.functions[1] = {
      id := 1
      name := "call_method"
      safety := .Safe
      numTypeVars := 1
      numConstVars := 0
      numTraitClauses := 1
      locals := [(0, 1), (1, 2)]
      args := [1]
      ret := 0
      callingConvention := .Rust
      implicitWrites := false
      blocks := [
        (0, {
          statements := []
          terminator := .Call (.Trait 0 0 [] [] []) .Rust [.ByValue (.Load (.Local 1))] (.Local 0) (some 1) none
          kind := .Regular
        }),
        (1, {
          statements := []
          terminator := .Call (.Trait 0 0 [] [] []) .Rust [.ByValue (.Load (.Local 1))] (.Local 0) (some 2) none
          kind := .Regular
        }),
        (2, {
          statements := []
          terminator := .Return
          kind := .Regular
        })
      ]
      start := 0
    } := rfl
  rw [hpf1]
  unfold instantiatePolyFunction?
  dsimp only [polyTraitKey1]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.forIn_cons, List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure]
  rw [resolvePoly?_polyTraitBundle_u32, resolvePoly?_polyTraitBundle_ref_tv0]
  have hpo1 : (dtU32Resolved.poTree != PointeeOnlyTree.plain) = false := rfl
  have hpo_pl : (PointeeOnlyTree.plain != PointeeOnlyTree.plain) = false := rfl
  have hcik : (ConstInitKind.None == ConstInitKind.ConstOrPromoted) = false := rfl
  have hcn : (ConstInitKind.None != ConstInitKind.None) = false := rfl
  simp only [hpo1, hpo_pl, hcik, hcn, Bool.false_and, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, lowerTerm?, lowerArgsAndRet?, lowerArg?,
    lowerPlace?, lowerPlaceCore?]
  simp only [List.forIn_cons, List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure,
    resolveCalleeFull?_polyTrait_trait0]
  cbv

private theorem instantiatePolyFunction?_key0 :
    instantiatePolyFunction? X86_64 polyTraitBundle polyTraitBundle.functions[0] polyTraitKey0 polyTraitInitSt =
      .ok (dtImplGetU32MonoFn, polyTraitInitSt) := by
  rfl

/-- Concrete `MonoBundleSoundSpec` witnessing that `polyTraitProg` and `polyTraitTbl`
    faithfully monomorphize `polyTraitBundle`. -/
theorem polyTraitSoundSpec :
    MonoBundleSoundSpec X86_64 polyTraitBundle polyTraitProg polyTraitTbl 3 ⟨mkName 0⟩ where
  hstart := rfl
  hmain_assigned := rfl
  hstart_fn := rfl
  hfns_defined key fnName hkey := by
    dsimp [polyTraitTbl] at hkey
    split at hkey
    · cases hkey; exact ⟨dtPolyMainMonoFn, rfl⟩
    · split at hkey
      · cases hkey; exact ⟨dtCallMethodU32MonoFn, rfl⟩
      · split at hkey
        · cases hkey; exact ⟨dtImplGetU32MonoFn, rfl⟩
        · cases hkey
  hfun_inst key fname _ _ _ hKeyCyc hKeyNorm hkey := by
    dsimp [polyTraitTbl] at hkey
    split at hkey
    · rename_i heq
      have hkeq := polyTraitKey_eq_of_beq hKeyCyc polyTraitKey3_noCycle hKeyNorm polyTraitKey3_dynNorm heq
      subst key; cases hkey
      refine ⟨polyTraitBundle.functions[3], dtPolyMainMonoFn, rfl, rfl, ?_⟩
      refine .standard rfl rfl rfl ?_
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro lid pty hmem
        change (lid, pty) ∈ [(0, 7), (1, 1), (2, 4), (3, 1)] at hmem
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
        rcases hmem with h | h | h | h
        · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_unit _, rfl⟩
        · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_u32 _, rfl⟩
        · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_u32_ref _, rfl⟩
        · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_u32 _, rfl⟩
      · intro bid pbb hmem
        cases hmem with
        | head =>
          refine ⟨_, rfl, ⟨StmtListInst.of_listRel ?_, ?_, rfl⟩⟩
          · refine .cons (.storageLive 1) (.cons (.assign _ _ _ _ (.local 1)
              (.constant _ _ _ _
                (by unfold MiniRust.Poly.resolvePolyTy?; rw [resolvePoly?_polyTraitBundle_u32]; rfl)
                (.inl ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩)
                (.intPlain 42 dtU32Int dtU32Ty (by intro _ _ h; cases h))))
              (.cons (.storageLive 2) (.cons (.assign _ _ _ _ (.local 2)
                (.addrOf _ _ _ _ (.local 1)
                  (by unfold MiniRust.Poly.resolvePolyTy?; rw [resolvePoly?_polyTraitBundle_u32_ref]; rfl)))
              (.cons (.storageLive 3) .nil))))
          · refine .call _ .Rust _ _ (some 1) none ⟨mkName 1⟩ _ _ ?_ ?_ (.local 3)
            · refine .mono _ { funId := 1, env := { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] } }
                ⟨mkName 1⟩ dtCallMethodU32MonoFn ?_ (by cbv) rfl
              unfold resolveCalleeFull?
              dsimp only [polyTraitKey3, bind, Except.bind, resolveConstsAndTraits, List.mapM, List.mapM.loop,
                List.forIn_nil, Pure.pure, Except.pure]
              rw [resolvePoly?_polyTraitBundle_u32 _ true]
              dsimp only [List.reverse]
              rw [resolveTraitRef?_polyTraitBundle_step _ 1 62]
              unfold MiniRust.Poly.resolveTraitRef?; rw [getTraitRefDef?_1]
              dsimp only [bind, Except.bind, List.forIn_nil, Pure.pure, Except.pure]
              rfl
            · exact .cons (.byValue _ _ (.load _ _ (.local 2))) .nil
        | tail _ hmem =>
          cases hmem with
          | head =>
            refine ⟨_, rfl, ⟨StmtListInst.of_listRel ?_, .«return», rfl⟩⟩
            exact .cons (.storageDead 3) (.cons (.storageDead 2) (.cons (.storageDead 1)
              (.cons (.assign _ _ _ _ (.local 0) (.tuple [] 7 [] MiniRust.Poly.unitTy
                (by unfold MiniRust.Poly.resolvePolyTy?; rw [resolvePoly?_polyTraitBundle_unit]; rfl)
                .nil)) .nil)))
          | tail _ hmem => cases hmem
    · split at hkey
      · rename_i heq
        have hkeq := polyTraitKey_eq_of_beq hKeyCyc polyTraitKey1_noCycle hKeyNorm polyTraitKey1_dynNorm heq
        subst key; cases hkey
        refine ⟨polyTraitBundle.functions[1], dtCallMethodU32MonoFn, rfl, rfl, ?_⟩
        refine .standard rfl rfl rfl ?_
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro lid pty hmem
          change (lid, pty) ∈ [(0, 1), (1, 2)] at hmem
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
          rcases hmem with h | h
          · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_u32 _, rfl⟩
          · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_ref_tv0, rfl⟩
        · intro bid pbb hmem
          cases hmem with
          | head =>
            refine ⟨_, rfl, ⟨.nil, ?_, rfl⟩⟩
            refine .call _ .Rust _ _ (some 1) none ⟨mkName 2⟩ _ _ ?_ ?_ (.local 0)
            · exact .mono _ _ ⟨mkName 2⟩ dtImplGetU32MonoFn resolveCalleeFull?_polyTrait_trait0 rfl rfl
            · exact .cons (.byValue _ _ (.load _ _ (.local 1))) .nil
          | tail _ hmem =>
            cases hmem with
            | head =>
              refine ⟨_, rfl, ⟨.nil, ?_, rfl⟩⟩
              refine .call _ .Rust _ _ (some 2) none ⟨mkName 2⟩ _ _ ?_ ?_ (.local 0)
              · exact .mono _ _ ⟨mkName 2⟩ dtImplGetU32MonoFn resolveCalleeFull?_polyTrait_trait0 rfl rfl
              · exact .cons (.byValue _ _ (.load _ _ (.local 1))) .nil
            | tail _ hmem =>
              cases hmem with
              | head => exact ⟨_, rfl, ⟨.nil, .«return», rfl⟩⟩
              | tail _ hmem => cases hmem
      · split at hkey
        · rename_i heq
          have hkeq := polyTraitKey_eq_of_beq hKeyCyc polyTraitKey0_noCycle hKeyNorm polyTraitKey0_dynNorm heq
          subst key; cases hkey
          refine ⟨polyTraitBundle.functions[0], dtImplGetU32MonoFn, rfl, rfl, ?_⟩
          refine .standard rfl rfl rfl ?_
          refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
          · intro lid pty hmem
            change (lid, pty) ∈ [(0, 1), (1, 4)] at hmem
            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
            rcases hmem with h | h
            · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_u32 _, rfl⟩
            · cases h; exact ⟨_, resolvePoly?_polyTraitBundle_u32_ref _, rfl⟩
          · intro bid pbb hmem
            cases hmem with
            | head =>
              refine ⟨_, rfl, ⟨StmtListInst.of_listRel ?_, .«return», rfl⟩⟩
              exact .cons (.assign _ _ _ _ (.local 0) (.load _ _ (.deref _ _ _ _
                (.load _ _ (.local 1))
                (by unfold MiniRust.Poly.resolvePolyTy?; rw [resolvePoly?_polyTraitBundle_u32]; rfl)))) .nil
            | tail _ hmem => cases hmem
        · cases hkey
  hfun_inst_raw key fname hKeyCyc hKeyNorm hkey := by
    dsimp [polyTraitTbl] at hkey
    split at hkey
    · rename_i heq
      have hkeq := polyTraitKey_eq_of_beq hKeyCyc polyTraitKey3_noCycle hKeyNorm polyTraitKey3_dynNorm heq
      subst key; cases hkey
      refine ⟨polyTraitBundle.functions[3], dtPolyMainMonoFn, polyTraitInitSt, polyTraitInitSt,
        rfl, rfl, polyTraitInitSt_wf, ⟨Nat.le_refl _, fun _ h => by cases h⟩,
        MonoState.Sub.refl _, ⟨by decide, by decide, by decide⟩, polyTraitInitSt_embedded,
        instantiatePolyFunction?_key3⟩
    · split at hkey
      · rename_i heq
        have hkeq := polyTraitKey_eq_of_beq hKeyCyc polyTraitKey1_noCycle hKeyNorm polyTraitKey1_dynNorm heq
        subst key; cases hkey
        refine ⟨polyTraitBundle.functions[1], dtCallMethodU32MonoFn, polyTraitInitSt, polyTraitInitSt,
          rfl, rfl, polyTraitInitSt_wf, ⟨Nat.le_refl _, fun _ h => by cases h⟩,
          MonoState.Sub.refl _, ⟨by decide, by decide, by decide⟩, polyTraitInitSt_embedded,
          instantiatePolyFunction?_key1⟩
      · split at hkey
        · rename_i heq
          have hkeq := polyTraitKey_eq_of_beq hKeyCyc polyTraitKey0_noCycle hKeyNorm polyTraitKey0_dynNorm heq
          subst key; cases hkey
          refine ⟨polyTraitBundle.functions[0], dtImplGetU32MonoFn, polyTraitInitSt, polyTraitInitSt,
            rfl, rfl, polyTraitInitSt_wf, ⟨Nat.le_refl _, fun _ h => by cases h⟩,
            MonoState.Sub.refl _, ⟨by decide, by decide, by decide⟩, polyTraitInitSt_embedded,
            instantiatePolyFunction?_key0⟩
        · cases hkey
  htraits := rfl
  hglobals_used _ _ h := by simp [polyTraitTbl] at h
  hglobals_reloc_closed _ _ _ _ h := by simp [polyTraitTbl] at h
  hvtables_assigned _ _ h := by simp [polyTraitTbl] at h
  hvtables_synth _ _ _ h := by simp [polyTraitTbl] at h
  hvtables_builtin _ _ _ _ h := by simp [polyTraitTbl] at h

/-- **Associated-type coherence from `TraitClauseSpec`**:
    for ANY `tr0 : TraitClauseSpec` resolving to `impl_MyTrait_u32` (`.Impl 0 [] [] []`)
    and carrying a semantic witness `tr0.assocSem 0 = some assocI`, `TraitClauseSpec.assocSem_coherent`
    guarantees `assocI.resolvedTy.ty = dtU32Resolved.ty ∧ assocI.resolvedTy.pointee = dtU32Resolved.pointee`. -/
theorem traitClause_assoc_u32_coherent {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} (hpc : pc.bundle = polyTraitBundle)
    (tr0 : TraitClauseSpec X86_64 GF pc) (assocI : SemTyInterp X86_64 GF pc)
    (href : tr0.resolvedRef = .Impl 0 [] [] [])
    (hassoc : tr0.assocSem 0 = some assocI) :
    assocI.resolvedTy.ty = dtU32Resolved.ty ∧
      assocI.resolvedTy.pointee = dtU32Resolved.pointee := by
  exact (tr0.assocSem_coherent 0 assocI hassoc).2.2 0 [] [] [] _ 1 false 64 true true dtU32Resolved
    (by decide) href (by rw [hpc]; exact findTraitImpl?_0) (by rfl)
    (by rw [hpc]; exact resolvePoly?_polyTraitBundle_u32 _)

/-- Polymorphic specification for `impl_get_u32(x: &u32) -> u32` (`funId = 0`),
    returning the borrowed half-ownership `live_place_pts X86_64 pc.env ⟨p, true⟩ (.own (1 : Qp).half) (.Int n) dtU32Ty`
    in `Post` alongside `PostGuard γt p n`. -/
noncomputable def implGetU32PolySpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (PostGuard : LLBCThreadId → MrPtr → Int → IProp GF := fun _ _ _ => iprop(emp)) :
    PolyFnSpec X86_64 GF pc sem where
  validInst κ := κ.tyArgs = [] ∧ κ.constArgs = [] ∧ κ.traitArgs = []
  spec _ _ := {
    Pre := fun γt args =>
      match args with
      | [(mv, ty)] =>
        iprop(∃ (p : MrPtr) (n : Int),
          ⌜mv = .Ptr p ∧ ty = .Ptr dtU32RefPtrTy ∧ p.metadata = none ∧
            SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            dtU32Int.canRepresent n = true⌝ ∗
          live_place_pts X86_64 pc.env ⟨p, true⟩ (.own (1 : Qp).half) (.Int n) dtU32Ty ∗
          live_place_inbounds X86_64 ⟨p, true⟩ (Size.fromBytesConst 4) ∗
          PostGuard γt p n)
      | _ => iprop(⌜False⌝)
    Post := fun γt rv =>
      iprop(∃ (p : MrPtr) (n : Int),
        ⌜rv = .Int n ∧ dtU32Int.canRepresent n = true⌝ ∗
        live_place_pts X86_64 pc.env ⟨p, true⟩ (.own (1 : Qp).half) (.Int n) dtU32Ty ∗
        PostGuard γt p n)
  }

/-- Polymorphic specification for `call_method<T: MyTrait>(x: &T) -> u32` (`funId = 1`),
    expressed over the polymorphic `SemTyInterp` `I0` (with empty unshare mask and zero
    share/unshare steps) and `TraitClauseSpec` `tr0` (`tr0.assocSem 0 = some assocI`),
    and returning the shared borrow `shrValPlace κ γt 1 ⟨p, true⟩ 0 v` in `Post`. -/
noncomputable def callMethodPolySpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (PostGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → MrPtr → LLBCVal → IProp GF :=
      fun _ _ _ _ => iprop(emp)) :
    PolyFnSpec X86_64 GF pc sem where
  validInst κ :=
    ∃ (I0 : SemTyInterp X86_64 GF pc) (tr0 : TraitClauseSpec X86_64 GF pc)
      (assocI : SemTyInterp X86_64 GF pc),
      κ.tyArgs = [I0] ∧ κ.constArgs = [] ∧ κ.traitArgs = [tr0] ∧
      tr0.assocSem 0 = some assocI ∧
      (∀ v, I0.unshareMask v = ∅) ∧
      (∀ v, I0.unshareSteps v = 0) ∧
      (∀ v, I0.shareSteps v = 0)
  spec κ _ := {
    Pre := fun γt args =>
      match args, κ.tyArgs with
      | [(mv, ty)], [I0] =>
        iprop(∃ (p : MrPtr) (v : LLBCVal) (sz : Size) (al : Align),
          ⌜mv = .Ptr p ∧ ty = .Ptr (.Ref .Immutable I0.resolvedTy.pointee) ∧
            p.metadata = none ∧
            SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            I0.resolvedTy.pointee.layout = .Sized sz al ∧
            v.isDeepFreezeVal = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
            v.hasOuterLoan = false ∧ v.hasNoOuterUnsafeCell = true⌝ ∗
          shrValPlace κ γt 1 ⟨p, true⟩ 0 v ∗
          live_place_inbounds X86_64 ⟨p, true⟩ sz ∗
          PostGuard κ γt p v)
      | _, _ => iprop(⌜False⌝)
    Post := fun γt rv =>
      iprop(∃ (n : Int) (p : MrPtr) (v : LLBCVal),
        ⌜rv = .Int n ∧ dtU32Int.canRepresent n = true⌝ ∗
        shrValPlace κ γt 1 ⟨p, true⟩ 0 v ∗
        PostGuard κ γt p v)
  }

/-- Polymorphic spec table for `polyTraitBundle`: maps `0 ↦ impl_get_u32` and `1 ↦ call_method`. -/
noncomputable def polyTraitSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (ImplGuard : LLBCThreadId → MrPtr → Int → IProp GF := fun _ _ _ => iprop(emp))
    (CallGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → MrPtr → LLBCVal → IProp GF :=
      fun _ _ _ _ => iprop(emp)) :
    PolySpecTable X86_64 GF pc sem
  | 0 => some (implGetU32PolySpec pc sem ImplGuard)
  | 1 => some (callMethodPolySpec pc sem CallGuard)
  | _ => none

private theorem perm_cons_extract_middle {α : Type _} {xs ys : List α} {x : α}
    (hperm : List.Perm xs (x :: ys)) :
    ∃ pref suff, xs = pref ++ x :: suff ∧ List.Perm (pref ++ suff) ys := by
  have hmem : x ∈ xs := hperm.symm.subset (List.mem_cons_self ..)
  rcases List.append_of_mem hmem with ⟨pref, suff, rfl⟩
  refine ⟨pref, suff, rfl, ?_⟩
  exact (List.perm_cons x).mp (List.perm_middle.symm.trans hperm)

private theorem mapEntriesUnique_of_nodup {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {entries : List (K × V)} (hnodup : (entries.map Prod.fst).Nodup) :
    mapEntriesUnique entries = true := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [mapEntriesUnique, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun p hp => ?_, ih hnodup.2⟩
    simp only [bne_iff_ne, ne_eq]
    intro hcmp
    exact hnodup.1 (by
      rw [Std.LawfulEqOrd.eq_of_compare hcmp]
      exact List.mem_map_of_mem (f := Prod.fst) hp)

private theorem specMap_get_of_perm_nodup {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {entries ys : List (K × V)} (hperm : List.Perm entries ys)
    (hnodup : (ys.map Prod.fst).Nodup) {k : K} {v : V} (hmem : (k, v) ∈ ys) :
    (SpecMap.mk entries).get k = some v :=
  specMap_get_of_mem_unique (mapEntriesUnique_of_nodup ((hperm.map Prod.fst).nodup_iff.mpr hnodup))
    (hperm.symm.subset hmem)

private theorem live_frame_args_pts_to_local_slot_res {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (MrValue × MiniRust.Ty))
    (hlen1 : arg_locs.length = args.length)
    (hlen2 : arg_ptrs.length = args.length) :
    live_frame_args_pts T env frame arg_locs arg_ptrs args ⊢@{IProp GF}
      listSep (live_local_slot_res T env frame.func) (arg_locs.zip arg_ptrs) := by
  induction arg_locs generalizing arg_ptrs args with
  | nil =>
    cases arg_ptrs with
    | nil =>
      cases args with
      | nil => simp [live_frame_args_pts, listSep]
      | cons => simp at hlen1
    | cons =>
      cases args with
      | nil => simp at hlen2
      | cons => simp at hlen1
  | cons loc locs ih =>
    cases arg_ptrs with
    | nil => cases args <;> simp at hlen1 hlen2
    | cons ptr ptrs =>
      cases args with
      | nil => simp at hlen1
      | cons arg rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
        simp only [live_frame_args_pts, List.zip_cons_cons, listSep]
        iintro ⟨Hhead, Htail⟩
        isplitl [Hhead]
        · iapply (live_frame_arg_pts_to_live_local_slot_res env frame (loc, ptr, arg)) $$ Hhead
        · iapply (ih ptrs rest hlen1 hlen2); unfold live_frame_args_pts; iexact Htail

/-- Shared helper closing a `.Return` block of a `u32`-returning function in `LCfgWP`. -/
theorem dt_return_u32_live {hlc : HasLC} {GF : BundledGFunctors}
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
    (args : SpecList (MrValue × MiniRust.Ty)) (n : Int)
    (hblk : callee_fr.func.blocks.get callee_fr.next_block = some blk)
    (hstmts : (callee_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : callee_fr.func.locals.get callee_fr.func.ret = some dtU32Ty)
    (hperm : List.Perm callee_fr.locals.entries ((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip arg_ptrs))
    (hnodup : (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip arg_ptrs).map Prod.fst).Nodup)
    (hlen1 : callee_fr.func.args.length = args.length)
    (hlen2 : arg_ptrs.length = args.length)
    (hcan : dtU32Int.canRepresent n = true)
    (hret_id : AllocId) (hret_sz : Size) (hret_al : Align)
    (hret_prov : ret_ptr.provenance = some (hret_id, ()))
    (hret_lay : dtU32Ty.layout? X86_64 = some (.Sized hret_sz hret_al)) :
    stackSlotTok X86_64 hret_id .Stack ret_ptr.addr hret_sz hret_al ∗
      live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int n) dtU32Ty ∗
      live_frame_args_pts X86_64 pc.env callee_fr callee_fr.func.args arg_ptrs args ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) dtU32Ty ∗
      (∀ caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (.Int n) dtU32Ty -∗
        threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨pref, suff, hentries, hrest_perm⟩ := perm_cons_extract_middle hperm
  have hloc : callee_fr.locals.get callee_fr.func.ret = some ret_ptr :=
    specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_self ..)
  have hwf : dtU32Ty.Wf X86_64 pc.env.prog := dtU32Ty_wf pc.env.prog
  have hno_u32 : dtU32Ty.hasNoSafePtrs = true := by
    unfold dtU32Ty Ty.hasNoSafePtrs; rfl
  have hderef : (emp : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int n) dtU32Ty).run) @>
      langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _
    iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid
      pc.env (.Int n) dtU32Ty hno_u32)
    unfold val_valid dtU32Ty
    ipureintro; exact hcan
  iintro ⟨Hret_tok, Hret_pts, Hargs, Hdst, Hcont⟩
  iapply (lcfg_return_live polyTrait_widePtrWf κ γt γf TermPost tid exits
    caller_fr callee_fr callers up blk nb ub caller_ret_ptr ret_ptr dtU32Ty (.Int n)
    pref suff (iprop(emp)) hblk hstmts hterm hpop hret hloc hentries hwf hderef)
  isplitr; · itrivial
  isplitl [Hret_tok]
  · iexists hret_id, hret_sz, hret_al
    isplitr; · ipureintro; exact ⟨hret_prov, hret_lay⟩
    iexact Hret_tok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hargs]
  · iapply (listSep_perm (live_local_slot_res X86_64 pc.env callee_fr.func) hrest_perm.symm)
    iapply (live_frame_args_pts_to_local_slot_res pc.env callee_fr callee_fr.func.args arg_ptrs args
      hlen1 hlen2) $$ Hargs
  isplitl [Hdst]; · iexact Hdst
  iintro _ Hpool' Hdst'
  iapply Hcont $$ [] Hpool' Hdst'
  · ipureintro
    exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb

private theorem monoEnv_empty_of_beq {env : MonoEnv}
    (h : (env == { tyArgs := [], constArgs := [], traitArgs := [] }) = true) :
    env = { tyArgs := [], constArgs := [], traitArgs := [] } := by
  rcases env with ⟨tys, cs, trs⟩
  cases tys with
  | cons => cases h
  | nil =>
    cases cs with
    | cons => cases h
    | nil =>
      cases trs with
      | cons => cases h
      | nil => rfl

private theorem monoEnv_u32_impl0_of_beq {env : MonoEnv}
    (h : (env == { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] }) = true) :
    (∃ r0, env.tyArgs = [r0] ∧ r0.ty = dtU32Resolved.ty ∧
        r0.pointee = dtU32Resolved.pointee ∧ r0.isPointeeOnly = false) ∧
      env.constArgs = [] ∧ env.traitArgs = [.Impl 0 [] [] []] := by
  rcases env with ⟨tys, cs, trs⟩
  cases tys with
  | nil => cases h
  | cons r0 tys' =>
    cases tys' with
    | cons head tail =>
      have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && false) &&
          (cs == []) && ResolvedTraitRef.beqListExact trs [.Impl 0 [] [] []]) = true := h
      simp at hbot
    | nil =>
      cases cs with
      | cons hd tl =>
        have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && true) &&
            false && ResolvedTraitRef.beqListExact trs [.Impl 0 [] [] []]) = true := h
        simp at hbot
      | nil =>
        cases trs with
        | nil =>
          have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && true) && true && false) = true := h
          simp at hbot
        | cons t0 trs' =>
          cases trs' with
          | cons hd tl =>
            have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && true) && true &&
                (ResolvedTraitRef.beqExact t0 (.Impl 0 [] [] []) && false)) = true := h
            simp at hbot
          | nil =>
            cases t0 with
            | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
              have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && true) && true &&
                  (false && true)) = true := h
              simp at hbot
            | Impl id0 ts0 cs0 trs0 =>
              cases ts0 with
              | cons hd tl =>
                have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && true) && true &&
                    ((((id0 == 0 && false) && (cs0 == [])) &&
                      ResolvedTraitRef.beqListExact trs0 []) && true)) = true := h
                simp at hbot
              | nil =>
                cases cs0 with
                | cons hd tl =>
                  have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && true) && true &&
                      ((((id0 == 0 && true) && false) &&
                        ResolvedTraitRef.beqListExact trs0 []) && true)) = true := h
                  simp at hbot
                | nil =>
                  cases trs0 with
                  | cons hd tl =>
                    have hbot : ((ResolvedTy.beqExact r0 dtU32Resolved && true) && true &&
                        ((((id0 == 0 && true) && true) && false) && true)) = true := h
                    simp at hbot
                  | nil =>
                    have hok : (ResolvedTy.beqExact r0 dtU32Resolved && (id0 == 0)) = true := by
                      have h' : ((ResolvedTy.beqExact r0 dtU32Resolved && true) && true &&
                          ((((id0 == 0 && true) && true) && true) && true)) = true := h
                      simpa [Bool.and_true] using h'
                    simp only [Bool.and_eq_true, beq_iff_eq] at hok
                    rcases hok with ⟨hr0, rfl⟩
                    simp only [ResolvedTy.beqExact, Bool.and_eq_true, beq_iff_eq] at hr0
                    rcases hr0 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr_ty, hr_pt⟩, hr_po⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                    exact ⟨⟨r0, rfl, hr_ty, hr_pt, hr_po⟩, rfl, rfl⟩

private theorem polyTraitTbl_fnOfKey_inv {funId : Nat} {env : MonoEnv} {fnName : FnName}
    (h : polyTraitTbl.fnOfKey { funId, env } = some fnName) :
    (funId = 3 ∧ env = { tyArgs := [], constArgs := [], traitArgs := [] } ∧ fnName = ⟨mkName 0⟩) ∨
    (funId = 1 ∧ (∃ r0, env.tyArgs = [r0] ∧ r0.ty = dtU32Resolved.ty ∧
        r0.pointee = dtU32Resolved.pointee ∧ r0.isPointeeOnly = false) ∧
      env.constArgs = [] ∧ env.traitArgs = [.Impl 0 [] [] []] ∧ fnName = ⟨mkName 1⟩) ∨
    (funId = 0 ∧ env = { tyArgs := [], constArgs := [], traitArgs := [] } ∧ fnName = ⟨mkName 2⟩) := by
  dsimp [polyTraitTbl] at h
  split at h
  · rename_i h3
    cases h
    change (funId == 3 && (env == { tyArgs := [], constArgs := [], traitArgs := [] }) &&
      (false == false) && (([] : List Nat) == []) && (([] : List Nat) == [])) = true at h3
    simp only [Bool.and_eq_true] at h3
    have hfid : funId = 3 := by simpa [beq_iff_eq] using h3.1.1.1.1
    have henv : env = { tyArgs := [], constArgs := [], traitArgs := [] } :=
      monoEnv_empty_of_beq h3.1.1.1.2
    exact Or.inl ⟨hfid, henv, rfl⟩
  · split at h
    · rename_i h1
      cases h
      change (funId == 1 &&
        (env == { tyArgs := [dtU32Resolved], constArgs := [], traitArgs := [.Impl 0 [] [] []] }) &&
        (false == false) && (([] : List Nat) == []) && (([] : List Nat) == [])) = true at h1
      simp only [Bool.and_eq_true] at h1
      have hfid : funId = 1 := by simpa [beq_iff_eq] using h1.1.1.1.1
      have henv := monoEnv_u32_impl0_of_beq h1.1.1.1.2
      exact Or.inr (Or.inl ⟨hfid, henv.1, henv.2.1, henv.2.2, rfl⟩)
    · split at h
      · rename_i h0
        cases h
        change (funId == 0 && (env == { tyArgs := [], constArgs := [], traitArgs := [] }) &&
          (false == false) && (([] : List Nat) == []) && (([] : List Nat) == [])) = true at h0
        simp only [Bool.and_eq_true] at h0
        have hfid : funId = 0 := by simpa [beq_iff_eq] using h0.1.1.1.1
        have henv : env = { tyArgs := [], constArgs := [], traitArgs := [] } :=
          monoEnv_empty_of_beq h0.1.1.1.2
        exact Or.inr (Or.inr ⟨hfid, henv, rfl⟩)
      · cases h

private theorem val_valid_dtU32Ty_elim {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (mv : MrValue) :
    val_valid T env mv dtU32Ty ⊢@{IProp GF}
      ∃ n : Int, ⌜mv = .Int n ∧ dtU32Int.canRepresent n = true⌝ := by
  cases mv with
  | Int n =>
    dsimp only [dtU32Ty]
    iintro Hv
    iunfold val_valid at Hv
    icases Hv with %hcan
    iexists n
    ipureintro; exact ⟨rfl, hcan⟩
  | Bool _ | Ptr _ | Tuple _ | Variant _ _ | Union _ =>
    dsimp only [dtU32Ty]
    iintro Hv
    iunfold val_valid at Hv
    iexfalso; iexact Hv

private theorem dt_live_place_pts_u32_extract {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue) :
    live_place_pts T env p dq mv dtU32Ty ⊢@{IProp GF}
      ∃ n : Int, ⌜mv = .Int n ∧ dtU32Int.canRepresent n = true⌝ ∗
        live_place_pts T env p dq (.Int n) dtU32Ty := by
  iintro Hpts
  icases live_place_pts_extract_valid env p dq mv dtU32Ty $$ Hpts with ⟨Hpts', Hv⟩
  icases val_valid_dtU32Ty_elim env mv $$ Hv with ⟨%n, %⟨rfl, hcan⟩⟩
  iexists n
  isplitr; · ipureintro; exact ⟨rfl, hcan⟩
  iexact Hpts'

private theorem mk_localPlace {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {frame : StackFrame (BasicMem T)} {x : Nat} {id : AllocId} {ba : Int}
    {ty : MiniRust.Ty} {sz : Size} {al : Align}
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hget : frame.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }) :
    alloc_info (T := T) id .Stack ba sz al ⊢@{IProp GF} localPlace T frame x id ba ty sz al := by
  iintro #Hinfo
  unfold localPlace
  isplitr; · ipureintro; exact ⟨hfty, hget⟩
  iexact Hinfo

private theorem iwp_checkValueDeref_u32_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPtr) (q : Qp) (n : Int)
    (hmdata : p.metadata = none) :
    iprop(live_place_pts X86_64 env ⟨p, true⟩ (.own q) (.Int n) dtU32Ty ∗
        live_place_inbounds X86_64 ⟨p, true⟩ dtSz4) ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr p) (.Ptr dtU32RefPtrTy)).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun _ => iprop(live_place_pts X86_64 env ⟨p, true⟩ (.own q) (.Int n) dtU32Ty ∗
          live_place_inbounds X86_64 ⟨p, true⟩ dtSz4) }} := by
  have hsp : dtU32RefPtrTy.safePointee = some dtU32RefPointee := rfl
  have hsz : env.computeSize dtU32RefPointee.layout p.metadata = .ret dtSz4 := by rw [hmdata]; rfl
  iintro ⟨Hp, #Hinb⟩
  ihave Hw := iwp_checkValueDerefLang_ptr_live (threadWP env TermPost) NoErrPost tid env
    ⟨p, true⟩ (.own q) (.Int n) dtU32Ty dtU32RefPtrTy dtU32RefPointee dtSz4 dtAl4
    hsp hsz dtU32Ty_layout $$ [Hp Hinb]
  · isplitl [Hp]; · iexact Hp
    iexact Hinb
  iapply wpi_wand $$ Hw
  iintro %_ Hp'
  isplitl [Hp']; · iexact Hp'
  iexact Hinb

private theorem dt_eval_load_ref_u32_arg {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (x : Nat) (arg_id : AllocId) (arg_ba : Int) (arg_sz : Size) (arg_al : Align)
    (p : MrPtr) (q : Qp) (n : Int)
    (hcur : self.curFrame = .ret fr)
    (hmdata : p.metadata = none) :
    localPlace X86_64 fr x arg_id arg_ba (.Ptr dtU32RefPtrTy) arg_sz arg_al -∗
      live_place_pts X86_64 pc.env (stackPlace arg_id arg_ba) (.own 1) (.Ptr p) (.Ptr dtU32RefPtrTy) -∗
      live_place_pts X86_64 pc.env ⟨p, true⟩ (.own q) (.Int n) dtU32Ty -∗
      live_place_inbounds X86_64 ⟨p, true⟩ dtSz4 -∗
      LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self
        [.ByValue (.Load (.Local ⟨mkName x⟩))]
        (fun evalArgs => iprop(⌜evalArgs = [(.Ptr p, .Ptr dtU32RefPtrTy)]⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace arg_id arg_ba) (.own 1) (.Ptr p) (.Ptr dtU32RefPtrTy) ∗
          live_place_pts X86_64 pc.env ⟨p, true⟩ (.own q) (.Int n) dtU32Ty)) := by
  iintro #Hlocal Harg_pts Hp_pts #Hinb
  iapply (LArgListWP_cons κ γt γf (threadWP pc.env TermPost) tid self
    (.ByValue (.Load (.Local ⟨mkName x⟩))) [] _ _ BI.entails_refl)
  iapply (larg_byValue κ γt γf (threadWP pc.env TermPost) NoErrPost tid)
  have hderef := iwp_checkValueDeref_u32_live TermPost tid pc.env p q n hmdata
  have hwf_ref := dtU32RefPtrTy_wf pc.env.prog
  ihave Hld := lval_load_local_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
    self fr x arg_id arg_ba (.Ptr dtU32RefPtrTy) arg_sz arg_al (.own 1) (.Ptr p)
    (iprop(live_place_pts X86_64 pc.env ⟨p, true⟩ (.own q) (.Int n) dtU32Ty ∗
      live_place_inbounds X86_64 ⟨p, true⟩ dtSz4)) hcur hwf_ref hderef
    $$ Hlocal Harg_pts [Hp_pts]
  · isplitl [Hp_pts]; · iexact Hp_pts
    iexact Hinb
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hld
  iintro %mv %mty ⟨⟨%rmv, %rmty⟩, Harg_pts', Hp_pts', _⟩
  subst rmv rmty
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [Harg_pts' Hp_pts'] []
  rotate_left
  · iapply (LArgListWP_nil κ γt γf (threadWP pc.env TermPost) tid self)
    itrivial
  · iintro %mvs %hmvs
    subst hmvs
    isplitr; · ipureintro; rfl
    iframe Harg_pts' Hp_pts'

private theorem cfg_region_wp_of_LCfgWP {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (th : Thread (BasicMem T)) :
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      LCfgWP κ γt γf TermPost tid F exits th -∗
      cfg_region_wp pc.env TermPost tid
        (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th')) th := by
  iintro Hframe Hpool Hwp
  iapply (LCfgWP_elim κ γt γf TermPost tid) $$ Hwp Hframe Hpool

/-- **Part 1 Core Verification**: verifies both `impl_get_u32` and the `u32`-instantiated
    `polyTraitTbl` entry for `call_method<T: MyTrait>` (for ANY `κ` matching `polyTraitTbl`'s
    `u32` `MonoEnv` entry and satisfying `callMethodPolySpec.validInst κ`) through the
    polymorphic `PolyFnSpec` / `shrValPlace` interface via `LAllPolyAndUnsafeSpecs_loeb_split`,
    `lcfg_call_poly_trait_static_uninit`, and `lcfg_call_poly_trait_static_live`. -/
theorem traitPolySpecs_verified {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (TermPost : TerminationInfo → IProp GF)
    (hpc_bundle : pc.bundle = polyTraitBundle)
    (hpc_prog : pc.env.prog = polyTraitProg)
    (hfn_dom : ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env ⟨mkName 2⟩ fnPtr)
    (p₀ : MrPtr)
    (CallGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → MrPtr → LLBCVal → IProp GF :=
      fun _ _ _ _ => iprop(emp)) :
    ⊢@{IProp GF}
      LAllPolyAndUnsafeSpecs pc sem polyTraitTbl TermPost
        (polyTraitSpecs pc sem
          (fun _ p _ => iprop(⌜p = p₀⌝))
          (fun κ γt p v => iprop(⌜p = p₀⌝ ∗ CallGuard κ γt p v)))
        (fun _ => none) := by
  obtain ⟨fnPtr2, hfn_dom2⟩ := hfn_dom
  iapply (LAllPolyAndUnsafeSpecs_loeb_split pc sem polyTraitTbl TermPost
    (polyTraitSpecs pc sem
      (fun _ p _ => iprop(⌜p = p₀⌝))
      (fun κ γt p v => iprop(⌜p = p₀⌝ ∗ CallGuard κ γt p v)))
    (fun _ => none))
  imodintro
  iintro #Hlater
  isplit
  · iintro %funId %pspec %κ %hval %fnName %func %⟨hps, hkey, hfn⟩
    have hkey' := polyTraitTbl_fnOfKey_inv hkey
    rcases hfun : funId with _ | _ | funId''
    · -- Case `funId = 0`: `impl_get_u32`
      subst funId
      simp only [polyTraitSpecs] at hps; cases hps
      rcases hkey' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · cases h
      have hfn_eq : func = dtImplGetU32MonoFn := by
        have h' : polyTraitProg.functions.get ⟨mkName 2⟩ = some func := by rw [← hpc_prog]; exact hfn
        cases h'; rfl
      subst hfn_eq
      iapply (lfn_wp_of_LCfgWP κ TermPost dtImplGetU32MonoFn _ ?_)
      intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
      cases args with
      | nil =>
        dsimp only [implGetU32PolySpec]
        iintro %hp Hpre _ _ _ _; iexfalso; iexact Hpre
      | cons a rest =>
        cases rest with
        | cons _ _ =>
          dsimp only [implGetU32PolySpec]
          iintro %hp Hpre _ _ _ _; iexfalso; iexact Hpre
        | nil =>
          rcases a with ⟨mv, ty⟩
          dsimp only [implGetU32PolySpec]
          iintro %hp Hpre Hret Hargs Hdst Hcont
          obtain ⟨rfl, hret_eq, hfr_eq, hpop, hstart, hstmt0, _, hperm, hlen1, hlen2, _⟩ := hp
          have hcret : callee_ret_ty = dtU32Ty := by cases hret_eq; rfl
          subst hcret
          icases Hpre with ⟨%p, %n, %⟨rmv, rty, hmeta, hinb_p, hcan⟩, Hpts_half, #Hinb_p, %hp_eq⟩
          subst rmv rty p
          cases arg_ptrs with
          | nil => simp at hlen2
          | cons arg1_ptr arg_ptrs_tail =>
            cases arg_ptrs_tail with
            | cons => simp at hlen2
            | nil =>
              iunfold live_frame_ret_pts at Hret
              icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨_, hret_prov, _, _, hret_lay, _⟩, Hret_tok, Hret_uninit⟩
              irevert Hargs
              simp only [live_frame_args_pts, dtImplGetU32MonoFn, List.zip_cons_cons, List.zip_nil_right, listSep]
              iintro Hargs
              icases Hargs with ⟨Harg1, _⟩
              iunfold live_frame_arg_pts at Harg1
              icases Harg1 with ⟨%arg1_id, %arg1_sz, %arg1_al, %arg1_cty,
                %⟨_, harg1_fty, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩,
                Harg1_tok, Harg1_pts⟩
              have harg1_ty : arg1_cty = .Ptr dtU32RefPtrTy := by
                rw [hfr_eq] at harg1_fty; cases harg1_fty; rfl
              subst harg1_ty
              icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr ret_sz ret_al $$ Hret_tok with
                ⟨Hret_tok, #Hret_info⟩
              icases stackSlotTok_extract_info arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al $$ Harg1_tok with
                ⟨Harg1_tok, #Harg1_info⟩
              have hnodup : (((dtImplGetU32MonoFn.ret, ret_ptr) :: dtImplGetU32MonoFn.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
                simp only [dtImplGetU32MonoFn, List.zip_cons_cons, List.zip_nil_right,
                  List.map_cons, List.map_nil]
                decide
              have hloc_ret : callee_fr.locals.get ⟨mkName 0⟩ = some ret_ptr :=
                specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_self ..)
              have hloc_arg1 : callee_fr.locals.get ⟨mkName 1⟩ = some arg1_ptr :=
                specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hret_ptr_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
                rcases ret_ptr with ⟨_, _⟩; dsimp only at hret_prov; rw [hret_prov]
              have harg1_ptr_eq : arg1_ptr = { addr := arg1_ptr.addr, provenance := some (arg1_id, ()) } := by
                rcases arg1_ptr with ⟨_, _⟩; dsimp only at harg1_prov; rw [harg1_prov]
              ihave #Hlocal0 := mk_localPlace (x := 0) (id := ret_id) (ba := ret_ptr.addr)
                (ty := dtU32Ty) (sz := ret_sz) (al := ret_al)
                (by rw [hfr_eq]; rfl) (hret_ptr_eq ▸ hloc_ret) $$ Hret_info
              ihave #Hlocal1 := mk_localPlace (x := 1) (id := arg1_id) (ba := arg1_ptr.addr)
                (ty := .Ptr dtU32RefPtrTy) (sz := arg1_sz) (al := arg1_al)
                (by rw [hfr_eq]; rfl) (harg1_ptr_eq ▸ hloc_arg1) $$ Harg1_info
              let blk0 : BasicBlock := {
                statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) dtU32Ty))]
                terminator := .Return, kind := .Regular }
              have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some blk0 := by
                rw [hfr_eq, hstart]; rfl
              have hstk0 : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by simp
              rw [hstk0]
              iapply (LCfgWP_stmt κ γt γf TermPost tid _ (callers ++ [caller_fr]) callee_fr up blk0 _
                hbb0 (by rw [hstmt0]; rfl) (by rw [hstmt0]; rfl))
              inext
              have hcur_fr : ({ stack := callers ++ [caller_fr] ++ [callee_fr], state := .Enabled, unwind_payloads := up } :
                  Thread (BasicMem X86_64)).curFrame = .ret callee_fr :=
                Thread.curFrame_append_singleton ..
              iapply (lstmt_assign_uninit_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid _ _ _ _ _ .rfl)
              ihave Hl0 := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                _ callee_fr 0 ret_id ret_ptr.addr dtU32Ty ret_sz ret_al hcur_fr $$ Hlocal0
              iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                [Hret_uninit Harg1_pts Hpts_half Hret_tok Harg1_tok Hdst Hcont] Hl0
              iintro %pl0 %ty0 ⟨%hpl0, %hty0⟩
              subst hpl0 hty0
              iapply (lval_load_noSafePtrs_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                _ _ _ _ .rfl)
              iapply (lplace_deref_ref_live_pts κ γt γf (threadWP pc.env TermPost) NoErrPost tid
                _ _ _ _ _ .rfl)
              icases live_place_pts_extract_layout pc.env ⟨p₀, true⟩ (.own (1 : Qp).half) (.Int n) dtU32Ty $$ Hpts_half with
                ⟨%psz, %pal, ⟨%hplay, _, %hpal_ok, _⟩, Hp_p⟩
              have hsz_eq : psz = dtSz4 ∧ pal = dtAl4 := by
                rw [dtU32Ty_layout] at hplay; cases hplay; exact ⟨rfl, rfl⟩
              obtain ⟨rfl, rfl⟩ := hsz_eq
              have hsp : dtU32RefPtrTy.safePointee = some dtU32RefPointee := rfl
              have hsz : pc.env.computeSize dtU32RefPointee.layout p₀.metadata = .ret dtSz4 := by
                rw [hmeta]; rfl
              have hal_pt : pc.env.computeAlign dtU32RefPointee.layout p₀.metadata = .ret dtAl4 := by
                rw [hmeta]; rfl
              have hlay_u32 : dtU32Ty.layout X86_64 = .ret (.Sized dtSz4 dtAl4) := rfl
              have hal_u32 : pc.env.computeAlign (.Sized dtSz4 dtAl4) p₀.metadata = .ret dtAl4 := by
                rw [hmeta]; rfl
              have hdt4 : Size.fromBytesConst 4 = dtSz4 := rfl
              irevert Hinb_p
              rw [hdt4]
              iintro #Hinb_p
              have hderef_arg := iwp_checkValueDeref_u32_live TermPost tid pc.env p₀ (1 : Qp).half n hmeta
              have hstack0 : { ptr := ret_ptr.widen none, aligned := true } = stackPlace ret_id ret_ptr.addr := by
                rw [hret_ptr_eq]; rfl
              have hstack1 : { ptr := arg1_ptr.widen none, aligned := true } = stackPlace arg1_id arg1_ptr.addr := by
                rw [harg1_ptr_eq]; rfl
              irevert Hret_uninit Harg1_pts
              dsimp only
              rw [hstack0, hstack1]
              iintro Hret_uninit Harg1_pts
              ihave Hld := lval_load_local_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
                _ callee_fr 1 arg1_id arg1_ptr.addr (.Ptr dtU32RefPtrTy) arg1_sz arg1_al (.own 1) (.Ptr p₀)
                _ hcur_fr (dtU32RefPtrTy_wf pc.env.prog) hderef_arg $$ Hlocal1 Harg1_pts [Hp_p]
              · isplitl [Hp_p]; · iexact Hp_p
                iexact Hinb_p
              iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                [Hret_uninit Hret_tok Harg1_tok Hdst Hcont] Hld
              iintro %mv %mty ⟨%⟨rmv, rmty⟩, Harg1_p', Hp_p, _⟩
              subst rmv rmty
              iexists dtU32RefPtrTy, dtU32RefPointee, ⟨p₀, true⟩, (.own (1 : Qp).half), (.Int n),
                dtU32Ty, dtSz4, dtAl4, (.Sized dtSz4 dtAl4), dtAl4
              isplitr; · ipureintro; exact ⟨rfl, rfl, hsp, hal_pt, hsz, dtU32Ty_layout, hlay_u32, hal_u32, hpal_ok⟩
              isplitl [Hp_p]; · iexact Hp_p
              isplitr; · iexact Hinb_p
              iintro Hp_p
              iexists (.own (1 : Qp).half), (.Int n)
              isplitr; · ipureintro; exact ⟨dtU32Ty_wf pc.env.prog, by unfold dtU32Ty Ty.hasNoSafePtrs; rfl⟩
              isplitl [Hp_p]; · iexact Hp_p
              iintro Hp_p_ret
              isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, dtU32Ty_wf pc.env.prog⟩
              isplitl [Hret_uninit]; · iexact Hret_uninit
              isplitr; · unfold val_valid dtU32Ty; ipureintro; exact hcan
              iintro Hret_live
              iexists (callers ++ [caller_fr]), callee_fr
              isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
              have hstk1 : (callers ++ [caller_fr]) ++
                  [{ func := callee_fr.func, locals := callee_fr.locals,
                     stack_pop_action := callee_fr.stack_pop_action,
                     next_block := callee_fr.next_block,
                     next_stmt := callee_fr.next_stmt + 1,
                     extra := callee_fr.extra }] = callers ++ [caller_fr, fr1] := by
                simp [fr1]
              rw [hstk1]
              have hbb0' : fr1.func.blocks.get fr1.next_block = some blk0 := hbb0
              have hstmts1 : (fr1.next_stmt == blk0.statements.len) = true := by
                simp only [fr1, blk0, hstmt0]; rfl
              have hret1 : fr1.func.locals.get fr1.func.ret = some dtU32Ty := by
                change callee_fr.func.locals.get callee_fr.func.ret = some dtU32Ty
                rw [hfr_eq]; exact hret_eq
              have hperm1 : List.Perm fr1.locals.entries ((fr1.func.ret, ret_ptr) :: fr1.func.args.zip [arg1_ptr]) := by
                change callee_fr.locals.entries.Perm ((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg1_ptr])
                rw [hfr_eq]; exact hperm
              have hnodup1 : (((fr1.func.ret, ret_ptr) :: fr1.func.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
                change (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg1_ptr]).map Prod.fst).Nodup
                rw [hfr_eq]; exact hnodup
              have hlen1' : fr1.func.args.length = [(Value.Ptr p₀, MiniRust.Ty.Ptr dtU32RefPtrTy)].length := by
                change callee_fr.func.args.length = _; rw [hfr_eq]; exact hlen1
              irevert Hret_live; rw [← hstack0]; iintro Hret_live
              iapply (dt_return_u32_live κ γt γf TermPost tid _ caller_fr fr1 callers up blk0 nb ub
                caller_ret_ptr ret_ptr [arg1_ptr] [(.Ptr p₀, .Ptr dtU32RefPtrTy)] n hbb0' hstmts1 rfl
                hpop hret1 hperm1 hnodup1 hlen1' hlen2 hcan ret_id ret_sz ret_al hret_prov hret_lay)
              isplitl [Hret_tok]; · iexact Hret_tok
              isplitl [Hret_live]; · iexact Hret_live
              isplitl [Harg1_tok Harg1_p']
              · simp only [live_frame_args_pts, fr1, hfr_eq, dtImplGetU32MonoFn,
                  List.zip_cons_cons, List.zip_nil_right, listSep]
                isplitl [Harg1_tok Harg1_p']
                · unfold live_frame_arg_pts
                  iexists arg1_id, arg1_sz, arg1_al, (.Ptr dtU32RefPtrTy)
                  isplitr; · ipureintro; exact ⟨by simpa [fr1, hfr_eq] using hloc_arg1, rfl, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩
                  irevert Harg1_p'; rw [← hstack1]; iintro Harg1_p'
                  iframe Harg1_tok Harg1_p'
                · itrivial
              isplitl [Hdst]; · iexact Hdst
              iintro %cth %hjmp Hpool_ret Hdst_ret
              iapply Hcont $$ [] [Hp_p_ret] Hpool_ret Hdst_ret
              · ipureintro; exact hjmp
              · iexists p₀, n
                isplitr; · ipureintro; exact ⟨rfl, hcan⟩
                isplitl [Hp_p_ret]; · iexact Hp_p_ret
                ipureintro; rfl
    · -- Case `funId = 1`: `call_method<T: MyTrait>` (verified for ANY `κ` matching `polyTraitTbl`'s `u32` `MonoEnv` entry)
      subst funId
      simp only [polyTraitSpecs] at hps; cases hps
      rcases hkey' with ⟨h, _⟩ | ⟨_, ⟨r0, hty0, hr0_ty, hr0_pt, hr0_po⟩, hcs0, htrs0, rfl⟩ | ⟨h, _⟩
      · cases h
      rotate_left; · cases h
      have hfn_eq : func = dtCallMethodU32MonoFn := by
        have h' : polyTraitProg.functions.get ⟨mkName 1⟩ = some func := by rw [← hpc_prog]; exact hfn
        cases h'; rfl
      subst hfn_eq
      rcases hval with ⟨I0, tr0, assocI, htyArgs, hconstArgs, htraitArgs, hassoc, hmask, hunsteps, hshare_steps⟩
      have hI0_eq_r0 : I0.resolvedTy = r0 := by
        have h' : [I0.resolvedTy] = [r0] := by
          simpa [InstCtx.monoEnv, htyArgs] using hty0
        exact List.cons.inj h' |>.1
      have hI0_pt : I0.resolvedTy.pointee = dtU32RefPointee := by
        rw [hI0_eq_r0, hr0_pt]; rfl
      have hI0_ty : I0.resolvedTy.ty = dtU32Ty := by
        rw [hI0_eq_r0, hr0_ty]; rfl
      have htr0_ref : tr0.resolvedRef = .Impl 0 [] [] [] := by
        have h' : [tr0.resolvedRef] = [.Impl 0 [] [] []] := by
          simpa [InstCtx.monoEnv, htraitArgs] using htrs0
        exact List.cons.inj h' |>.1
      iapply (lfn_wp_of_LCfgWP_ctx κ TermPost dtCallMethodU32MonoFn _
        (iprop(▷ LAllPolyAndUnsafeSpecs pc sem polyTraitTbl TermPost
          (polyTraitSpecs pc sem
            (fun _ p _ => iprop(⌜p = p₀⌝))
            (fun κ γt p v => iprop(⌜p = p₀⌝ ∗ CallGuard κ γt p v)))
          (fun _ => none))) ?_) $$ Hlater
      intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
      cases args with
      | nil =>
        dsimp only [callMethodPolySpec, htyArgs]
        iintro _ %hp Hpre _ _ _ _; iexfalso; iexact Hpre
      | cons a rest =>
        cases rest with
        | cons _ _ =>
          dsimp only [callMethodPolySpec, htyArgs]
          iintro _ %hp Hpre _ _ _ _; iexfalso; iexact Hpre
        | nil =>
          rcases a with ⟨mv, ty⟩
          simp only [callMethodPolySpec, htyArgs]
          iintro #Hlat %hp Hpre Hret Hargs Hdst Hcont
          obtain ⟨rfl, hret_eq, hfr_eq, hpop, hstart, hstmt0, _, hperm, hlen1, hlen2, _⟩ := hp
          have hcret : callee_ret_ty = dtU32Ty := by cases hret_eq; rfl
          subst hcret
          icases Hpre with ⟨%p, %v, %sz, %al,
            %⟨rmv, rty, hmeta, hinb_p, hI0_lay, hdf, hnoloans, hnobot, hnoouter, hnocell⟩,
            Hshr, #Hinb_p, %hp0_eq, Hcall_guard⟩
          subst rmv rty p
          have hsz_al : sz = dtSz4 ∧ al = dtAl4 := by
            rw [hI0_pt] at hI0_lay; cases hI0_lay; exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := hsz_al
          have hty_eq : MiniRust.Ty.Ptr (.Ref .Immutable I0.resolvedTy.pointee) = .Ptr dtU32RefPtrTy := by
            rw [hI0_pt]; rfl
          rw [hty_eq] at hlen1 hlen2 ⊢
          cases arg_ptrs with
          | nil => simp at hlen2
          | cons arg1_ptr arg_ptrs_tail =>
          cases arg_ptrs_tail with
          | cons => simp at hlen2
          | nil =>
          iunfold live_frame_ret_pts at Hret
          icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨_, hret_prov, _, _, hret_lay, _⟩, Hret_tok, Hret_uninit⟩
          irevert Hargs
          simp only [live_frame_args_pts, dtCallMethodU32MonoFn, List.zip_cons_cons, List.zip_nil_right, listSep]
          iintro Hargs
          icases Hargs with ⟨Harg1, _⟩
          iunfold live_frame_arg_pts at Harg1
          icases Harg1 with ⟨%arg1_id, %arg1_sz, %arg1_al, %arg1_cty,
            %⟨_, harg1_fty, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩,
            Harg1_tok, Harg1_pts⟩
          have harg1_ty : arg1_cty = .Ptr dtU32RefPtrTy := by
            rw [hfr_eq] at harg1_fty; cases harg1_fty; rfl
          subst harg1_ty
          icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr ret_sz ret_al $$ Hret_tok with
            ⟨Hret_tok, #Hret_info⟩
          icases stackSlotTok_extract_info arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al $$ Harg1_tok with
            ⟨Harg1_tok, #Harg1_info⟩
          have hnodup : (((dtCallMethodU32MonoFn.ret, ret_ptr) :: dtCallMethodU32MonoFn.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
            simp only [dtCallMethodU32MonoFn, List.zip_cons_cons, List.zip_nil_right,
              List.map_cons, List.map_nil]
            decide
          have hloc_ret : callee_fr.locals.get ⟨mkName 0⟩ = some ret_ptr :=
            specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_self ..)
          have hloc_arg1 : callee_fr.locals.get ⟨mkName 1⟩ = some arg1_ptr :=
            specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hret_ptr_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
            rcases ret_ptr with ⟨_, _⟩; dsimp only at hret_prov; rw [hret_prov]
          have harg1_ptr_eq : arg1_ptr = { addr := arg1_ptr.addr, provenance := some (arg1_id, ()) } := by
            rcases arg1_ptr with ⟨_, _⟩; dsimp only at harg1_prov; rw [harg1_prov]
          ihave #Hlocal0 := mk_localPlace (x := 0) (id := ret_id) (ba := ret_ptr.addr)
            (ty := dtU32Ty) (sz := ret_sz) (al := ret_al)
            (by rw [hfr_eq]; rfl) (hret_ptr_eq ▸ hloc_ret) $$ Hret_info
          ihave #Hlocal1 := mk_localPlace (x := 1) (id := arg1_id) (ba := arg1_ptr.addr)
            (ty := .Ptr dtU32RefPtrTy) (sz := arg1_sz) (al := arg1_al)
            (by rw [hfr_eq]; rfl) (harg1_ptr_eq ▸ hloc_arg1) $$ Harg1_info
          have hofpoly0 : TyApp.ofPoly κ 0 = .poly 0 [.base 0] [] [.clause 0] := by
            simp [TyApp.ofPoly, htyArgs, hconstArgs, htraitArgs]
          have hres_base0 : TyApp.resolve? X86_64 pc κ (.poly 0 [.base 0] [] [.clause 0]) false 64 =
              .ok r0 := by
            rw [← hofpoly0]
            refine (TyApp.resolve?_ofPoly pc κ 0 false 64).trans ?_
            simp only [InstCtx.resolvePoly?, hpc_bundle]
            rw [resolvePoly?_0_step _ _ 63]
            unfold MiniRust.Poly.resolvePoly?
            rw [getPolyTy?_0]
            dsimp only [bind, Except.bind, Pure.pure, Except.pure]
            simp [InstCtx.monoEnv, htyArgs, hI0_eq_r0, hr0_po]
            rw [← hr0_po]
          have hrl_base0 : TyApp.resolveList? X86_64 pc κ [.base 0] true 64 = .ok [r0] := by
            simp [TyApp.resolveList?, TyApp.resolve?, htyArgs, hI0_eq_r0,
              bind, Except.bind, Pure.pure, Except.pure]
          have htrs_base0 : TyApp.resolveTraitArgs? X86_64 pc κ [.clause 0] = .ok [tr0.resolvedRef] := by
            simp [TyApp.resolveTraitArgs?, TraitArg.resolve?, htraitArgs]; rfl
          have hshr_I0 : shrValPlace κ γt 1 ⟨p₀, true⟩ 0 v = I0.shrPlace γt 1 ⟨p₀, true⟩ v := by
            unfold shrValPlace
            rw [hofpoly0]
            rw [evalTyAppPreds_poly_shrPlace_typeVar κ hres_base0 hrl_base0 htrs_base0
              (by rw [hpc_bundle]; exact getPolyTy?_0) rfl γt 1 ⟨p₀, true⟩ v]
            rw [evalTyAppPreds_shrPlace]; unfold evalShrPlace
            simp [htyArgs]
          rw [hshr_I0]
          have hstk0 : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by simp
          rw [hstk0]
          unfold LCfgWP
          iintro Hframe Hpool
          iapply cfg_region_wp_fupd
          imod (I0.unshare_keyed_zero γt ⟨p₀, true⟩ v ⊤ F (by simp [hmask]) (hunsteps v)) $$ [Hshr Hpool] with
            ⟨%v_own, %hrel, Hown, Hpool'⟩
          · iframe Hshr Hpool
          have hv_eq : v_own = v := ShareRel.eq_of_isDeepFreezeVal_right hrel hdf
          subst v_own
          icases (I0.ownPlace_iff_ownVal γt ⟨p₀, true⟩ v (by rw [hI0_pt]; rfl)
            hnoouter hnobot hnocell (.inl (by rw [hI0_pt]; rfl))).mp $$ Hown with
            ⟨%mv0, Hpts_full, Hconc, Hown_no⟩
          irevert Hpts_full; rw [hI0_ty]; iintro Hpts_full
          icases dt_live_place_pts_u32_extract pc.env ⟨p₀, true⟩ (.own 1) mv0 $$ Hpts_full with
            ⟨%n, %⟨rmv0, hcan⟩, Hpts_full'⟩
          subst rmv0
          have hqp_half : (.own 1 : DFrac) = .own ((1 : Qp).half + (1 : Qp).half) := by
            rw [Qp.half_add_half]
          have hpts_split : live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n) dtU32Ty ⊢@{IProp GF}
              live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own (1 : Qp).half) (.Int n) dtU32Ty ∗
              live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own (1 : Qp).half) (.Int n) dtU32Ty := by
            rw [hqp_half]; exact (live_place_pts_split_iff pc.env ⟨p₀, true⟩ (1 : Qp).half (1 : Qp).half
              (.Int n) dtU32Ty).mp
          icases hpts_split $$ Hpts_full' with ⟨Hpts_h1, Hpts_h2⟩
          imodintro
          iapply (cfg_region_wp_of_LCfgWP κ γt γf TermPost tid _ _) $$ Hframe Hpool'
          let blk0 : BasicBlock := {
            statements := []
            terminator := .Call (.Constant (.FnPointer ⟨mkName 2⟩) (.Ptr .FnPtr)) .Rust
              [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
            kind := .Regular }
          let blk1 : BasicBlock := {
            statements := []
            terminator := .Call (.Constant (.FnPointer ⟨mkName 2⟩) (.Ptr .FnPtr)) .Rust
              [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 2⟩) none
            kind := .Regular }
          let blk2 : BasicBlock := {
            statements := []
            terminator := .Return
            kind := .Regular }
          have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some blk0 := by
            rw [hfr_eq, hstart]; rfl
          have hres0 : resolveCalleeFull? X86_64 pc.bundle κ.monoEnv (.Trait 0 0 [] [] []) =
              .ok (.mono { funId := 0, env := (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)).monoEnv }) := by
            rw [hpc_bundle]
            unfold resolveCalleeFull?
            dsimp only [bind, Except.bind]
            rw [resolveTraitRef?_polyTraitBundle_step _ 0 62]
            unfold MiniRust.Poly.resolveTraitRef?
            rw [getTraitRefDef?_0]
            dsimp only [bind, Except.bind, Pure.pure, Except.pure]
            rw [show ((0 : Nat) != 0) = false from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have htr0_m : κ.monoEnv.traitArgs[0]? = some (.Impl 0 [] [] []) := by
              simp [InstCtx.monoEnv, htraitArgs, htr0_ref]
            rw [htr0_m]
            dsimp only [bind, Except.bind]
            rw [findTraitImpl?_0]
            dsimp only [List.find?, resolveConstsAndTraits, List.mapM, List.mapM.loop,
              List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure]
            rw [show ((0 : Nat) == 0) = true from rfl]
            rfl
          have hci0 : CalleeInst X86_64 pc.bundle pc.env.prog polyTraitTbl κ.monoEnv (.Trait 0 0 [] [] []) (some ⟨mkName 2⟩) :=
            .mono _ _ ⟨mkName 2⟩ dtImplGetU32MonoFn hres0 rfl (by rw [hpc_prog]; rfl)
          have hval_emp : (implGetU32PolySpec pc sem (fun _ p _ => iprop(⌜p = p₀⌝))).validInst
              (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) :=
            ⟨rfl, rfl, rfl⟩
          have hwf_impl0 : Function.Wf X86_64 dtImplGetU32MonoFn pc.env.prog ∧
              Function.localsValidSize X86_64 dtImplGetU32MonoFn = true := by
            have hfn_impl : pc.env.prog.functions.get ⟨mkName 2⟩ = some dtImplGetU32MonoFn := by
              rw [hpc_prog]; rfl
            have hok := function_wf_of_initOk (by rw [hpc_prog]; exact polyTraitProg_initOk) hfn_impl
            exact ⟨hok.1, hok.2⟩
          iapply (lcfg_call_poly_trait_static_uninit polyTrait_widePtrWf κ .empty γt γf TermPost tid
            (fun _ _ => iprop(False)) (callers ++ [caller_fr]) callee_fr up blk0 polyTraitTbl
            (polyTraitSpecs pc sem
              (fun _ p _ => iprop(⌜p = p₀⌝))
              (fun κ γt p v => iprop(⌜p = p₀⌝ ∗ CallGuard κ γt p v)))
            (fun _ => none) 0 0 [] [] [] 0 ⟨mkName 2⟩ .Rust
            [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) ⟨mkName 1⟩ none
            (implGetU32PolySpec pc sem (fun _ p _ => iprop(⌜p = p₀⌝))) hval_emp fnPtr2 _
            hbb0 (by rw [hstmt0]; rfl) rfl hci0 hres0 rfl hfn_dom2 .rfl)
          inext
          isplitr; · iexact Hlat
          have hcur0 : ({ stack := callers ++ [caller_fr] ++ [callee_fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem X86_64)).curFrame = .ret callee_fr :=
            Thread.curFrame_append_singleton ..
          ihave Hl0 := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
            _ callee_fr 0 ret_id ret_ptr.addr dtU32Ty ret_sz ret_al hcur0 $$ Hlocal0
          iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hret_uninit Harg1_pts Hpts_h1 Hpts_h2 Hconc Hown_no Hcall_guard Hret_tok Harg1_tok Hdst Hcont] Hl0
          iintro %pl0 %ty0 ⟨%hpl0, %hty0⟩
          subst hpl0 hty0
          have hstack0 : { ptr := ret_ptr.widen none, aligned := true } = stackPlace ret_id ret_ptr.addr := by
            rw [hret_ptr_eq]; rfl
          have hstack1 : { ptr := arg1_ptr.widen none, aligned := true } = stackPlace arg1_id arg1_ptr.addr := by
            rw [harg1_ptr_eq]; rfl
          irevert Hret_uninit Harg1_pts
          dsimp only
          rw [hstack0, hstack1]
          iintro Hret_uninit Harg1_pts
          icases live_place_pts_extract_valid pc.env (stackPlace arg1_id arg1_ptr.addr) (.own 1)
            (.Ptr p₀) (.Ptr dtU32RefPtrTy) $$ Harg1_pts with ⟨Harg1_pts, #Hptr_v⟩
          isplitr; · ipureintro; exact ⟨rfl, rfl⟩
          isplitl [Hret_uninit]; · iexact Hret_uninit
          ihave Harg_w0 := dt_eval_load_ref_u32_arg κ γt γf TermPost tid
            { stack := callers ++ [caller_fr] ++ [callee_fr], state := .Enabled, unwind_payloads := up }
            callee_fr 1 arg1_id arg1_ptr.addr arg1_sz arg1_al p₀ (1 : Qp).half n hcur0 hmeta
            $$ Hlocal1 Harg1_pts Hpts_h1 Hinb_p
          iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$
            [Hpts_h2 Hconc Hown_no Hcall_guard Hret_tok Harg1_tok Hdst Hcont] Harg_w0
          iintro %evalArgs0 ⟨%heval0, Harg1_p', Hp_h1'⟩
          subst heval0
          iexists dtImplGetU32MonoFn, dtU32Ty
          isplitr
          · ipureintro
            refine ⟨by rw [hpc_prog]; rfl, hwf_impl0.1, hwf_impl0.2, rfl, rfl,
              by unfold dtU32Ty checkAbiCompatibility; rfl, rfl, ?_⟩
            intro loc cval cty hmem
            simp only [dtImplGetU32MonoFn, List.zip_cons_cons, List.zip_nil_right,
              List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
            cases hmem
            exact ⟨.Ptr dtU32RefPtrTy, rfl, by unfold dtU32RefPtrTy checkAbiCompatibility; rfl,
              dtU32RefPtrTy_wf pc.env.prog⟩
          isplitr
          · simp only [listSep]
            isplitr; · iexact Hptr_v
            itrivial
          isplitl [Hp_h1']
          · dsimp only [implGetU32PolySpec]
            iexists p₀, n
            isplitr; · ipureintro; exact ⟨rfl, rfl, hmeta, hinb_p, hcan⟩
            isplitl [Hp_h1']; · iexact Hp_h1'
            isplitr
            · have hdt4 : Size.fromBytesConst 4 = dtSz4 := rfl
              rw [hdt4]; iexact Hinb_p
            · ipureintro; rfl
          iintro %rv1 %th1 %hjmp1 Hpost1 Hret_live1
          irevert Hpost1; dsimp only [implGetU32PolySpec]
          iintro ⟨%p1, %n1, %⟨hrv1, _⟩, Hp_h1_ret, %hp1_eq⟩
          subst p1
          icases live_place_pts_agree pc.env ⟨p₀, true⟩ (.own (1 : Qp).half) (.own (1 : Qp).half)
            (.Int n1) (.Int n) dtU32Ty $$ Hp_h1_ret Hpts_h2 with %heq_n1
          cases heq_n1
          let fr1 : StackFrame (BasicMem X86_64) := callee_fr.jumpToBlock ⟨mkName 1⟩
          have hth1 : th1 = { stack := callers ++ [caller_fr] ++ [fr1], state := .Enabled, unwind_payloads := up } := by
            rw [Thread.jumpToBlock_append_singleton] at hjmp1
            exact (Option.some.inj (by simpa using hjmp1)).symm
          subst hth1
          have hbb1 : fr1.func.blocks.get fr1.next_block = some blk1 := by
            dsimp [fr1, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
          iapply (lcfg_call_poly_trait_static_live polyTrait_widePtrWf κ .empty γt γf TermPost tid
            (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up blk1 polyTraitTbl
            (polyTraitSpecs pc sem
              (fun _ p _ => iprop(⌜p = p₀⌝))
              (fun κ γt p v => iprop(⌜p = p₀⌝ ∗ CallGuard κ γt p v)))
            (fun _ => none) 0 0 [] [] [] 0 ⟨mkName 2⟩ .Rust
            [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) ⟨mkName 2⟩ none
            (implGetU32PolySpec pc sem (fun _ p _ => iprop(⌜p = p₀⌝))) hval_emp fnPtr2 _
            hbb1 (by dsimp [fr1, StackFrame.jumpToBlock, blk1]; rfl) rfl hci0 hres0 rfl hfn_dom2 .rfl)
          inext
          isplitr; · iexact Hlat
          have hcur1 : ({ stack := callers ++ [caller_fr] ++ [fr1], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem X86_64)).curFrame = .ret fr1 :=
            Thread.curFrame_append_singleton ..
          ihave #Hlocal0_fr1 := mk_localPlace (frame := fr1) (x := 0) (id := ret_id) (ba := ret_ptr.addr)
            (ty := dtU32Ty) (sz := ret_sz) (al := ret_al)
            (by change callee_fr.func.locals.get ⟨mkName 0⟩ = some dtU32Ty; rw [hfr_eq]; rfl)
            (hret_ptr_eq ▸ hloc_ret) $$ Hret_info
          ihave #Hlocal1_fr1 := mk_localPlace (frame := fr1) (x := 1) (id := arg1_id) (ba := arg1_ptr.addr)
            (ty := .Ptr dtU32RefPtrTy) (sz := arg1_sz) (al := arg1_al)
            (by change callee_fr.func.locals.get ⟨mkName 1⟩ = some (.Ptr dtU32RefPtrTy); rw [hfr_eq]; rfl)
            (harg1_ptr_eq ▸ hloc_arg1) $$ Harg1_info
          ihave Hl0_1 := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
            _ fr1 0 ret_id ret_ptr.addr dtU32Ty ret_sz ret_al hcur1 $$ Hlocal0_fr1
          iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hret_live1 Harg1_p' Hpts_h2 Hp_h1_ret Hconc Hown_no Hcall_guard Hret_tok Harg1_tok Hdst Hcont] Hl0_1
          iintro %pl1 %ty1 ⟨%hpl1, %hty1⟩
          subst hpl1 hty1
          iexists rv1
          isplitr; · ipureintro; exact ⟨rfl, rfl⟩
          isplitl [Hret_live1]; · iexact Hret_live1
          ihave Harg_w1 := dt_eval_load_ref_u32_arg κ γt γf TermPost tid
            { stack := callers ++ [caller_fr] ++ [fr1], state := .Enabled, unwind_payloads := up }
            fr1 1 arg1_id arg1_ptr.addr arg1_sz arg1_al p₀ (1 : Qp).half n hcur1 hmeta
            $$ Hlocal1_fr1 Harg1_p' Hpts_h2 Hinb_p
          iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$
            [Hp_h1_ret Hconc Hown_no Hcall_guard Hret_tok Harg1_tok Hdst Hcont] Harg_w1
          iintro %evalArgs1 ⟨%heval1, Harg1_p'', Hp_h2'⟩
          subst heval1
          iexists dtImplGetU32MonoFn, dtU32Ty
          isplitr
          · ipureintro
            refine ⟨by rw [hpc_prog]; rfl, hwf_impl0.1, hwf_impl0.2, rfl, rfl,
              by unfold dtU32Ty checkAbiCompatibility; rfl, rfl, ?_⟩
            intro loc cval cty hmem
            simp only [dtImplGetU32MonoFn, List.zip_cons_cons, List.zip_nil_right,
              List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
            cases hmem
            exact ⟨.Ptr dtU32RefPtrTy, rfl, by unfold dtU32RefPtrTy checkAbiCompatibility; rfl,
              dtU32RefPtrTy_wf pc.env.prog⟩
          isplitr
          · simp only [listSep]
            isplitr; · iexact Hptr_v
            itrivial
          isplitl [Hp_h2']
          · dsimp only [implGetU32PolySpec]
            iexists p₀, n
            isplitr; · ipureintro; exact ⟨rfl, rfl, hmeta, hinb_p, hcan⟩
            isplitl [Hp_h2']; · iexact Hp_h2'
            isplitr
            · have hdt4 : Size.fromBytesConst 4 = dtSz4 := rfl
              rw [hdt4]; iexact Hinb_p
            · ipureintro; rfl
          iintro %rv2 %th2 %hjmp2 Hpost2 Hret_live2
          irevert Hpost2; dsimp only [implGetU32PolySpec]
          iintro ⟨%p2, %n2, %⟨rfl, hcan2⟩, Hp_h2_ret, %hp2_eq⟩
          subst p2
          icases live_place_pts_combine pc.env ⟨p₀, true⟩ (.own (1 : Qp).half) (.own (1 : Qp).half)
            (.Int n) (.Int n2) dtU32Ty $$ Hp_h1_ret Hp_h2_ret with ⟨Hpts_comb, %heq_n2⟩
          cases heq_n2
          have hqp_comb : DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half = DFrac.own 1 := by
            change DFrac.own ((1 : Qp).half + (1 : Qp).half) = DFrac.own 1
            rw [Qp.half_add_half]
          have hpts_I0 : live_place_pts X86_64 pc.env ⟨p₀, true⟩
                (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half) (.Int n) dtU32Ty ⊢@{IProp GF}
              live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n) I0.resolvedTy.ty := by
            rw [hqp_comb, hI0_ty]
          icases hpts_I0 $$ Hpts_comb with Hpts_comb'
          ihave Hown' : I0.ownPlace γt ⟨p₀, true⟩ v $$ [Hpts_comb' Hconc Hown_no]
          · iapply (I0.ownPlace_iff_ownVal γt ⟨p₀, true⟩ v (by rw [hI0_pt]; rfl)
              hnoouter hnobot hnocell (.inl (by rw [hI0_pt]; rfl))).mpr
            iexists (.Int n); iframe Hpts_comb' Hconc Hown_no
          let fr2 : StackFrame (BasicMem X86_64) := fr1.jumpToBlock ⟨mkName 2⟩
          have hth2 : th2 = { stack := callers ++ [caller_fr] ++ [fr2], state := .Enabled, unwind_payloads := up } := by
            rw [Thread.jumpToBlock_append_singleton] at hjmp2
            exact (Option.some.inj (by simpa using hjmp2)).symm
          subst hth2
          have hbb2 : fr2.func.blocks.get fr2.next_block = some blk2 := by
            dsimp [fr2, fr1, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
          have hstk2 : callers ++ [caller_fr] ++ [fr2] = callers ++ [caller_fr, fr2] := by simp
          rw [hstk2]
          have hret2 : fr2.func.locals.get fr2.func.ret = some dtU32Ty := by
            change callee_fr.func.locals.get callee_fr.func.ret = some dtU32Ty
            rw [hfr_eq]; exact hret_eq
          have hperm2 : List.Perm fr2.locals.entries ((fr2.func.ret, ret_ptr) :: fr2.func.args.zip [arg1_ptr]) := by
            change callee_fr.locals.entries.Perm ((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg1_ptr])
            rw [hfr_eq]; exact hperm
          have hnodup2 : (((fr2.func.ret, ret_ptr) :: fr2.func.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
            change (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg1_ptr]).map Prod.fst).Nodup
            rw [hfr_eq]; exact hnodup
          have hlen1' : fr2.func.args.length = [(Value.Ptr p₀, MiniRust.Ty.Ptr dtU32RefPtrTy)].length := by
            change callee_fr.func.args.length = _; rw [hfr_eq]; exact hlen1
          unfold LCfgWP
          iintro Hframe_end Hpool_end
          iapply cfg_region_wp_fupd
          imod (I0.share_keyed_zero γt ⟨p₀, true⟩ v ⊤ F hnoloans hnobot (hshare_steps v)) $$
            [Hown' Hpool_end] with ⟨%v_sh, %hrel_sh, Hshr', Hpool_end'⟩
          · iframe Hown' Hpool_end
          have hv_sh_eq : v_sh = v := ShareRel.eq_of_isDeepFreezeVal_left hrel_sh hdf
          subst v_sh
          imodintro
          iapply (cfg_region_wp_of_LCfgWP κ γt γf TermPost tid _ _) $$ Hframe_end Hpool_end'
          irevert Hret_live2; rw [← hstack0]; iintro Hret_live2
          iapply (dt_return_u32_live κ γt γf TermPost tid _ caller_fr fr2 callers up blk2 nb ub
            caller_ret_ptr ret_ptr [arg1_ptr] [(.Ptr p₀, .Ptr dtU32RefPtrTy)] n hbb2
            (by dsimp [fr2, fr1, StackFrame.jumpToBlock, blk2]; rfl) rfl hpop hret2 hperm2 hnodup2 hlen1' hlen2
            hcan2 ret_id ret_sz ret_al hret_prov hret_lay)
          isplitl [Hret_tok]; · iexact Hret_tok
          isplitl [Hret_live2]; · iexact Hret_live2
          isplitl [Harg1_tok Harg1_p'']
          · simp only [live_frame_args_pts, fr2, fr1, StackFrame.jumpToBlock, hfr_eq, dtCallMethodU32MonoFn,
              List.zip_cons_cons, List.zip_nil_right, listSep]
            isplitl [Harg1_tok Harg1_p'']
            · unfold live_frame_arg_pts
              iexists arg1_id, arg1_sz, arg1_al, (.Ptr dtU32RefPtrTy)
              isplitr; · ipureintro; exact ⟨hloc_arg1, rfl, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩
              irevert Harg1_p''; rw [← hstack1]; iintro Harg1_p''
              iframe Harg1_tok Harg1_p''
            · itrivial
          isplitl [Hdst]; · iexact Hdst
          iintro %cth %hjmp Hpool_ret Hdst_ret
          iapply Hcont $$ [] [Hshr' Hcall_guard] Hpool_ret Hdst_ret
          · ipureintro; exact hjmp
          · iexists n, p₀, v
            isplitr; · ipureintro; exact ⟨rfl, hcan2⟩
            rw [hshr_I0]
            isplitl [Hshr']; · iexact Hshr'
            isplitr; · ipureintro; rfl
            iexact Hcall_guard
    · subst funId; simp only [polyTraitSpecs] at hps; cases hps
  · iintro %fnName %func %s ⟨_, %huns⟩; cases huns

theorem polyTrait_shareable_u32 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpc_bundle : pc.bundle = polyTraitBundle) :
    ShareablePoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) 1 := by
  unfold ShareablePoly
  have hof1 : TyApp.ofPoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) 1 =
      .poly 1 [] [] [] := by
    simp [TyApp.ofPoly, InstCtx.empty]
  rw [hof1]
  refine ShareableApp.of_closed_set (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem))
    (fun t => t = .poly 1 [] [] []) ?_ ?_ (.poly 1 [] [] []) rfl
  · intro t ht; subst ht
    unfold ShareableNode
    intro rty _
    rw [hpc_bundle, getPolyTy?_1]
    trivial
  · intro t t' ht hs
    cases hs with
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp | traitType hgp
    | adtAlias hgp | adtBox hgp | adtStruct hgp | adtEnum hgp =>
      dsimp only [TyApp.polyWith] at ht
      split at ht <;> cases ht
      rw [hpc_bundle, getPolyTy?_1] at hgp; cases hgp

private theorem polyTrait_unshareMask_u32 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hShareWf : SemCtxShareWf sem)
    (hpc_bundle : pc.bundle = polyTraitBundle) (v : LLBCVal) :
    unshareMaskPoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) hShareWf 1 v = ∅ := by
  unfold unshareMaskPoly
  have hof1 : TyApp.ofPoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) 1 =
      .poly 1 [] [] [] := by
    simp [TyApp.ofPoly, InstCtx.empty]
  rw [hof1]
  unfold unshareMaskApp unshareMaskPolyApp
  simp only [TyApp.polyWith_true]
  have hres1 : TyApp.resolve? X86_64 pc
      (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) (.poly 1 [] [] []) false 64 =
      .ok dtU32Resolved := by
    rw [← hof1]
    refine (TyApp.resolve?_ofPoly pc _ 1 false 64).trans ?_
    simp only [InstCtx.resolvePoly?, hpc_bundle]
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_1]; rfl
  have hrl : TyApp.resolveList? X86_64 pc
      (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) [] true 64 = .ok [] := rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc
      (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) [] = .ok [] := rfl
  rw [hres1, hrl, htrs, hpc_bundle, getPolyTy?_1]

theorem polyTrait_trSpecU32_coherent {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} (hpc_bundle : pc.bundle = polyTraitBundle)
    (semU32 : SemTyInterp X86_64 GF pc) (hres_ty : semU32.resolvedTy = dtU32Resolved) :
    TraitAssocCoherent pc (.Impl 0 [] [] []) (fun a => if a == 0 then some semU32 else none) := by
  intro aid semI hget
  dsimp only at hget
  split at hget
  · rename_i haid; simp only [beq_iff_eq] at haid; subst haid; cases hget
    refine ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ _ _ h => by cases h), ?_⟩
    intro implId implTys implConsts implTrs timpl assocPolyTy allowPo fuel
      needSelfTrees needNicheTree r hfuel href htimpl hfind hres
    cases href
    rw [hpc_bundle] at htimpl hres
    rw [findTraitImpl?_0] at htimpl; cases htimpl
    have hassoc_ty : assocPolyTy = 1 := by
      change ([(0, 1)].find? (fun p => p.1 == 0)) = some (0, assocPolyTy) at hfind
      cases hfind; rfl
    subst hassoc_ty
    rw [hres_ty]
    have hpoly1 : MiniRust.Poly.resolvePoly? X86_64 polyTraitBundle
        { tyArgs := [], constArgs := [], traitArgs := [] } 1 allowPo fuel
        needSelfTrees needNicheTree = .ok dtU32Resolved := by
      cases fuel with
      | zero => omega
      | succ n => unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_1]; rfl
    rw [hpoly1] at hres; cases hres; exact ⟨rfl, rfl⟩
  · cases hget

private theorem buildCalleeInstCtx_u32_tyArgs_aux {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (h1 : MiniRust.Poly.OracleValid X86_64 env.prog polyTraitBundle)
    (h2 : LLBC.Poly.BundlePolyTysWf X86_64 env.prog polyTraitBundle)
    (h3 : ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy X86_64 env.prog polyTraitBundle declId)
    (h4 : LLBC.Poly.OracleNoCycleStubs polyTraitBundle)
    (sem : SemCtx X86_64 GF ⟨polyTraitBundle, env, h1, h2, h3, h4⟩)
    (hFuel : BundleFuelStable X86_64 polyTraitBundle)
    (hSemPredsWf : SemCtxPredsWf sem) (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (hres : (InstCtx.empty (T := X86_64) (GF := GF) (pc := ⟨polyTraitBundle, env, h1, h2, h3, h4⟩) (sem := sem)).resolvePoly? 1 false 64 = .ok dtU32Resolved)
    (hSh : ShareablePoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := ⟨polyTraitBundle, env, h1, h2, h3, h4⟩) (sem := sem)) 1)
    (hResTys : [1].mapM (fun pty => (InstCtx.empty (T := X86_64) (GF := GF) (pc := ⟨polyTraitBundle, env, h1, h2, h3, h4⟩) (sem := sem)).resolvePoly? pty false 64) = .ok [dtU32Resolved])
    (hShAll : ∀ pty ∈ ([1] : List PolyTyId), ShareablePoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := ⟨polyTraitBundle, env, h1, h2, h3, h4⟩) (sem := sem)) pty)
    (trSpecs : List (TraitClauseSpec X86_64 GF ⟨polyTraitBundle, env, h1, h2, h3, h4⟩)) :
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf
      (InstCtx.empty (T := X86_64) (GF := GF) (pc := ⟨polyTraitBundle, env, h1, h2, h3, h4⟩) (sem := sem))
      [1] [dtU32Resolved] hResTys hShAll [] trSpecs).tyArgs =
      [evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf
        (InstCtx.empty (T := X86_64) (GF := GF) (pc := ⟨polyTraitBundle, env, h1, h2, h3, h4⟩) (sem := sem))
        hres hSh] := rfl

/-- **Part 1 Instantiation & Ownership Transport**: instantiate the polymorphic
    `call_method<T: MyTrait>` spec at concrete `T = u32` via `buildCalleeInstCtx` and
    `LAllPolyAndUnsafeSpecs_lookup_poly`, witnessing associated-type coherence (`assocSem 0`)
    and transporting caller-side `&u32` shared ownership (`shrValPlace`) directly to the
    callee's `&T` precondition without re-verifying the generic body. -/
theorem callMethod_instantiate_u32 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (TermPost : TerminationInfo → IProp GF)
    (hpc_bundle : pc.bundle = polyTraitBundle)
    (hpc_prog : pc.env.prog = polyTraitProg)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (hfn_dom : ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env ⟨mkName 2⟩ fnPtr) :
    let κ_caller := InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)
    let hFuel : BundleFuelStable X86_64 pc.bundle := by rw [hpc_bundle]; exact polyTrait_bundleFuelStable
    let hres_u32 : κ_caller.resolvePoly? 1 false 64 = .ok dtU32Resolved := by
      simp only [InstCtx.resolvePoly?, κ_caller, hpc_bundle]
      unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_1]; rfl
    let hSh_u32 : ShareablePoly κ_caller 1 := polyTrait_shareable_u32 hpc_bundle
    let semU32 := evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller hres_u32 hSh_u32
    let trSpecU32 : TraitClauseSpec X86_64 GF pc :=
      TraitClauseSpec.build (.Impl 0 [] [] []) (hpc_prog ▸ dtImpl0Ref_wf)
        (by simp [LLBC.Poly.TraitRefAllTy])
        (fun aid => if aid == 0 then some semU32 else none)
        (polyTrait_trSpecU32_coherent hpc_bundle semU32 rfl)
        []
        (fun _ _ h => by cases h)
    let hResTys : [1].mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok [dtU32Resolved] := by
      simp only [List.mapM, List.mapM.loop, hres_u32, bind, Except.bind, Pure.pure, Except.pure]; rfl
    let hShAll : ∀ pty ∈ ([1] : List PolyTyId), ShareablePoly κ_caller pty := by
      intro pty hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rw [hp]; exact hSh_u32
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [1] [dtU32Resolved] hResTys hShAll [] [trSpecU32]
    ∃ hval : (callMethodPolySpec pc sem).validInst κ_callee,
      (trSpecU32.assocSem 0 = some semU32 ∧ semU32.resolvedTy = dtU32Resolved) ∧
      (∀ γt p v, shrValPlace κ_callee γt 1 ⟨p, true⟩ 0 v = shrValPlace κ_caller γt 1 ⟨p, true⟩ 1 v) ∧
      (⊢@{IProp GF} lfn_spec pc TermPost dtCallMethodU32MonoFn ((callMethodPolySpec pc sem).spec κ_callee hval)) := by
  intro κ_caller hFuel hres_u32 hSh_u32 semU32 trSpecU32 hResTys hShAll κ_callee
  have htyArgs : κ_callee.tyArgs = [semU32] := by
    rcases pc with ⟨bundle, env, h1, h2, h3, h4⟩
    dsimp only at hpc_bundle
    subst bundle
    exact buildCalleeInstCtx_u32_tyArgs_aux env h1 h2 h3 h4 sem hFuel hSemPredsWf hSemOwnWf hShareWf
      hres_u32 hSh_u32 hResTys hShAll [trSpecU32]
  have hval : (callMethodPolySpec pc sem).validInst κ_callee := by
    refine ⟨semU32, trSpecU32, semU32, htyArgs, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro v
      rw [evalPolyTySem_unshareMask]
      exact polyTrait_unshareMask_u32 hShareWf hpc_bundle v
    · intro v
      rw [evalPolyTySem_unshareSteps]
      exact unshareStepsPoly_eq_zero_of_shareStepsZero κ_caller InstCtx.empty_shareStepsZero 1 v
    · intro v
      rw [evalPolyTySem_shareSteps]
      exact shareStepsPoly_eq_zero_of_shareStepsZero κ_caller InstCtx.empty_shareStepsZero 1 v
  refine ⟨hval, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro γt p v
    have hof0 : TyApp.ofPoly κ_callee 0 = .poly 0 [.base 0] [] [.clause 0] := by
      unfold TyApp.ofPoly
      rw [htyArgs]
      rfl
    have hres0 : TyApp.resolve? X86_64 pc κ_callee (.poly 0 [.base 0] [] [.clause 0]) false 64 = .ok dtU32Resolved := by
      rw [← hof0]
      refine (TyApp.resolve?_ofPoly pc κ_callee 0 false 64).trans ?_
      have hmono := buildCalleeInstCtx_monoEnv hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        [1] [dtU32Resolved] hResTys hShAll [] [trSpecU32]
      simp only [InstCtx.resolvePoly?, hpc_bundle]
      rw [hmono]
      unfold MiniRust.Poly.resolvePoly?
      rw [getPolyTy?_0]; rfl
    have hrl0 : TyApp.resolveList? X86_64 pc κ_callee [.base 0] true 64 = .ok [dtU32Resolved] := by
      simp [TyApp.resolveList?, TyApp.resolve?, htyArgs]; rfl
    have htrs0 : TyApp.resolveTraitArgs? X86_64 pc κ_callee [.clause 0] = .ok [.Impl 0 [] [] []] := by
      simp [TyApp.resolveTraitArgs?, TraitArg.resolve?]; rfl
    unfold shrValPlace
    rw [hof0]
    rw [evalTyAppPreds_poly_shrPlace_typeVar κ_callee hres0 hrl0 htrs0
      (by rw [hpc_bundle]; exact getPolyTy?_0) rfl γt 1 ⟨p, true⟩ v]
    rw [evalTyAppPreds_shrPlace]
    unfold evalShrPlace
    simp only [htyArgs, List.getElem?_cons_zero]
    rw [evalPolyTySem_shrPlace]; rfl
  · have hmono := buildCalleeInstCtx_monoEnv hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [1] [dtU32Resolved] hResTys hShAll [] [trSpecU32]
    have hkey : polyTraitTbl.fnOfKey { funId := 1, env := κ_callee.monoEnv } = some ⟨mkName 1⟩ := by
      rw [hmono]
      simp only [trSpecU32, List.map]
      cbv
    have hfn : pc.env.prog.functions.get ⟨mkName 1⟩ = some dtCallMethodU32MonoFn := by
      rw [hpc_prog]; rfl
    unfold lfn_spec lfn_wp live_fn_wp
    imodintro
    iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    cases args with
    | nil =>
      simp only [callMethodPolySpec, htyArgs]
      iintro %_ ⟨Hpre, _⟩ _ _ _ _; iexfalso; iexact Hpre
    | cons a rest =>
      cases rest with
      | cons _ _ =>
        simp only [callMethodPolySpec, htyArgs]
        iintro %_ ⟨Hpre, _⟩ _ _ _ _; iexfalso; iexact Hpre
      | nil =>
        rcases a with ⟨mv, ty⟩
        simp only [callMethodPolySpec, htyArgs]
        iintro %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
        icases Hpre with ⟨%p, %v, %sz, %al, %hpre_pure, Hshr, #Hinb_p, _⟩
        ihave Hall := traitPolySpecs_verified pc sem TermPost hpc_bundle hpc_prog hfn_dom p
        ihave Hcall_spec := LAllPolyAndUnsafeSpecs_lookup_poly pc sem polyTraitTbl TermPost _
          (fun _ => none) (pspec := callMethodPolySpec pc sem (fun _ _ p' _ => iprop(⌜p' = p⌝ ∗ emp)))
          hval (funId := 1) rfl hkey hfn $$ Hall
        iunfold lfn_spec at Hcall_spec
        iunfold lfn_wp at Hcall_spec
        iunfold live_fn_wp at Hcall_spec
        iapply Hcall_spec $$ %γt %F %tid %callers %caller_fr %nb %ub
          %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %([(mv, ty)]) %callee_ret_ty %hp
          [Hshr Hpool] Hret Hargs Hdst
        · isplitr [Hpool]
          · simp only [callMethodPolySpec, htyArgs]
            iexists p, v, sz, al
            isplitr; · ipureintro; exact hpre_pure
            isplitl [Hshr]; · iexact Hshr
            isplitr; · iexact Hinb_p
            isplitr; · ipureintro; rfl
            itrivial
          · iexact Hpool
        · iintro %rv %caller_th' %hjmp ⟨Hpost, Hpool'⟩ Hdst_ret
          iapply Hcont $$ [] [Hpost Hpool'] Hdst_ret
          · ipureintro; exact hjmp
          · irevert Hpost
            simp only [callMethodPolySpec, htyArgs]
            iintro Hpost
            isplitr [Hpool']
            · icases Hpost with ⟨%rn, %p', %v', %hpost_pure, Hshr', _⟩
              iexists rn, p', v'
              isplitr; · ipureintro; exact hpost_pure
              isplitl [Hshr']; · iexact Hshr'
              itrivial
            · iexact Hpool'

private theorem resolve?_u32_ofPoly_withNst {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpc_bundle : pc.bundle = polyTraitBundle) (nst allowPo : Bool) :
    TyApp.resolve? X86_64 pc (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem))
        ((TyApp.ofPoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) 1).withNst nst)
        allowPo 64 =
      .ok dtU32Resolved := by
  have hof1 : TyApp.ofPoly (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) 1 =
      .poly 1 [] [] [] := by
    simp [TyApp.ofPoly, InstCtx.empty]
  rw [hof1, TyApp.withNst_poly]
  cases nst
  · change TyApp.resolve? X86_64 pc InstCtx.empty (.polyNoTrees 1 [] [] []) allowPo 64 = .ok dtU32Resolved
    unfold TyApp.resolve? TyApp.resolveList? TyApp.resolveTraitArgs?
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [hpc_bundle]
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_1]
    rfl
  · change TyApp.resolve? X86_64 pc InstCtx.empty (.poly 1 [] [] []) allowPo 64 = .ok dtU32Resolved
    unfold TyApp.resolve? TyApp.resolveList? TyApp.resolveTraitArgs?
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [hpc_bundle]
    unfold MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_1]
    rfl

private theorem shrValPlace_empty_u32_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpc_bundle : pc.bundle = polyTraitBundle)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)) γt q p 1 v =
      iprop(∃ n : Int, ⌜v = .int n ∧ dtU32Int.canRepresent n = true⌝ ∗
        live_place_pts X86_64 pc.env p (.own q) (.Int n) dtU32Ty) := by
  let κ_caller := InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)
  have hof1 : TyApp.ofPoly κ_caller 1 = .poly 1 [] [] [] := by
    simp [TyApp.ofPoly, κ_caller, InstCtx.empty]
  have hres1 : TyApp.resolve? X86_64 pc κ_caller (.poly 1 [] [] []) false 64 = .ok dtU32Resolved := by
    have h := resolve?_u32_ofPoly_withNst (pc := pc) (sem := sem) hpc_bundle true false
    simpa [κ_caller, hof1] using h
  have hrl1 : TyApp.resolveList? X86_64 pc κ_caller [] true 64 = .ok [] := rfl
  have htrs1 : TyApp.resolveTraitArgs? X86_64 pc κ_caller [] = .ok [] := rfl
  unfold shrValPlace
  change (evalTyAppPreds κ_caller (TyApp.ofPoly κ_caller 1)).shrPlace γt q p v = _
  rw [hof1, evalTyAppPreds_shrPlace, evalShrPlace_poly]
  unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres1, hrl1, htrs1, hpc_bundle, getPolyTy?_1]
  rfl

/-- **Part 1 Transport via `buildCalleeInstCtx_shrValPlace_transport_of_noAlias`**:
    bridges the callee's generic `shrValPlace κ_callee γt 1 p 0 v` (`T`) to the caller's
    concrete `shrValPlace κ_caller γt 1 p 1 v` (`u32`) through a concrete `TraitArg.concrete`
    substitution (`trSub`) and `assocSub`, discharging `hdepth` via `TyApp.evalAliasDepthLe_typeVar`
    + `TyApp.evalAliasDepthLe_base` and bridging the `TypeVar` application via
    `evalTyAppPreds_poly_shrPlace_typeVar`. -/
theorem callMethod_shrValPlace_transport_u32 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (hpc_bundle : pc.bundle = polyTraitBundle)
    (hpc_prog : pc.env.prog = polyTraitProg)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    let κ_caller := InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)
    let hFuel : BundleFuelStable X86_64 pc.bundle := by rw [hpc_bundle]; exact polyTrait_bundleFuelStable
    let hres_u32 : κ_caller.resolvePoly? 1 false 64 = .ok dtU32Resolved := by
      simp only [InstCtx.resolvePoly?, κ_caller, hpc_bundle]
      unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_1]; rfl
    let hSh_u32 : ShareablePoly κ_caller 1 := polyTrait_shareable_u32 hpc_bundle
    let semU32 := evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller hres_u32 hSh_u32
    let trSpecU32 : TraitClauseSpec X86_64 GF pc :=
      TraitClauseSpec.build (.Impl 0 [] [] []) (hpc_prog ▸ dtImpl0Ref_wf)
        (by simp [LLBC.Poly.TraitRefAllTy])
        (fun aid => if aid == 0 then some semU32 else none)
        (polyTrait_trSpecU32_coherent hpc_bundle semU32 rfl)
        []
        (fun _ _ h => by cases h)
    let hResTys : [1].mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok [dtU32Resolved] := by
      simp only [List.mapM, List.mapM.loop, hres_u32, bind, Except.bind, Pure.pure, Except.pure]; rfl
    let hShAll : ∀ pty ∈ ([1] : List PolyTyId), ShareablePoly κ_caller pty := by
      intro pty hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rw [hp]; exact hSh_u32
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      [1] [dtU32Resolved] hResTys hShAll [] [trSpecU32]
    shrValPlace κ_callee γt 1 p 0 v ⊣⊢@{IProp GF} shrValPlace κ_caller γt 1 p 1 v := by
  intro κ_caller hFuel hres_u32 hSh_u32 semU32 trSpecU32 hResTys hShAll κ_callee
  let trSub : List (TraitArg TyApp) := [.concrete (.Impl 0 [] [] []) [(0, TyApp.ofPoly κ_caller 1)]]
  let assocSub : Nat → Nat → Option TyApp :=
    fun c a => if c == 0 && a == 0 then some (TyApp.ofPoly κ_caller 1) else none
  have hof1 : TyApp.ofPoly κ_caller 1 = .poly 1 [] [] [] := by
    simp [TyApp.ofPoly, κ_caller, InstCtx.empty]
  have hrl1 : TyApp.resolveList? X86_64 pc κ_caller [] true 64 = .ok [] := rfl
  have htrs1 : TyApp.resolveTraitArgs? X86_64 pc κ_caller [] = .ok [] := rfl
  have htyNoAlias : ∀ pty ∈ ([1] : List PolyTyId),
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true := by
    intro pty hp
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    subst hp
    rw [hof1, hpc_bundle]
    unfold TyApp.aliasDepthLe
    rw [getPolyTy?_1]
  have htrLen : [trSpecU32].length = trSub.length := rfl
  have htr : ∀ (c : Nat) (s : TraitClauseSpec X86_64 GF pc) (ta : TraitArg TyApp),
      ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc))[c]? = some s →
      trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef := by
    intro c s ta hs hta
    cases c with
    | zero =>
      dsimp only [trSub] at hta
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs hta
      subst hs hta
      rfl
    | succ c' => simp at hs
  have hassoc : ∀ (c aid : Nat), c < ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc)).length →
      match assocSub c aid with
      | some a =>
        ∃ I, ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc))[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? X86_64 pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc))[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True := by
    intro c aid hc
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    cases aid with
    | zero =>
      dsimp only [assocSub, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      refine ⟨semU32, rfl, fun allowPo => ?_⟩
      have hres_app : TyApp.resolve? X86_64 pc κ_caller (TyApp.ofPoly κ_caller 1) allowPo 64 =
          .ok dtU32Resolved := by
        have h := resolve?_u32_ofPoly_withNst (pc := pc) (sem := sem) hpc_bundle true allowPo
        simpa [κ_caller, hof1] using h
      rw [hres_app]
      rfl
    | succ aid' =>
      dsimp only [assocSub]
      have hne : ((0 == 0 && (aid' + 1 == 0)) = false) := by simp
      rw [hne]
      trivial
  have hassocPreds : ∀ (c aid : Nat), c < ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc)).length →
      match assocSub c aid with
      | some a =>
        ∃ I, ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc))[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc))[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True := by
    intro c aid hc
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    cases aid with
    | zero =>
      dsimp only [assocSub, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact ⟨semU32, rfl, evalPolyTySem_preds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller hres_u32 hSh_u32⟩
    | succ aid' =>
      dsimp only [assocSub]
      have hne : ((0 == 0 && (aid' + 1 == 0)) = false) := by simp
      rw [hne]
      trivial
  have hassocNoAlias : ∀ c aid a, c < ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc)).length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true := by
    intro c aid a hc ha
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    cases aid with
    | zero =>
      dsimp only [assocSub] at ha
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at ha
      subst ha
      exact htyNoAlias 1 List.mem_cons_self
    | succ aid' =>
      dsimp only [assocSub] at ha
      have hne : ((0 == 0 && (aid' + 1 == 0)) = false) := by simp
      rw [hne] at ha
      cases ha
  have hassoc_err : ∀ (aid' : Nat),
      TyApp.resolve? X86_64 pc κ_callee (.assoc 0 (aid' + 1)) false 64 =
        .error s!"missing assoc type {aid' + 1} on trait clause 0" := by
    intro aid'
    unfold TyApp.resolve?
    have htr0 : κ_callee.traitArgs[0]? = some trSpecU32 := rfl
    rw [htr0]
    dsimp only [Option.bind, trSpecU32, TraitClauseSpec.build, TraitClauseSpec.assocSem]
    have hne : ((aid' + 1 == 0) = false) := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, toString]
    rw [show Nat.repr 0 = "0" from rfl]
    simp only [String.append_assoc]
    rfl
  have hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly 0 ((List.range ([1] : List PolyTyId).length).map .base) []
        ((List.range ([trSpecU32] : List (TraitClauseSpec X86_64 GF pc)).length).map .clause))
      0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true := by
    rw [hpc_bundle]
    rw [TyApp.evalAliasDepthLe_typeVar polyTraitBundle 0 _ [] _ 0 _ 64 0 0 getPolyTy?_0]
    simp [TyApp.evalAliasDepthLe_base]
  have htr_transport := buildCalleeInstCtx_shrValPlace_transport_of_noAlias
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller [1] [dtU32Resolved] hResTys hShAll
    [] [trSpecU32] trSub assocSub htyNoAlias htrLen htr hassoc hassocPreds hassocNoAlias
    ?_ ?_ 0 hdepth γt 1 p v
  · have hres_u32_t : TyApp.resolve? X86_64 pc κ_caller (TyApp.ofPoly κ_caller 1) true 64 =
        .ok dtU32Resolved := by
      have h := resolve?_u32_ofPoly_withNst (pc := pc) (sem := sem) hpc_bundle true true
      simpa [κ_caller, hof1] using h
    have hrl_p : TyApp.resolveList? X86_64 pc κ_caller
        ([1].map (TyApp.ofPoly κ_caller)) true 64 = .ok [dtU32Resolved] := by
      simp only [List.map_cons, List.map_nil, TyApp.resolveList?]
      rw [hres_u32_t]
      rfl
    have htrs_p : TyApp.resolveTraitArgs? X86_64 pc κ_caller trSub = .ok [.Impl 0 [] [] []] := by
      simp [trSub, TyApp.resolveTraitArgs?, TraitArg.resolve?]; rfl
    have hpoly0_res : TyApp.resolve? X86_64 pc κ_caller
        (.poly 0 ([1].map (TyApp.ofPoly κ_caller)) [] trSub) false 64 = .ok dtU32Resolved := by
      unfold TyApp.resolve?
      dsimp only [bind, Except.bind]
      rw [hrl_p, htrs_p]
      dsimp only
      rw [hpc_bundle]
      rw [resolvePoly?_0_step _ _ 63]
      unfold MiniRust.Poly.resolvePoly?
      rw [getPolyTy?_0]
      rfl
    have htv := evalTyAppPreds_poly_shrPlace_typeVar κ_caller hpoly0_res hrl_p htrs_p
      (by rw [hpc_bundle]; exact getPolyTy?_0) rfl γt 1 p v
    rw [htv] at htr_transport
    exact htr_transport
  · intro _ c ta aid hc hta
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    dsimp only [trSub] at hta
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hta
    subst hta
    cases aid with
    | zero =>
      dsimp only
      have hres_f : TyApp.resolve? X86_64 pc κ_caller (.polyNoTrees 1 [] [] []) false 64 =
          .ok dtU32Resolved := by
        have h := resolve?_u32_ofPoly_withNst (pc := pc) (sem := sem) hpc_bundle false false
        simpa [κ_caller, hof1] using h
      have hres_t : TyApp.resolve? X86_64 pc κ_caller (.poly 1 [] [] []) false 64 =
          .ok dtU32Resolved := by
        have h := resolve?_u32_ofPoly_withNst (pc := pc) (sem := sem) hpc_bundle true false
        simpa [κ_caller, hof1] using h
      refine ⟨rfl, ?_, ?_⟩
      · intro nst
        rw [hof1]
        cases nst
        · simp only [TyApp.withNst_poly, TyApp.polyWith_false, hres_f, hres_t]
        · simp only [TyApp.withNst_poly, TyApp.polyWith_true]
      · intro nst v' mv af _
        rw [hof1]
        cases nst
        · have heq : concretizesApp κ_caller (.polyNoTrees 1 [] [] []) v' mv af =
              concretizesApp κ_caller (.poly 1 [] [] []) v' mv af := by
            unfold concretizesApp concretizesPolyApp
            simp only [TyApp.polyWith_false, TyApp.polyWith_true, hres_f, hres_t, hrl1, htrs1,
              hpc_bundle, getPolyTy?_1]
          simp only [TyApp.withNst_poly, TyApp.polyWith_false]
          rw [heq]
          exact .rfl
        · simp only [TyApp.withNst_poly, TyApp.polyWith_true]
          exact .rfl
    | succ aid' =>
      have hnone : (([(0, TyApp.ofPoly κ_caller 1)] : List (Nat × TyApp)).find? (·.1 == aid' + 1)).map (·.2) = none := by
        simp [List.find?]
      dsimp only
      rw [hnone]
      refine ⟨?_, ?_⟩
      · intro rty _ _ hok
        rw [hassoc_err aid'] at hok
        cases hok
      · intro rty _ hdisj
        rcases hdisj with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ |
          ⟨implId, _, _, _, timpl, assocPolyTy, _, _, _, _, _, h, htimpl, hfind, _⟩
        · cases h
        · cases h
        · cases h
          rw [hpc_bundle, findTraitImpl?_0] at htimpl
          cases htimpl
          simp [List.find?] at hfind
  · intro _ c ta aid hc hta
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    dsimp only [trSub] at hta
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hta
    subst hta
    cases aid with
    | zero =>
      dsimp only
      have hres_f : TyApp.resolve? X86_64 pc κ_caller (.polyNoTrees 1 [] [] []) false 64 =
          .ok dtU32Resolved := by
        have h := resolve?_u32_ofPoly_withNst (pc := pc) (sem := sem) hpc_bundle false false
        simpa [κ_caller, hof1] using h
      have hres_t : TyApp.resolve? X86_64 pc κ_caller (.poly 1 [] [] []) false 64 =
          .ok dtU32Resolved := by
        have h := resolve?_u32_ofPoly_withNst (pc := pc) (sem := sem) hpc_bundle true false
        simpa [κ_caller, hof1] using h
      refine ⟨?_, ?_, ?_⟩
      · intro nst γt' v' af _
        rw [hof1]
        cases nst
        · have heq : evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (.polyNoTrees 1 [] [] []) γt' v' af =
              evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (.poly 1 [] [] []) γt' v' af := by
            unfold evalOwnNoAddr evalOwnNoAddrPoly
            simp only [TyApp.polyWith_false, TyApp.polyWith_true]
            rw [hres_f, hres_t, hrl1, htrs1, hpc_bundle, getPolyTy?_1]
          simp only [TyApp.withNst_poly, TyApp.polyWith_false]
          rw [heq]
          exact .rfl
        · simp only [TyApp.withNst_poly, TyApp.polyWith_true]
          exact .rfl
      · intro nst γt' p' v' af _
        rw [hof1]
        cases nst
        · have heq : evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (.polyNoTrees 1 [] [] []) γt' p' v' af =
              evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (.poly 1 [] [] []) γt' p' v' af := by
            unfold evalOwnPlace evalOwnPlacePoly
            simp only [TyApp.polyWith_false, TyApp.polyWith_true]
            rw [hres_f, hres_t, hrl1, htrs1, hpc_bundle, getPolyTy?_1]
          simp only [TyApp.withNst_poly, TyApp.polyWith_false]
          rw [heq]
          exact .rfl
        · simp only [TyApp.withNst_poly, TyApp.polyWith_true]
          exact .rfl
      · intro nst γt' q' p' v' af _
        rw [hof1]
        cases nst
        · have heq : evalShrPlace κ_caller (evalTyAppPreds κ_caller) (.polyNoTrees 1 [] [] []) γt' q' p' v' af =
              evalShrPlace κ_caller (evalTyAppPreds κ_caller) (.poly 1 [] [] []) γt' q' p' v' af := by
            unfold evalShrPlace evalShrPlacePoly
            simp only [TyApp.polyWith_false, TyApp.polyWith_true]
            rw [hres_f, hres_t, hrl1, htrs1, hpc_bundle, getPolyTy?_1]
          simp only [TyApp.withNst_poly, TyApp.polyWith_false]
          rw [heq]
          exact .rfl
        · simp only [TyApp.withNst_poly, TyApp.polyWith_true]
          exact .rfl
    | succ aid' =>
      have hnone : (([(0, TyApp.ofPoly κ_caller 1)] : List (Nat × TyApp)).find? (·.1 == aid' + 1)).map (·.2) = none := by
        simp [List.find?]
      dsimp only
      rw [hnone]
      refine ⟨?_, ?_, ?_⟩
      · intro rty _ _ _ hok; rw [hassoc_err aid'] at hok; cases hok
      · intro rty _ _ _ _ hok; rw [hassoc_err aid'] at hok; cases hok
      · intro rty _ _ _ _ hok; rw [hassoc_err aid'] at hok; cases hok

/-- **Part 1 Generic Direct Call Verification (`lcfg_call_poly_direct_uninit`)**:
    verifies `dtPolyMainMonoFn` (`polyTraitBundle` funId 3 `poly_main`) bb0's polymorphic direct
    call `.Call (.Fun { funId := 1, typeArgs := [1], constArgs := [], traitRefs := [1] }) ...`
    explicitly against `κ_callee := buildCalleeInstCtx ...` using
    `resolveCalleeFull?_fun_of_buildCalleeInstCtx`, `traitPolySpecs_verified`, and
    `callMethod_shrValPlace_transport_u32`. -/
theorem polyMain_call_callMethod_u32_step {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (arg_id ret_id : AllocId) (arg_ba ret_ba : Int) (arg_sz ret_sz : Size) (arg_al ret_al : Align)
    (p : MrPtr) (v : LLBCVal)
    (hpc_bundle : pc.bundle = polyTraitBundle)
    (hpc_prog : pc.env.prog = polyTraitProg)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (hfn_dom1 : ∃ fnPtr1 : MrThinPtr, FnPtrDomValid pc.env ⟨mkName 1⟩ fnPtr1)
    (hfn_dom2 : ∃ fnPtr2 : MrThinPtr, FnPtrDomValid pc.env ⟨mkName 2⟩ fnPtr2)
    (hfr_func : caller_fr.func = dtPolyMainMonoFn)
    (hfr_nb : caller_fr.next_block = ⟨mkName 0⟩)
    (hfr_ns : caller_fr.next_stmt = 5) :
    let κ_caller := InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := sem)
    let self : Thread (BasicMem X86_64) :=
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    localPlace X86_64 caller_fr 2 arg_id arg_ba (.Ptr dtU32RefPtrTy) arg_sz arg_al ∗
    localPlace X86_64 caller_fr 3 ret_id ret_ba dtU32Ty ret_sz ret_al ∗
    live_place_pts X86_64 pc.env (stackPlace arg_id arg_ba) (.own 1) (.Ptr p) (.Ptr dtU32RefPtrTy) ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace ret_id ret_ba) (.own 1) dtU32Ty ∗
    shrValPlace κ_caller γt 1 ⟨p, true⟩ 1 v ∗
    live_place_inbounds X86_64 ⟨p, true⟩ dtSz4 ∗
      (∀ (n : Int) (caller_th' : Thread (BasicMem X86_64)),
      ⌜self.jumpToBlock ⟨mkName 1⟩ = .ret caller_th'⌝ -∗
      ⌜dtU32Int.canRepresent n = true⌝ -∗
      live_place_pts X86_64 pc.env (stackPlace arg_id arg_ba) (.own 1) (.Ptr p) (.Ptr dtU32RefPtrTy) -∗
      live_place_pts X86_64 pc.env (stackPlace ret_id ret_ba) (.own 1) (.Int n) dtU32Ty -∗
      shrValPlace κ_caller γt 1 ⟨p, true⟩ 1 v -∗
      LCfgWP κ_caller γt γf TermPost tid F exits caller_th') ⊢@{IProp GF}
    LCfgWP κ_caller γt γf TermPost tid F exits self := by
  intro κ_caller self
  obtain ⟨fnPtr1, hfn_ptr1⟩ := hfn_dom1
  let hFuel : BundleFuelStable X86_64 pc.bundle := by rw [hpc_bundle]; exact polyTrait_bundleFuelStable
  let hres_u32 : κ_caller.resolvePoly? 1 false 64 = .ok dtU32Resolved := by
    simp only [InstCtx.resolvePoly?, κ_caller, hpc_bundle]
    unfold MiniRust.Poly.resolvePoly?; rw [getPolyTy?_1]; rfl
  let hSh_u32 : ShareablePoly κ_caller 1 := polyTrait_shareable_u32 hpc_bundle
  let semU32 := evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller hres_u32 hSh_u32
  let trSpecU32 : TraitClauseSpec X86_64 GF pc :=
    TraitClauseSpec.build (.Impl 0 [] [] []) (hpc_prog ▸ dtImpl0Ref_wf)
      (by simp [LLBC.Poly.TraitRefAllTy])
      (fun aid => if aid == 0 then some semU32 else none)
      (polyTrait_trSpecU32_coherent hpc_bundle semU32 rfl)
      []
      (fun _ _ h => by cases h)
  let hResTys : [1].mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok [dtU32Resolved] := by
    simp only [List.mapM, List.mapM.loop, hres_u32, bind, Except.bind, Pure.pure, Except.pure]; rfl
  let hShAll : ∀ pty ∈ ([1] : List PolyTyId), ShareablePoly κ_caller pty := by
    intro pty hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rw [hp]; exact hSh_u32
  let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
    [1] [dtU32Resolved] hResTys hShAll [] [trSpecU32]
  have htyArgs : κ_callee.tyArgs = [semU32] := by
    rcases pc with ⟨bundle, env, h1, h2, h3, h4⟩
    dsimp only at hpc_bundle
    subst bundle
    exact buildCalleeInstCtx_u32_tyArgs_aux env h1 h2 h3 h4 sem hFuel hSemPredsWf hSemOwnWf hShareWf
      hres_u32 hSh_u32 hResTys hShAll [trSpecU32]
  let CallGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → MrPtr → LLBCVal → IProp GF :=
    fun _ _ _ v' => iprop(⌜v' = v⌝)
  let pspecCall := callMethodPolySpec pc sem
    (fun κ γt p' v' => iprop(⌜p' = p⌝ ∗ CallGuard κ γt p' v'))
  have hval : pspecCall.validInst κ_callee := by
    refine ⟨semU32, trSpecU32, semU32, htyArgs, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro v'
      rw [evalPolyTySem_unshareMask]
      exact polyTrait_unshareMask_u32 hShareWf hpc_bundle v'
    · intro v'
      rw [evalPolyTySem_unshareSteps]
      exact unshareStepsPoly_eq_zero_of_shareStepsZero κ_caller InstCtx.empty_shareStepsZero 1 v'
    · intro v'
      rw [evalPolyTySem_shareSteps]
      exact shareStepsPoly_eq_zero_of_shareStepsZero κ_caller InstCtx.empty_shareStepsZero 1 v'
  have htr1 : resolveTraitRef? X86_64 pc.bundle κ_caller.monoEnv 1 = .ok (.Impl 0 [] [] []) := by
    rw [hpc_bundle, resolveTraitRef?_polyTraitBundle_step _ 1 62]
    unfold MiniRust.Poly.resolveTraitRef?
    rw [getTraitRefDef?_1]
    rfl
  have htr_res : ([1] : List TraitRefId).mapM (resolveTraitRef? X86_64 pc.bundle κ_caller.monoEnv) =
      .ok ([trSpecU32].map (·.resolvedRef)) := by
    simp only [List.mapM, List.mapM.loop, List.map, htr1]
    rfl
  have hres_call : resolveCalleeFull? X86_64 pc.bundle κ_caller.monoEnv
      (.Fun { funId := 1, typeArgs := [1], constArgs := [], traitRefs := [1] }) =
      .ok (.mono { funId := 1, env := κ_callee.monoEnv }) :=
    resolveCalleeFull?_fun_of_buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      { funId := 1, typeArgs := [1], constArgs := [], traitRefs := [1] }
      [dtU32Resolved] hResTys hShAll [] [trSpecU32] rfl htr_res
  have hmono := buildCalleeInstCtx_monoEnv hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
    [1] [dtU32Resolved] hResTys hShAll [] [trSpecU32]
  have hkey : polyTraitTbl.fnOfKey { funId := 1, env := κ_callee.monoEnv } = some ⟨mkName 1⟩ := by
    rw [hmono]
    simp only [trSpecU32, List.map]
    cbv
  have hfn_call : pc.env.prog.functions.get ⟨mkName 1⟩ = some dtCallMethodU32MonoFn := by
    rw [hpc_prog]; rfl
  have hci : CalleeInst X86_64 pc.bundle pc.env.prog polyTraitTbl κ_caller.monoEnv
      (.Fun { funId := 1, typeArgs := [1], constArgs := [], traitRefs := [1] }) (some ⟨mkName 1⟩) :=
    .mono _ { funId := 1, env := κ_callee.monoEnv } ⟨mkName 1⟩ dtCallMethodU32MonoFn hres_call hkey hfn_call
  let blk0 : BasicBlock := {
    statements := [
      .StorageLive ⟨mkName 1⟩,
      .Assign (.Local ⟨mkName 1⟩) (.Constant (.Int 42) dtU32Ty),
      .StorageLive ⟨mkName 2⟩,
      .Assign (.Local ⟨mkName 2⟩) (.AddrOf (.Local ⟨mkName 1⟩) dtU32RefPtrTy),
      .StorageLive ⟨mkName 3⟩
    ]
    terminator := .Call (.Constant (.FnPointer ⟨mkName 1⟩) (.Ptr .FnPtr)) .Rust
      [.ByValue (.Load (.Local ⟨mkName 2⟩))] (.Local ⟨mkName 3⟩) (some ⟨mkName 1⟩) none
    kind := .Regular
  }
  have hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk0 := by
    rw [hfr_func, hfr_nb]; rfl
  have hstmts : (caller_fr.next_stmt == blk0.statements.len) = true := by
    rw [hfr_ns]; rfl
  have hwf_cm : Function.Wf X86_64 dtCallMethodU32MonoFn pc.env.prog ∧
      Function.localsValidSize X86_64 dtCallMethodU32MonoFn = true := by
    have hok := function_wf_of_initOk (by rw [hpc_prog]; exact polyTraitProg_initOk) hfn_call
    exact ⟨hok.1, hok.2⟩
  iintro ⟨#Hloc2, #Hloc3, Harg2_pts, Hret3_uninit, Hshr, #Hinb_p, Hcont⟩
  iapply (lcfg_call_poly_direct_uninit polyTrait_widePtrWf κ_caller κ_callee γt γf TermPost tid exits
    callers caller_fr up blk0 polyTraitTbl
    (polyTraitSpecs pc sem
      (fun _ p' _ => iprop(⌜p' = p⌝))
      (fun κ γt p' v' => iprop(⌜p' = p⌝ ∗ CallGuard κ γt p' v')))
    (fun _ => none)
    1 [1] [] [1] ⟨mkName 1⟩ .Rust [.ByValue (.Load (.Local ⟨mkName 2⟩))] (.Local ⟨mkName 3⟩)
    ⟨mkName 1⟩ none pspecCall hval fnPtr1 _
    hbb hstmts rfl hci hres_call rfl hfn_ptr1 .rfl)
  inext
  isplitr
  · iapply (traitPolySpecs_verified pc sem TermPost hpc_bundle hpc_prog hfn_dom2 p CallGuard)
  have hcur : self.curFrame = .ret caller_fr := Thread.curFrame_append_singleton ..
  ihave Hl3 := lplace_local κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid
    self caller_fr 3 ret_id ret_ba dtU32Ty ret_sz ret_al hcur $$ Hloc3
  iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [Harg2_pts Hret3_uninit Hshr Hcont] Hl3
  iintro %pl3 %ty3 ⟨%hpl3, %hty3⟩
  subst hpl3 hty3
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Hret3_uninit]; · iexact Hret3_uninit
  icases live_place_pts_extract_valid pc.env (stackPlace arg_id arg_ba) (.own 1)
    (.Ptr p) (.Ptr dtU32RefPtrTy) $$ Harg2_pts with ⟨Harg2_pts, #Hptr_valid⟩
  have hptr_facts : iprop(val_valid X86_64 pc.env (.Ptr p) (.Ptr dtU32RefPtrTy)) ⊢@{IProp GF}
      ⌜SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        p.metadata = none⌝ := by
    iintro Hv
    iunfold val_valid at Hv
    iunfold ptr_valid at Hv
    icases Hv with ⟨%hinb, %hmeta, _⟩
    ipureintro
    refine ⟨hinb, ?_⟩
    cases hm : p.metadata
    · rfl
    · rw [hm] at hmeta; cases hmeta
  icases hptr_facts $$ Hptr_valid with %⟨hinb_addr, hmeta_none⟩
  irevert Hshr
  rw [shrValPlace_empty_u32_eq hpc_bundle]
  iintro ⟨%n, %⟨hv_eq, hcan⟩, Hp_pts⟩
  subst hv_eq
  ihave Harg_w := dt_eval_load_ref_u32_arg κ_caller γt γf TermPost tid
    self caller_fr 2 arg_id arg_ba arg_sz arg_al p 1 n hcur hmeta_none
    $$ Hloc2 Harg2_pts Hp_pts Hinb_p
  iapply (LArgListWP_wand κ_caller γt γf (threadWP pc.env TermPost) tid) $$ [Hcont] Harg_w
  iintro %evalArgs ⟨%heval, Harg2_pts', Hp_pts'⟩
  subst heval
  iexists dtCallMethodU32MonoFn, dtU32Ty
  isplitr
  · ipureintro
    refine ⟨hfn_call, hwf_cm.1, hwf_cm.2, rfl, rfl, by cbv, rfl, ?_⟩
    intro loc cval cty hmem
    simp only [dtCallMethodU32MonoFn, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    cases hmem
    exact ⟨.Ptr dtU32RefPtrTy, rfl, by cbv, dtU32RefPtrTy_wf pc.env.prog⟩
  isplitr
  · simp only [listSep]
    isplitr; · iexact Hptr_valid
    itrivial
  isplitl [Hp_pts']
  · simp only [pspecCall, callMethodPolySpec, htyArgs, CallGuard]
    iexists p, (.int n), dtSz4, dtAl4
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, hmeta_none, hinb_addr, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [LLBCVal.isDeepFreezeVal, LLBCVal.hasNoLoans, LLBCVal.hasNoBot,
          LLBCVal.hasOuterLoan, LLBCVal.hasNoOuterUnsafeCell]
    isplitl [Hp_pts']
    · iapply (callMethod_shrValPlace_transport_u32 pc sem hpc_bundle hpc_prog
        hSemPredsWf hSemOwnWf hShareWf γt ⟨p, true⟩ (.int n)).mpr
      rw [shrValPlace_empty_u32_eq hpc_bundle]
      iexists n
      isplitr; · ipureintro; exact ⟨rfl, hcan⟩
      iexact Hp_pts'
    isplitr; · iexact Hinb_p
    ipureintro; exact ⟨rfl, rfl⟩
  iintro %ret_val %caller_th' %hjmp Hpost Hret3_live
  irevert Hpost
  simp only [pspecCall, callMethodPolySpec, htyArgs, CallGuard]
  iintro ⟨%rn, %rp, %rv', %⟨rfl, hcan_ret⟩, Hshr_ret, %hrp_eq, %hrv_eq⟩
  subst rp rv'
  ihave Hshr_caller := (callMethod_shrValPlace_transport_u32 pc sem hpc_bundle hpc_prog
    hSemPredsWf hSemOwnWf hShareWf γt ⟨p, true⟩ (.int n)).mp $$ Hshr_ret
  irevert Hshr_caller
  rw [shrValPlace_empty_u32_eq hpc_bundle]
  iintro Hshr_caller
  iapply Hcont $$ [] [] Harg2_pts' Hret3_live Hshr_caller
  · ipureintro; exact hjmp
  · ipureintro; exact hcan_ret

end Part1PolyTraitStatic

/-! ## Section 3 (Part 2): `dyn Trait` VTable Dispatch & `callDynByVal` -/

section Part2DynTraitVTable

def dtDynTraitName : TraitName := ⟨mkName 0⟩
def dtDynMethodName : TraitMethodName := ⟨mkName 0⟩
def dtVt0Name : VTableName := ⟨mkName 0⟩

def dtDynTraitPointee : PointeeInfo where
  layout := .TraitObject dtDynTraitName
  inhabited := true
  freeze := true
  unpin := true
  unsafe_cells := .TraitObject

def dtVTDynRefPtrTy : PtrType := .Ref .Immutable dtDynTraitPointee
def dtDynRawVoidPtrTy : PtrType := .Raw .None
def dtDynVtPtrTy : PtrType := .VTablePtr dtDynTraitName

/-- Concrete implementation `impl_fn(self: *const ()) -> u32` (`⟨mkName 1⟩`). -/
def dtDynImplFn : Function where
  locals := SpecMap.mk
    [(⟨mkName 0⟩, dtU32Ty),
     (⟨mkName 1⟩, .Ptr dtDynRawVoidPtrTy)]
  args := [⟨mkName 1⟩]
  ret := ⟨mkName 0⟩
  blocks := SpecMap.mk
    [(⟨mkName 0⟩, {
      statements :=
        [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) dtU32Ty))]
      terminator := .Return
      kind := .Regular
    })]
  start := ⟨mkName 0⟩
  calling_convention := .Rust
  implicit_writes := false

/-- Vtable `vt0` mapping `method0 ↦ impl_fn` (`⟨mkName 1⟩`) for `MyTrait`. -/
def dtVTable0 : VTable where
  trait_name := dtDynTraitName
  size := dtSz4
  align := dtAl4
  cells := []
  methods := SpecMap.mk [(dtDynMethodName, ⟨mkName 1⟩)]

/-- Dynamic dispatcher `dyn_dispatch(d: &dyn MyTrait) -> u32` (`⟨mkName 2⟩`):
    extracts `vt_ptr = GetMetadata(d)`, passes `GetThinPointer(d)` to
    `Call (.UnOp (.VTableMethodLookup method0) (Load vt_ptr))`, and returns the `u32`. -/
def dtDynDispatchFn : Function where
  locals := SpecMap.mk
    [(⟨mkName 0⟩, dtU32Ty),
     (⟨mkName 1⟩, .Ptr dtVTDynRefPtrTy),
     (⟨mkName 2⟩, .Ptr dtDynVtPtrTy)]
  args := [⟨mkName 1⟩]
  ret := ⟨mkName 0⟩
  blocks := SpecMap.mk
    [(⟨mkName 0⟩, {
      statements :=
        [.Assign (.Local ⟨mkName 0⟩) (.Constant (.Int 0) dtU32Ty),
         .StorageLive ⟨mkName 2⟩,
         .Assign (.Local ⟨mkName 2⟩) (.UnOp .GetMetadata (.Load (.Local ⟨mkName 1⟩)))]
      terminator := .Call (.UnOp (.VTableMethodLookup dtDynMethodName) (.Load (.Local ⟨mkName 2⟩)))
        .Rust [.ByValue (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩)))]
        (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    }),
     (⟨mkName 1⟩, {
      statements := [.StorageDead ⟨mkName 2⟩]
      terminator := .Return
      kind := .Regular
    })]
  start := ⟨mkName 0⟩
  calling_convention := .Rust
  implicit_writes := false

/-- `main() -> ()` (`⟨mkName 3⟩`): allocates `x = 42 : u32`, constructs `&dyn MyTrait` via
    `ConstructWidePointer`, calls `dyn_dispatch`, assumes `res == 42`, prints `"42\n"` via
    `PrintStdout`, frees all non-return locals via `StorageDead`, and returns `()`. -/
def dtDynMainFn : Function where
  locals := SpecMap.mk
    [(⟨mkName 0⟩, MiniRust.unitTy),
     (⟨mkName 1⟩, dtU32Ty),
     (⟨mkName 2⟩, .Ptr dtDynRawVoidPtrTy),
     (⟨mkName 3⟩, .Ptr dtVTDynRefPtrTy),
     (⟨mkName 4⟩, dtU32Ty),
     (⟨mkName 5⟩, .Bool)]
  args := []
  ret := ⟨mkName 0⟩
  blocks := SpecMap.mk
    [(⟨mkName 0⟩, {
      statements :=
        [.StorageLive ⟨mkName 1⟩,
         .Assign (.Local ⟨mkName 1⟩) (.Constant (.Int 42) dtU32Ty),
         .StorageLive ⟨mkName 2⟩,
         .Assign (.Local ⟨mkName 2⟩) (.AddrOf (.Local ⟨mkName 1⟩) dtDynRawVoidPtrTy),
         .StorageLive ⟨mkName 3⟩,
         .Assign (.Local ⟨mkName 3⟩)
           (.BinOp (.ConstructWidePointer dtVTDynRefPtrTy) (.Load (.Local ⟨mkName 2⟩))
             (.Constant (.VTablePointer dtVt0Name) (.Ptr dtDynVtPtrTy))),
         .StorageLive ⟨mkName 4⟩]
      terminator := .Call (.Constant (.FnPointer ⟨mkName 2⟩) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 3⟩))] (.Local ⟨mkName 4⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    }),
     (⟨mkName 1⟩, {
      statements :=
        [.StorageLive ⟨mkName 5⟩,
         .Assign (.Local ⟨mkName 5⟩)
           (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName 4⟩)) (.Constant (.Int 42) dtU32Ty))]
      terminator := .Intrinsic .Assume [.Load (.Local ⟨mkName 5⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 2⟩)
      kind := .Regular
    }),
     (⟨mkName 2⟩, {
      statements := []
      terminator := .Intrinsic .PrintStdout [.Load (.Local ⟨mkName 4⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 3⟩)
      kind := .Regular
    }),
     (⟨mkName 3⟩, {
      statements :=
        [.StorageDead ⟨mkName 5⟩,
         .StorageDead ⟨mkName 4⟩,
         .StorageDead ⟨mkName 3⟩,
         .StorageDead ⟨mkName 2⟩,
         .StorageDead ⟨mkName 1⟩]
      terminator := .Return
      kind := .Regular
    })]
  start := ⟨mkName 0⟩
  calling_convention := .Rust
  implicit_writes := false

/-- Concrete MiniRust `Program` for `dyn Trait` vtable dispatch + `PrintStdout`. -/
def dynDispatchProg : Program where
  functions := SpecMap.mk
    [(⟨mkName 0⟩, makeStartFunction ⟨mkName 3⟩),
     (⟨mkName 1⟩, dtDynImplFn),
     (⟨mkName 2⟩, dtDynDispatchFn),
     (⟨mkName 3⟩, dtDynMainFn)]
  globals := SpecMap.empty
  traits := SpecMap.mk [(dtDynTraitName, SpecSet.ofList [dtDynMethodName])]
  vtables := SpecMap.mk [(dtVt0Name, dtVTable0)]
  start := ⟨mkName 0⟩

theorem dynDispatchProg_initOk : dynDispatchProg.InitOk X86_64 = true := by cbv

private theorem dtDynImplFn_wf : Function.Wf X86_64 dtDynImplFn dynDispatchProg :=
  (function_wf_of_initOk dynDispatchProg_initOk (fnName := ⟨mkName 1⟩) (fn := dtDynImplFn) rfl).1

private theorem dtDynDispatchFn_wf : Function.Wf X86_64 dtDynDispatchFn dynDispatchProg :=
  (function_wf_of_initOk dynDispatchProg_initOk (fnName := ⟨mkName 2⟩) (fn := dtDynDispatchFn) rfl).1

private theorem dtDynMainFn_wf : Function.Wf X86_64 dtDynMainFn dynDispatchProg :=
  (function_wf_of_initOk dynDispatchProg_initOk (fnName := ⟨mkName 3⟩) (fn := dtDynMainFn) rfl).1

private theorem dtDynImplFn_validSize : dtDynImplFn.localsValidSize X86_64 = true :=
  (function_wf_of_initOk dynDispatchProg_initOk (fnName := ⟨mkName 1⟩) (fn := dtDynImplFn) rfl).2

private theorem dtDynDispatchFn_validSize : dtDynDispatchFn.localsValidSize X86_64 = true :=
  (function_wf_of_initOk dynDispatchProg_initOk (fnName := ⟨mkName 2⟩) (fn := dtDynDispatchFn) rfl).2

private theorem dtDynMainFn_validSize : dtDynMainFn.localsValidSize X86_64 = true :=
  (function_wf_of_initOk dynDispatchProg_initOk (fnName := ⟨mkName 3⟩) (fn := dtDynMainFn) rfl).2

private theorem dtVTDynRefPtrTy_wf :
    (MiniRust.Ty.Ptr dtVTDynRefPtrTy).Wf X86_64 dynDispatchProg := by
  cbv

private theorem dtDynRawVoidPtrTy_wf (prog : Program) :
    (MiniRust.Ty.Ptr dtDynRawVoidPtrTy).Wf X86_64 prog := by
  unfold MiniRust.Ty.Wf MiniRust.Ty.checkWf dtDynRawVoidPtrTy PtrType.checkWf
  rfl

private theorem dtDynVtPtrTy_wf :
    (MiniRust.Ty.Ptr dtDynVtPtrTy).Wf X86_64 dynDispatchProg := by
  cbv

private theorem dtUnitTy_wf (prog : Program) : MiniRust.unitTy.Wf X86_64 prog := by
  rw [MiniRust.Ty.Wf, MiniRust.Ty.checkWf.eq_def]
  rfl

private theorem dtBoolTy_wf (prog : Program) : MiniRust.Ty.Bool.Wf X86_64 prog := by
  unfold MiniRust.Ty.Wf MiniRust.Ty.checkWf
  rfl

private theorem dtUnitTy_layout :
    MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := by
  rfl

private theorem dtBoolTy_layout :
    MiniRust.Ty.Bool.layout? X86_64 = some (.Sized ⟨1⟩ Align.ONE) := by
  rfl

private theorem dtDynRawVoidPtrTy_layout :
    (MiniRust.Ty.Ptr dtDynRawVoidPtrTy).layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := by
  rfl

private theorem dtDynVtPtrTy_layout :
    (MiniRust.Ty.Ptr dtDynVtPtrTy).layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := by
  rfl

private theorem dtVTDynRefPtrTy_layout :
    (MiniRust.Ty.Ptr dtVTDynRefPtrTy).layout? X86_64 = some (.Sized ⟨16⟩ ⟨3⟩) := by
  rfl

/-- `LStmtWP` wrapper over `iwp_evalStatement_storageLive_live`. -/
private theorem dt_lstmt_storageLive {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (init : List (StackFrame (BasicMem X86_64)))
    (frame : StackFrame (BasicMem X86_64)) (loc : LocalName) (ty : MiniRust.Ty)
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

/-- `LStmtWP` wrapper over `iwp_evalStatement_storageDead_live`. -/
private theorem dt_lstmt_storageDead {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (init : List (StackFrame (BasicMem X86_64)))
    (frame : StackFrame (BasicMem X86_64)) (loc : LocalName) (ty : MiniRust.Ty)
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

/-- Return-step helper for `MiniRust.unitTy` returning `unitValue`. -/
private theorem dt_return_unit_live {hlc : HasLC} {GF : BundledGFunctors}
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
    (args : SpecList (MrValue × MiniRust.Ty))
    (hblk : callee_fr.func.blocks.get callee_fr.next_block = some blk)
    (hstmts : (callee_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : callee_fr.func.locals.get callee_fr.func.ret = some MiniRust.unitTy)
    (hperm : List.Perm callee_fr.locals.entries ((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip arg_ptrs))
    (hnodup : (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip arg_ptrs).map Prod.fst).Nodup)
    (hlen1 : callee_fr.func.args.length = args.length)
    (hlen2 : arg_ptrs.length = args.length)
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
  obtain ⟨pref, suff, hentries, hrest_perm⟩ := perm_cons_extract_middle hperm
  have hloc : callee_fr.locals.get callee_fr.func.ret = some ret_ptr :=
    specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_self ..)
  have hwf : MiniRust.unitTy.Wf X86_64 pc.env.prog := dtUnitTy_wf pc.env.prog
  have hno_unit : MiniRust.unitTy.hasNoSafePtrs = true := by
    unfold MiniRust.unitTy MiniRust.Ty.hasNoSafePtrs
    rw [MiniRust.Ty.hasNoSafePtrsFields.eq_def]
  have hderef : (emp : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
      langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _
    iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid
      pc.env unitValue MiniRust.unitTy hno_unit)
    unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid
    ipureintro; exact ⟨rfl, trivial⟩
  iintro ⟨Hret_tok, Hret_pts, Hargs, Hdst, Hcont⟩
  iapply (lcfg_return_live polyTrait_widePtrWf κ γt γf TermPost tid exits
    caller_fr callee_fr callers up blk nb ub caller_ret_ptr ret_ptr MiniRust.unitTy unitValue
    pref suff (iprop(emp)) hblk hstmts hterm hpop hret hloc hentries hwf hderef)
  isplitr; · itrivial
  isplitl [Hret_tok]
  · iexists hret_id, Size.ZERO, Align.ONE
    isplitr; · ipureintro; exact ⟨hret_prov, dtUnitTy_layout⟩
    iexact Hret_tok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hargs]
  · iapply (listSep_perm (live_local_slot_res X86_64 pc.env callee_fr.func) hrest_perm.symm)
    iapply (live_frame_args_pts_to_local_slot_res pc.env callee_fr callee_fr.func.args arg_ptrs args
      hlen1 hlen2) $$ Hargs
  isplitl [Hdst]; · iexact Hdst
  iintro _ Hpool' Hdst'
  iapply Hcont $$ [] Hpool' Hdst'
  · ipureintro
    exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb

/-- Spec for concrete vtable target `impl_fn(self: *const ()) -> u32`, parameterized over
    caller target location `p₀` and stored `u32` value `n₀`. -/
noncomputable def dtDynImplSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (p₀ : MrPtr) (n₀ : Int) : LFnSpec GF where
  Pre := fun _ args =>
    match args with
    | [(mv, ty)] =>
      iprop(⌜mv = .Ptr p₀ ∧ ty = .Ptr dtDynRawVoidPtrTy ∧ p₀.metadata = none ∧
        dtAl4.isAligned p₀.thin_pointer.addr = true ∧
        dtU32Int.canRepresent n₀ = true⌝ ∗
        live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n₀) dtU32Ty ∗
        live_place_inbounds X86_64 ⟨p₀, true⟩ dtSz4)
    | _ => iprop(⌜False⌝)
  Post := fun _ rv =>
    iprop(⌜rv = .Int n₀ ∧ dtU32Int.canRepresent n₀ = true⌝ ∗
      live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n₀) dtU32Ty)

/-- Spec for `dyn_dispatch(d: &dyn MyTrait) -> u32`, receiving a wide `&dyn MyTrait`
    pointer whose thin pointer is `p₀.thin_pointer` and whose vtable metadata resolves to
    `dtVTable0`. -/
noncomputable def dtDynDispatchSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (p₀ : MrPtr) (n₀ : Int) : LFnSpec GF where
  Pre := fun _ args =>
    match args with
    | [(mv, ty)] =>
      iprop(∃ (d_ptr : MrPtr) (vtPtr : MrThinPtr),
        ⌜mv = .Ptr d_ptr ∧ ty = .Ptr dtVTDynRefPtrTy ∧
          d_ptr.thin_pointer = p₀.thin_pointer ∧
          p₀.metadata = none ∧
          d_ptr.metadata = some (.VTablePointer vtPtr) ∧
          dtAl4.isAligned p₀.thin_pointer.addr = true ∧
          SpecInt.inBounds p₀.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
          SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok dtVTable0) ∧
          dtU32Int.canRepresent n₀ = true⌝ ∗
        live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n₀) dtU32Ty ∗
        live_place_inbounds X86_64 ⟨p₀, true⟩ dtSz4)
    | _ => iprop(⌜False⌝)
  Post := fun _ rv =>
    iprop(⌜rv = .Int n₀ ∧ dtU32Int.canRepresent n₀ = true⌝ ∗
      live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n₀) dtU32Ty)

/-- Function spec map for `impl_fn` (`⟨mkName 1⟩`) and `dyn_dispatch` (`⟨mkName 2⟩`). -/
noncomputable def dynDispatchSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (p₀ : MrPtr) (n₀ : Int) (fnName : FnName) : Option (LFnSpec GF) :=
  if fnName == ⟨mkName 1⟩ then some (dtDynImplSpec pc p₀ n₀)
  else if fnName == ⟨mkName 2⟩ then some (dtDynDispatchSpec pc p₀ n₀)
  else none

private theorem dtCheckAbi_rawVoidPtr :
    checkAbiCompatibility (.Ptr dtDynRawVoidPtrTy) (.Ptr dtDynRawVoidPtrTy) = .ret true := by
  rw [checkAbiCompatibility.eq_def]
  simp [dtDynRawVoidPtrTy, PtrType.metaKind]
  rfl

private theorem dtCheckAbi_u32 :
    checkAbiCompatibility dtU32Ty dtU32Ty = .ret true := by
  rw [checkAbiCompatibility.eq_def]
  simp [dtU32Ty]
  rfl

private theorem dt_val_valid_raw_none {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPtr)
    (hinb : SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hmeta : p.metadata = none) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr p) (.Ptr (.Raw .None)) := by
  iintro _
  unfold val_valid ptr_valid
  dsimp only [PtrType.metaKind, PtrType.safePointee]
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; rw [hmeta]; trivial
  itrivial

private theorem dt_specMap_remove_cons {K V : Type} [Ord K] (k ek : K) (ev : V)
    (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt =>
        let res := (SpecMap.mk tl).remove k
        (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem dt_specMap_insertOnly_cons {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem dt_specMap_remove_fresh_2 {V : Type} :
    ∀ (es : List (LocalName × V)),
      (∀ p ∈ es, p.1 = ⟨mkName 0⟩ ∨ p.1 = ⟨mkName 1⟩) →
      (SpecMap.mk es).remove ⟨mkName 2⟩ = (none, SpecMap.mk es)
  | [], _ => rfl
  | (ek, ev) :: tl, hmem => by
    have hgt : compare (⟨mkName 2⟩ : LocalName) ek = .gt := by
      rcases hmem (ek, ev) (List.mem_cons_self ..) with rfl | rfl <;> rfl
    rw [dt_specMap_remove_cons, hgt]
    dsimp only
    rw [dt_specMap_remove_fresh_2 tl (fun p hp => hmem p (List.mem_cons_of_mem _ hp))]

private theorem dt_specMap_insertOnly_remove_2 {V : Type} (v : V) :
    ∀ (es : List (LocalName × V)),
      (∀ p ∈ es, p.1 = ⟨mkName 0⟩ ∨ p.1 = ⟨mkName 1⟩) →
      ((SpecMap.mk es).insertOnly ⟨mkName 2⟩ v).remove ⟨mkName 2⟩ = (some v, SpecMap.mk es)
  | [], _ => rfl
  | (ek, ev) :: tl, hmem => by
    have hgt : compare (⟨mkName 2⟩ : LocalName) ek = .gt := by
      rcases hmem (ek, ev) (List.mem_cons_self ..) with rfl | rfl <;> rfl
    have h1 : ((SpecMap.mk ((ek, ev) :: tl)).insertOnly ⟨mkName 2⟩ v).entries =
        (ek, ev) :: ((SpecMap.mk tl).insertOnly ⟨mkName 2⟩ v).entries := by
      rw [dt_specMap_insertOnly_cons, hgt]
    have ih := dt_specMap_insertOnly_remove_2 v tl (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
    have h2 : (SpecMap.mk (((SpecMap.mk ((ek, ev) :: tl)).insertOnly ⟨mkName 2⟩ v).entries)).remove ⟨mkName 2⟩ =
        (some v, SpecMap.mk ((ek, ev) :: tl)) := by
      rw [h1, dt_specMap_remove_cons, hgt]
      dsimp only
      have ih' : (SpecMap.mk ((SpecMap.mk tl).insertOnly ⟨mkName 2⟩ v).entries).remove ⟨mkName 2⟩ =
          (some v, SpecMap.mk tl) := ih
      rw [ih']
    exact h2

/-- **Part 2 Core Verification**: verifies both `impl_fn` (raw pointer dereference) and
    `dyn_dispatch` (`GetMetadata`, `VTableMethodLookup`, `GetThinPointer`, and dynamic call via
    `CallCoreWP.lcfg_call_dyn_vtable_of_vtableFromPtr`) in `LAllFnSpecs` via `LAllFnSpecs_loeb`. -/
theorem dynDispatchSpecs_verified {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (hpc_prog : pc.env.prog = dynDispatchProg)
    (hfn_impl : ∃ implPtr : MrThinPtr,
      FnPtrDomValid pc.env ⟨mkName 1⟩ implPtr ∧
      SpecInt.inBounds implPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      implPtr.addr ≠ 0)
    (p₀ : MrPtr) (n₀ : Int) :
    ⊢@{IProp GF} LAllFnSpecs pc TermPost (dynDispatchSpecs pc p₀ n₀) := by
  let κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) := InstCtx.empty
  rcases hfn_impl with ⟨implPtr, ⟨hfn_impl_get, hfn_impl_inj⟩, hfn_inb_addr, hfn_nz⟩
  have hfn_impl_prog : pc.env.prog.functions.get ⟨mkName 1⟩ = some dtDynImplFn := by
    rw [hpc_prog]; rfl
  have hfn_disp_prog : pc.env.prog.functions.get ⟨mkName 2⟩ = some dtDynDispatchFn := by
    rw [hpc_prog]; rfl
  have hfn_impl_wf : Function.Wf X86_64 dtDynImplFn pc.env.prog :=
    hpc_prog ▸ dtDynImplFn_wf
  have hno_u32 : dtU32Ty.hasNoSafePtrs = true := by
    unfold dtU32Ty MiniRust.Ty.hasNoSafePtrs; rfl
  have hno_raw : (MiniRust.Ty.Ptr dtDynRawVoidPtrTy).hasNoSafePtrs = true := by
    unfold dtDynRawVoidPtrTy MiniRust.Ty.hasNoSafePtrs PtrType.safePointee; rfl
  have hno_vt : (MiniRust.Ty.Ptr dtDynVtPtrTy).hasNoSafePtrs = true := by
    unfold dtDynVtPtrTy MiniRust.Ty.hasNoSafePtrs PtrType.safePointee; rfl
  have hwf_raw : (MiniRust.Ty.Ptr dtDynRawVoidPtrTy).Wf X86_64 pc.env.prog :=
    dtDynRawVoidPtrTy_wf pc.env.prog
  have hwf_vt : (MiniRust.Ty.Ptr dtDynVtPtrTy).Wf X86_64 pc.env.prog :=
    hpc_prog ▸ dtDynVtPtrTy_wf
  have hwf_dyn : (MiniRust.Ty.Ptr dtVTDynRefPtrTy).Wf X86_64 pc.env.prog :=
    hpc_prog ▸ dtVTDynRefPtrTy_wf
  have hwf_u32 : dtU32Ty.Wf X86_64 pc.env.prog := dtU32Ty_wf pc.env.prog
  iapply (LAllFnSpecs_loeb pc TermPost (dynDispatchSpecs pc p₀ n₀))
  imodintro
  iintro #Hlater %fnName %func %spec ⟨%hfn, %hsp⟩
  -- Split `dynDispatchSpecs`: case `⟨mkName 1⟩` (`impl_fn`) vs `⟨mkName 2⟩` (`dyn_dispatch`).
  dsimp [dynDispatchSpecs] at hsp
  split at hsp
  · rename_i heq1; simp only [beq_iff_eq] at heq1; subst heq1; cases hsp
    have hfunc : func = dtDynImplFn := by
      have h' : pc.env.prog.functions.get ⟨mkName 1⟩ = some func := hfn
      rw [hfn_impl_prog] at h'; cases h'; rfl
    subst hfunc
    iapply (lfn_wp_of_LCfgWP_ctx κ0 TermPost dtDynImplFn _ (iprop(True)) ?_) $$ []
    · intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
        callee_ret_ty st up
      cases args with
      | nil => dsimp only [dtDynImplSpec]; iintro _ _ Hpre _ _ _ _; iexfalso; iexact Hpre
      | cons a rest =>
        cases rest with
        | cons _ _ => dsimp only [dtDynImplSpec]; iintro _ _ Hpre _ _ _ _; iexfalso; iexact Hpre
        | nil =>
          rcases a with ⟨mv, ty⟩
          dsimp only [dtDynImplSpec]
          iintro _ %hp ⟨⟨%hmv, %hty, %hp0_m, %hp0_al, %hcan⟩, Hp0_pts, #Hp0_inb⟩
            Hret Hargs Hdst Hcont
          subst hmv hty
          obtain ⟨rfl, hret_eq, hfr_eq, hpop, hstart, hstmt0, _, hperm, hlen1, hlen2, _⟩ := hp
          have hcret : callee_ret_ty = dtU32Ty := by cases hret_eq; rfl
          subst hcret
          cases arg_ptrs with
          | nil => simp at hlen2
          | cons arg1_ptr arg_ptrs_tail =>
          cases arg_ptrs_tail with
          | cons => simp at hlen2
          | nil =>
          iunfold live_frame_ret_pts at Hret
          icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨_, hret_prov, _, _, hret_lay, _⟩,
            Hret_tok, Hret_uninit⟩
          irevert Hargs
          simp only [live_frame_args_pts, dtDynImplFn, List.zip_cons_cons, List.zip_nil_right, listSep]
          iintro Hargs
          icases Hargs with ⟨Harg1, _⟩
          iunfold live_frame_arg_pts at Harg1
          icases Harg1 with ⟨%arg1_id, %arg1_sz, %arg1_al, %arg1_cty,
            %⟨_, harg1_fty, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩,
            Harg1_tok, Harg1_pts⟩
          have harg1_ty : arg1_cty = .Ptr dtDynRawVoidPtrTy := by
            rw [hfr_eq] at harg1_fty; cases harg1_fty; rfl
          subst harg1_ty
          icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr ret_sz ret_al $$ Hret_tok with
            ⟨Hret_tok, #Hret_info⟩
          icases stackSlotTok_extract_info arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al $$ Harg1_tok with
            ⟨Harg1_tok, #Harg1_info⟩
          have hnodup : (((dtDynImplFn.ret, ret_ptr) :: dtDynImplFn.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
            simp only [dtDynImplFn, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
            decide
          have hloc_ret : callee_fr.locals.get ⟨mkName 0⟩ = some ret_ptr :=
            specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_self ..)
          have hloc_arg1 : callee_fr.locals.get ⟨mkName 1⟩ = some arg1_ptr :=
            specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hret_ptr_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
            rcases ret_ptr with ⟨_, _⟩; dsimp only at hret_prov; rw [hret_prov]
          have harg1_ptr_eq : arg1_ptr = { addr := arg1_ptr.addr, provenance := some (arg1_id, ()) } := by
            rcases arg1_ptr with ⟨_, _⟩; dsimp only at harg1_prov; rw [harg1_prov]
          ihave #Hlocal0 := mk_localPlace (x := 0) (id := ret_id) (ba := ret_ptr.addr)
            (ty := dtU32Ty) (sz := ret_sz) (al := ret_al)
            (by rw [hfr_eq]; rfl) (hret_ptr_eq ▸ hloc_ret) $$ Hret_info
          ihave #Hlocal1 := mk_localPlace (x := 1) (id := arg1_id) (ba := arg1_ptr.addr)
            (ty := .Ptr dtDynRawVoidPtrTy) (sz := arg1_sz) (al := arg1_al)
            (by rw [hfr_eq]; rfl) (harg1_ptr_eq ▸ hloc_arg1) $$ Harg1_info
          have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some {
              statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) dtU32Ty))]
              terminator := .Return
              kind := .Regular
            } := by
            rw [hfr_eq, hstart]; rfl
          have hstack0 : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by
            simp [List.append_assoc]
          have hcur0 : ({ stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem X86_64)).curFrame = .ret callee_fr :=
            Thread.curFrame_append_singleton ..
          rw [hstack0]
          have hret_eq2 : stackPlace ret_id ret_ptr.addr = { ptr := ret_ptr.widen none, aligned := true } := by
            unfold stackPlace ThinPointer.widen; rw [← hret_ptr_eq]
          have harg1_eq2 : stackPlace arg1_id arg1_ptr.addr = { ptr := arg1_ptr.widen none, aligned := true } := by
            unfold stackPlace ThinPointer.widen; rw [← harg1_ptr_eq]
          iapply (LCfgWP_stmt κ0 γt γf TermPost tid _ (callers ++ [caller_fr]) callee_fr up
            _ (.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) dtU32Ty)))
            hbb0 (by rw [hstmt0]; rfl) (by rw [hstmt0]; rfl))
          inext
          iapply (lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
            (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _ _ .rfl)
          ihave Hl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
            _ callee_fr 0 ret_id ret_ptr.addr dtU32Ty ret_sz ret_al hcur0 $$ Hlocal0
          iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hret_uninit Harg1_pts Hp0_pts Hret_tok Harg1_tok Hdst Hcont] Hl0
          iintro %p_dst %ty_dst ⟨%hp_dst, %hty_dst⟩
          subst hp_dst hty_dst
          iapply (lval_load_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
            (F₁ := F) (F₂ := F) _ _ _ _ .rfl)
          iapply (lplace_deref_raw κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
            (E := ⊤) (F₁ := F) (F₂ := F) _ _ _ _ _ .rfl)
          ihave Hld := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
            _ callee_fr 1 arg1_id arg1_ptr.addr (.Ptr dtDynRawVoidPtrTy) arg1_sz arg1_al (.own 1) (.Ptr p₀)
            hcur0 hwf_raw hno_raw $$ Hlocal1 [Harg1_pts]
          · rw [harg1_eq2]; iexact Harg1_pts
          iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hret_uninit Hp0_pts Hret_tok Harg1_tok Hdst Hcont] Hld
          iintro %v_ptr %ty_ptr ⟨⟨%hv_ptr, %hty_ptr⟩, Harg1_p'⟩
          subst hv_ptr hty_ptr
          iexists p₀, dtDynRawVoidPtrTy, (.Sized dtSz4 dtAl4), dtAl4
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, (rfl : dtU32Ty.layout X86_64 = .ret (.Sized dtSz4 dtAl4)), by rw [hp0_m]; rfl⟩
          have hplace_p0 : ({ ptr := p₀, aligned := dtAl4.isAligned p₀.thin_pointer.addr } : MrPlace) = ⟨p₀, true⟩ := by
            rw [hp0_al]
          rw [hplace_p0]
          iexists (.own 1), (.Int n₀)
          isplitr; · ipureintro; exact ⟨hwf_u32, hno_u32⟩
          isplitl [Hp0_pts]; · iexact Hp0_pts
          iintro Hp0_p'
          isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, hwf_u32⟩
          rw [hret_eq2]
          isplitl [Hret_uninit]; · iexact Hret_uninit
          isplitr
          · unfold val_valid dtU32Ty; ipureintro; exact hcan
          iintro Hret_live
          iexists (callers ++ [caller_fr]), callee_fr
          isplitr; · ipureintro; exact ⟨rfl, rfl⟩
          let fr1 := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
          have hbb0' : fr1.func.blocks.get fr1.next_block = some {
              statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref (.Load (.Local ⟨mkName 1⟩)) dtU32Ty))]
              terminator := .Return
              kind := .Regular
            } := hbb0
          have hstmts1 : (fr1.next_stmt == 1) = true := by simp [fr1, hstmt0]
          have hret1 : fr1.func.locals.get fr1.func.ret = some dtU32Ty := by
            change callee_fr.func.locals.get callee_fr.func.ret = some dtU32Ty
            rw [hfr_eq]; exact hret_eq
          have hperm1 : List.Perm fr1.locals.entries ((fr1.func.ret, ret_ptr) :: fr1.func.args.zip [arg1_ptr]) := by
            change callee_fr.locals.entries.Perm _; rw [hfr_eq]; exact hperm
          have hnodup1 : (((fr1.func.ret, ret_ptr) :: fr1.func.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
            change (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg1_ptr]).map Prod.fst).Nodup
            rw [hfr_eq]; exact hnodup
          have hlen1' : fr1.func.args.length = [(MiniRust.Value.Ptr p₀, MiniRust.Ty.Ptr dtDynRawVoidPtrTy)].length := by
            change callee_fr.func.args.length = _; rw [hfr_eq]; exact hlen1
          have hstk_fr1 : ({ stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem X86_64)) = { stack := callers ++ [caller_fr, fr1], state := .Enabled, unwind_payloads := up } := by
            simp [List.append_assoc]
          dsimp only
          rw [hstk_fr1]
          iapply (dt_return_u32_live κ0 γt γf TermPost tid _ caller_fr fr1 callers up
            _ nb ub caller_ret_ptr ret_ptr [arg1_ptr] [(.Ptr p₀, .Ptr dtDynRawVoidPtrTy)] n₀
            hbb0' hstmts1 rfl hpop hret1 hperm1 hnodup1 hlen1' hlen2 hcan
            ret_id ret_sz ret_al hret_prov hret_lay)
          isplitl [Hret_tok]; · iexact Hret_tok
          isplitl [Hret_live]; · iexact Hret_live
          isplitl [Harg1_tok Harg1_p']
          · simp only [live_frame_args_pts, fr1, hfr_eq, dtDynImplFn,
              List.zip_cons_cons, List.zip_nil_right, listSep]
            isplitl [Harg1_tok Harg1_p']
            · unfold live_frame_arg_pts
              iexists arg1_id, arg1_sz, arg1_al, (.Ptr dtDynRawVoidPtrTy)
              isplitr; · ipureintro; exact ⟨hloc_arg1, rfl, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩
              rw [← harg1_eq2]; iframe Harg1_tok Harg1_p'
            · itrivial
          isplitl [Hdst]; · iexact Hdst
          iintro %cth %hjmp Hpool_ret Hdst_ret
          iapply Hcont $$ [] [Hp0_p'] Hpool_ret Hdst_ret
          · ipureintro; exact hjmp
          · iframe Hp0_p'
            ipureintro; exact ⟨rfl, hcan⟩
    · itrivial
  · split at hsp
    · rename_i heq1 heq2; simp only [beq_iff_eq] at heq2; subst heq2; cases hsp
      have hfunc : func = dtDynDispatchFn := by
        have h' : pc.env.prog.functions.get ⟨mkName 2⟩ = some func := hfn
        rw [hfn_disp_prog] at h'; cases h'; rfl
      subst hfunc
      iapply (lfn_wp_of_LCfgWP_ctx κ0 TermPost dtDynDispatchFn _
        (iprop(▷ LAllFnSpecs pc TermPost (dynDispatchSpecs pc p₀ n₀))) ?_) $$ Hlater
      · intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
          callee_ret_ty st up
        cases args with
        | nil => dsimp only [dtDynDispatchSpec]; iintro _ _ Hpre _ _ _ _; iexfalso; iexact Hpre
        | cons a rest =>
          cases rest with
          | cons _ _ => dsimp only [dtDynDispatchSpec]; iintro _ _ Hpre _ _ _ _; iexfalso; iexact Hpre
          | nil =>
            rcases a with ⟨mv, ty⟩
            dsimp only [dtDynDispatchSpec]
            iintro #Hlat %hp ⟨%d_ptr, %vtPtr,
              %⟨hmv, hty, hthin, hp0_m, hd_m, hp0_al, hp0_inb_addr, hvt_inb, hvtf, hcan⟩,
              Hp0_pts, #Hp0_inb⟩ Hret Hargs Hdst Hcont
            subst hmv hty
            obtain ⟨rfl, hret_eq, hfr_eq, hpop, hstart, hstmt0, _, hperm, hlen1, hlen2, _⟩ := hp
            have hcret : callee_ret_ty = dtU32Ty := by cases hret_eq; rfl
            subst hcret
            cases arg_ptrs with
            | nil => simp at hlen2
            | cons arg1_ptr arg_ptrs_tail =>
            cases arg_ptrs_tail with
            | cons => simp at hlen2
            | nil =>
            iunfold live_frame_ret_pts at Hret
            icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨_, hret_prov, _, _, hret_lay, _⟩,
              Hret_tok, Hret_uninit⟩
            irevert Hargs
            simp only [live_frame_args_pts, dtDynDispatchFn, List.zip_cons_cons, List.zip_nil_right, listSep]
            iintro Hargs
            icases Hargs with ⟨Harg1, _⟩
            iunfold live_frame_arg_pts at Harg1
            icases Harg1 with ⟨%arg1_id, %arg1_sz, %arg1_al, %arg1_cty,
              %⟨_, harg1_fty, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩,
              Harg1_tok, Harg1_pts⟩
            have harg1_ty : arg1_cty = .Ptr dtVTDynRefPtrTy := by
              rw [hfr_eq] at harg1_fty; cases harg1_fty; rfl
            subst harg1_ty
            icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr ret_sz ret_al $$ Hret_tok with
              ⟨Hret_tok, #Hret_info⟩
            icases stackSlotTok_extract_info arg1_id .Stack arg1_ptr.addr arg1_sz arg1_al $$ Harg1_tok with
              ⟨Harg1_tok, #Harg1_info⟩
            have hnodup : (((dtDynDispatchFn.ret, ret_ptr) :: dtDynDispatchFn.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
              simp only [dtDynDispatchFn, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
              decide
            have hloc_ret : callee_fr.locals.get ⟨mkName 0⟩ = some ret_ptr :=
              specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_self ..)
            have hloc_arg1 : callee_fr.locals.get ⟨mkName 1⟩ = some arg1_ptr :=
              specMap_get_of_perm_nodup hperm hnodup (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hret_ptr_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
              rcases ret_ptr with ⟨_, _⟩; dsimp only at hret_prov; rw [hret_prov]
            have harg1_ptr_eq : arg1_ptr = { addr := arg1_ptr.addr, provenance := some (arg1_id, ()) } := by
              rcases arg1_ptr with ⟨_, _⟩; dsimp only at harg1_prov; rw [harg1_prov]
            ihave #Hlocal0 := mk_localPlace (x := 0) (id := ret_id) (ba := ret_ptr.addr)
              (ty := dtU32Ty) (sz := ret_sz) (al := ret_al)
              (by rw [hfr_eq]; rfl) (hret_ptr_eq ▸ hloc_ret) $$ Hret_info
            ihave #Hlocal1 := mk_localPlace (x := 1) (id := arg1_id) (ba := arg1_ptr.addr)
              (ty := .Ptr dtVTDynRefPtrTy) (sz := arg1_sz) (al := arg1_al)
              (by rw [hfr_eq]; rfl) (harg1_ptr_eq ▸ hloc_arg1) $$ Harg1_info
            let blk0 : BasicBlock := {
              statements :=
                [.Assign (.Local ⟨mkName 0⟩) (.Constant (.Int 0) dtU32Ty),
                 .StorageLive ⟨mkName 2⟩,
                 .Assign (.Local ⟨mkName 2⟩) (.UnOp .GetMetadata (.Load (.Local ⟨mkName 1⟩)))]
              terminator := .Call (.UnOp (.VTableMethodLookup dtDynMethodName) (.Load (.Local ⟨mkName 2⟩)))
                .Rust [.ByValue (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩)))]
                (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
              kind := .Regular
            }
            let blk1 : BasicBlock := {
              statements := [.StorageDead ⟨mkName 2⟩]
              terminator := .Return
              kind := .Regular
            }
            have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some blk0 := by
              rw [hfr_eq, hstart]; rfl
            have hstack0 : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by
              simp [List.append_assoc]
            have hcur0 : ({ stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } :
                Thread (BasicMem X86_64)).curFrame = .ret callee_fr :=
              Thread.curFrame_append_singleton ..
            have hd_sz : pc.env.computeSize dtDynTraitPointee.layout d_ptr.metadata = .ret dtSz4 := by
              have hvl := LLBC.IrisExt.vtableLookup_of_vtableFromPtr pc.env vtPtr dtVTable0 hvtf
              unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
              rw [hd_m]
              change ((do let vt ← pc.env.vtableLookup vtPtr; Pure.pure (vt.size, vt.align)) >>= fun p => Pure.pure p.1) = .ret dtSz4
              simp only [bind, Pure.pure, hvl]
              rfl
            have hret_eq2 : stackPlace ret_id ret_ptr.addr = { ptr := ret_ptr.widen none, aligned := true } := by
              unfold stackPlace ThinPointer.widen; rw [← hret_ptr_eq]
            have harg1_eq2 : stackPlace arg1_id arg1_ptr.addr = { ptr := arg1_ptr.widen none, aligned := true } := by
              unfold stackPlace ThinPointer.widen; rw [← harg1_ptr_eq]
            have hderef_dyn : iprop(live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n₀) dtU32Ty ∗
                  live_place_inbounds X86_64 ⟨p₀, true⟩ dtSz4) ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy)).run) @>
                  langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
                  {{ fun () => iprop(live_place_pts X86_64 pc.env ⟨p₀, true⟩ (.own 1) (.Int n₀) dtU32Ty ∗
                    live_place_inbounds X86_64 ⟨p₀, true⟩ dtSz4) }} := by
              refine iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
                pc.env d_ptr dtVTDynRefPtrTy _ _ ?_
              iintro ⟨Hp, #Hinb⟩
              icases live_place_pts_to_ptr_inbounds_acc pc.env ⟨p₀, true⟩ (.own 1) (.Int n₀) dtU32Ty
                dtSz4 dtAl4 dtU32Ty_layout $$ [Hp] with ⟨%dq_al, Hraw, Hpi, Hclose⟩
              · isplitl [Hp]; · iexact Hp
                iexact Hinb
              irevert Hpi; rw [← hthin]; iintro Hpi
              ihave Hchk := iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) NoErrPost tid
                pc.env d_ptr dtVTDynRefPtrTy dtDynTraitPointee dtSz4 dq_al rfl hd_sz $$ Hpi
              iapply wpi_wand $$ Hchk
              iintro %u Hpi''
              cases u
              irevert Hpi''; rw [hthin]; iintro Hpi''
              isplitl [Hclose Hraw Hpi'']
              · iapply Hclose $$ Hraw Hpi''
              · iexact Hinb
            have hd_thin_eq : ({ d_ptr with metadata := none } : MrPtr) = p₀ := by
              rcases d_ptr with ⟨dtp, dmd⟩
              rcases p₀ with ⟨ptp, pmd⟩
              dsimp only at hthin hp0_m
              subst hthin hp0_m
              rfl
            have hkeys01 : ∀ p ∈ callee_fr.locals.entries, p.1 = ⟨mkName 0⟩ ∨ p.1 = ⟨mkName 1⟩ := by
              intro p hp_mem
              have hmem2 := hperm.subset hp_mem
              simp only [dtDynDispatchFn, List.zip_cons_cons, List.zip_nil_right,
                List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem2
              rcases hmem2 with rfl | rfl
              · left; rfl
              · right; rfl
            have hrem2 : callee_fr.locals.remove ⟨mkName 2⟩ = (none, callee_fr.locals) := by
              cases hloc : callee_fr.locals with | mk es =>
              have hkeys' : ∀ p ∈ es, p.1 = ⟨mkName 0⟩ ∨ p.1 = ⟨mkName 1⟩ := by
                intro p hp; exact hkeys01 p (hloc ▸ hp)
              exact dt_specMap_remove_fresh_2 es hkeys'
            rw [hstack0]
            -- Statement 0: `ret := 0 : u32`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid _ (callers ++ [caller_fr]) callee_fr up
              blk0 (.Assign (.Local ⟨mkName 0⟩) (.Constant (.Int 0) dtU32Ty))
              hbb0 (by rw [hstmt0]; rfl) (by rw [hstmt0]; rfl))
            inext
            iapply (lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
              (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _ _ .rfl)
            ihave Hl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
              _ callee_fr 0 ret_id ret_ptr.addr dtU32Ty ret_sz ret_al hcur0 $$ Hlocal0
            iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hret_uninit Harg1_pts Hp0_pts Hret_tok Harg1_tok Hdst Hcont] Hl0
            iintro %p_dst %ty_dst ⟨%hp_dst, %hty_dst⟩
            subst hp_dst hty_dst
            ihave Hc0 := lval_const_int κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) _ 0 dtU32Ty $$ []
            · itrivial
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hret_uninit Harg1_pts Hp0_pts Hret_tok Harg1_tok Hdst Hcont] Hc0
            iintro %v0 %ty0 ⟨%hv0, %hty0⟩
            subst hv0 hty0
            isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, hwf_u32⟩
            rw [hret_eq2]
            isplitl [Hret_uninit]; · iexact Hret_uninit
            isplitr; · unfold val_valid dtU32Ty; ipureintro; cbv
            iintro Hret_live0
            iexists (callers ++ [caller_fr]), callee_fr
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr1 := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
            have hfr1_stmts : fr1.next_stmt = 1 := by simp [fr1, hstmt0]
            have hbb0_1 : fr1.func.blocks.get fr1.next_block = some blk0 := hbb0
            have hfty2 : fr1.func.locals.indexAtM ⟨mkName 2⟩ = .ret (.Ptr dtDynVtPtrTy) := by
              change callee_fr.func.locals.indexAtM ⟨mkName 2⟩ = _; rw [hfr_eq]; rfl
            -- Statement 1: `StorageLive ⟨mkName 2⟩`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up
              blk0 (.StorageLive ⟨mkName 2⟩) hbb0_1 (by rw [hfr1_stmts]; rfl) (by rw [hfr1_stmts]; rfl))
            inext
            ihave Hsl2 := dt_lstmt_storageLive κ0 γt γf TermPost tid (F := F)
              { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
              (callers ++ [caller_fr]) fr1
              ⟨mkName 2⟩ (.Ptr dtDynVtPtrTy) ⟨8⟩ ⟨3⟩ fr1.locals rfl hfty2 dtDynVtPtrTy_layout hrem2 rfl $$ []
            · itrivial
            iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hret_live0 Harg1_pts Hp0_pts Hret_tok Harg1_tok Hdst Hcont] Hsl2
            iintro %th1 ⟨%vt_id, %vt_addr, ⟨%hvt_gt, %hvt_al, %hvt_inb2, %hth1⟩, Hvt_tok, Hvt_uninit⟩
            subst hth1
            let vt_ptr : ThinPointer (BasicProvenance Unit) := ⟨vt_addr, some (vt_id, ())⟩
            let fr2 : StackFrame (BasicMem X86_64) :=
              { fr1 with locals := fr1.locals.insertOnly ⟨mkName 2⟩ vt_ptr, next_stmt := fr1.next_stmt + 1 }
            let fr2_pre : StackFrame (BasicMem X86_64) :=
              { fr1 with locals := fr1.locals.insertOnly ⟨mkName 2⟩ vt_ptr }
            iexists (callers ++ [caller_fr]), fr2_pre
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            dsimp only
            have hfr2_stmts : fr2.next_stmt = 2 := by simp [fr2, fr1, hstmt0]
            have hbb0_2 : fr2.func.blocks.get fr2.next_block = some blk0 := hbb0
            have hcur2 : ({ stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up } :
                Thread (BasicMem X86_64)).curFrame = .ret fr2 :=
              Thread.curFrame_append_singleton ..
            have hloc2_get : fr2.locals.get ⟨mkName 2⟩ = some vt_ptr := by
              change (callee_fr.locals.insertOnly ⟨mkName 2⟩ vt_ptr).get ⟨mkName 2⟩ = some vt_ptr
              exact LLBC.IrisExt.specMap_get_insertOnly_self callee_fr.locals ⟨mkName 2⟩ vt_ptr
            have hloc1_2 : fr2.locals.get ⟨mkName 1⟩ = some arg1_ptr := by
              change (callee_fr.locals.insertOnly ⟨mkName 2⟩ vt_ptr).get ⟨mkName 1⟩ = some arg1_ptr
              have hne : (⟨mkName 2⟩ : LocalName) ≠ ⟨mkName 1⟩ := by decide
              rw [LLBC.IrisExt.specMap_get_insertOnly_ne callee_fr.locals hne]
              exact hloc_arg1
            have hloc0_2 : fr2.locals.get ⟨mkName 0⟩ = some ret_ptr := by
              change (callee_fr.locals.insertOnly ⟨mkName 2⟩ vt_ptr).get ⟨mkName 0⟩ = some ret_ptr
              have hne : (⟨mkName 2⟩ : LocalName) ≠ ⟨mkName 0⟩ := by decide
              rw [LLBC.IrisExt.specMap_get_insertOnly_ne callee_fr.locals hne]
              exact hloc_ret
            icases stackSlotTok_extract_info vt_id .Stack vt_addr ⟨8⟩ ⟨3⟩ $$ Hvt_tok with
              ⟨Hvt_tok, #Hvt_info⟩
            ihave #Hlocal2 := mk_localPlace (x := 2) (id := vt_id) (ba := vt_addr)
              (ty := .Ptr dtDynVtPtrTy) (sz := ⟨8⟩) (al := ⟨3⟩)
              (by change callee_fr.func.locals.get ⟨mkName 2⟩ = _; rw [hfr_eq]; rfl)
              hloc2_get $$ Hvt_info
            ihave #Hlocal1_2 := mk_localPlace (x := 1) (id := arg1_id) (ba := arg1_ptr.addr)
              (ty := .Ptr dtVTDynRefPtrTy) (sz := arg1_sz) (al := arg1_al)
              (by change callee_fr.func.locals.get ⟨mkName 1⟩ = _; rw [hfr_eq]; rfl)
              (harg1_ptr_eq ▸ hloc1_2) $$ Harg1_info
            ihave #Hlocal0_2 := mk_localPlace (x := 0) (id := ret_id) (ba := ret_ptr.addr)
              (ty := dtU32Ty) (sz := ret_sz) (al := ret_al)
              (by change callee_fr.func.locals.get ⟨mkName 0⟩ = _; rw [hfr_eq]; rfl)
              (hret_ptr_eq ▸ hloc0_2) $$ Hret_info
            -- Statement 2: `vt_loc := GetMetadata(d)`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid _ (callers ++ [caller_fr]) fr2 up
              blk0 (.Assign (.Local ⟨mkName 2⟩) (.UnOp .GetMetadata (.Load (.Local ⟨mkName 1⟩))))
              hbb0_2 (by rw [hfr2_stmts]; rfl) (by rw [hfr2_stmts]; rfl))
            inext
            iapply (lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
              (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _ _ .rfl)
            ihave Hl2 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
              _ fr2 2 vt_id vt_addr (.Ptr dtDynVtPtrTy) ⟨8⟩ ⟨3⟩ hcur2 $$ Hlocal2
            iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hvt_uninit Hret_live0 Harg1_pts Hp0_pts Hret_tok Harg1_tok Hvt_tok Hdst Hcont] Hl2
            iintro %p_vt %ty_vt ⟨%hp_vt, %hty_vt⟩
            subst hp_vt hty_vt
            iapply (lval_getMetadata_vtable κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
              (E := ⊤) (F₁ := F) (F₂ := F) _ _ _ _ .rfl)
            ihave Hld_d := lval_load_local_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
              _ fr2 1 arg1_id arg1_ptr.addr (.Ptr dtVTDynRefPtrTy) arg1_sz arg1_al
              (.own 1) (.Ptr d_ptr) _ hcur2 hwf_dyn hderef_dyn $$ Hlocal1_2 [Harg1_pts] [Hp0_pts]
            · rw [harg1_eq2]; iexact Harg1_pts
            · isplitl [Hp0_pts]; · iexact Hp0_pts
              iexact Hp0_inb
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hvt_uninit Hret_live0 Hret_tok Harg1_tok Hvt_tok Hdst Hcont] Hld_d
            iintro %vd %tyd ⟨⟨%hvd, %htyd⟩, Harg1_p', Hp0_p', _⟩
            subst hvd htyd
            iexists d_ptr, dtVTDynRefPtrTy, dtDynTraitName, vtPtr, dtVTable0
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hd_m, hvt_inb, hvtf, rfl⟩
            iintro #Hvv_vt
            isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, hwf_vt⟩
            have hvt_eq2 : stackPlace vt_id vt_addr =
                { ptr := ({ addr := vt_addr, provenance := some (vt_id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none, aligned := true } := rfl
            rw [hvt_eq2]
            isplitl [Hvt_uninit]; · iexact Hvt_uninit
            isplitr; · rw [show dtDynVtPtrTy = .VTablePtr dtDynTraitName from rfl]; iexact Hvv_vt
            iintro Hvt_live
            iexists (callers ++ [caller_fr]), fr2
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr3 := { fr2 with next_stmt := fr2.next_stmt + 1 }
            have hfr3_stmts : (fr3.next_stmt == blk0.statements.len) = true := by
              simp [fr3, fr2, fr1, hstmt0, blk0]; rfl
            have hbb0_3 : fr3.func.blocks.get fr3.next_block = some blk0 := hbb0
            have hcur3 : ({ stack := (callers ++ [caller_fr]) ++ [fr3], state := .Enabled, unwind_payloads := up } :
                Thread (BasicMem X86_64)).curFrame = .ret fr3 :=
              Thread.curFrame_append_singleton ..
            ihave #Hlocal2_3 := mk_localPlace (frame := fr3) (x := 2) (id := vt_id) (ba := vt_addr)
              (ty := .Ptr dtDynVtPtrTy) (sz := ⟨8⟩) (al := ⟨3⟩)
              (by change callee_fr.func.locals.get ⟨mkName 2⟩ = _; rw [hfr_eq]; rfl)
              hloc2_get $$ Hvt_info
            ihave #Hlocal1_3 := mk_localPlace (frame := fr3) (x := 1) (id := arg1_id) (ba := arg1_ptr.addr)
              (ty := .Ptr dtVTDynRefPtrTy) (sz := arg1_sz) (al := arg1_al)
              (by change callee_fr.func.locals.get ⟨mkName 1⟩ = _; rw [hfr_eq]; rfl)
              (harg1_ptr_eq ▸ hloc1_2) $$ Harg1_info
            ihave #Hlocal0_3 := mk_localPlace (frame := fr3) (x := 0) (id := ret_id) (ba := ret_ptr.addr)
              (ty := dtU32Ty) (sz := ret_sz) (al := ret_al)
              (by change callee_fr.func.locals.get ⟨mkName 0⟩ = _; rw [hfr_eq]; rfl)
              (hret_ptr_eq ▸ hloc0_2) $$ Hret_info
            -- Terminator: `Call (VTableMethodLookup method0 (Load vt_loc))`
            iapply (lcfg_call_dyn_vtable_of_vtableFromPtr polyTrait_widePtrWf κ0 γt γf TermPost tid
              _ (callers ++ [caller_fr]) fr3 up blk0 dtDynMethodName (.Load (.Local ⟨mkName 2⟩))
              .Rust [.ByValue (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩)))]
              (.Local ⟨mkName 0⟩) ⟨mkName 1⟩ none (dynDispatchSpecs pc p₀ n₀)
              ⟨mkName 1⟩ dtDynImplFn (dtDynImplSpec pc p₀ n₀) implPtr _
              hbb0_3 hfr3_stmts rfl hfn_impl_prog rfl hfn_impl_get hfn_impl_inj .rfl)
            isplitr; · iexact Hlat
            ihave Hl0_3 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
              _ fr3 0 ret_id ret_ptr.addr dtU32Ty ret_sz ret_al hcur3 $$ Hlocal0_3
            iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hret_live0 Hvt_live Harg1_p' Hp0_p' Hret_tok Harg1_tok Hvt_tok Hdst Hcont] Hl0_3
            iintro %p_r %ty_r ⟨%hp_r, %hty_r⟩
            subst hp_r hty_r
            iexists (.Int 0)
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            rw [hret_eq2]
            isplitl [Hret_live0]; · iexact Hret_live0
            ihave Hld_vt := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
              _ fr3 2 vt_id vt_addr (.Ptr dtDynVtPtrTy) ⟨8⟩ ⟨3⟩ (.own 1) (.Ptr (vtPtr.widen none))
              hcur3 hwf_vt hno_vt $$ Hlocal2_3 [Hvt_live]
            · rw [hvt_eq2]; iexact Hvt_live
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Harg1_p' Hp0_p' Hret_tok Harg1_tok Hvt_tok Hdst Hcont] Hld_vt
            iintro %v_vt %ty_vt ⟨⟨%hv_vt, %hty_vt⟩, Hvt_live''⟩
            subst hv_vt hty_vt
            iexists (vtPtr.widen none), dtDynVtPtrTy, dtVTable0
            isplitr; · ipureintro; exact ⟨rfl, rfl, hvtf, rfl, hfn_inb_addr, hfn_nz⟩
            iintro #_
            iapply (LArgListWP_cons κ0 γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F) _ _ [] _ _ BI.entails_refl)
            iapply (larg_byValue κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F))
            iapply (lval_getThinPointer κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F₁ := F) (F₂ := F) _ _ _ _ .rfl)
            ihave Hld_d2 := lval_load_local_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F)
              _ fr3 1 arg1_id arg1_ptr.addr (.Ptr dtVTDynRefPtrTy) arg1_sz arg1_al
              (.own 1) (.Ptr d_ptr) _ hcur3 hwf_dyn hderef_dyn $$ Hlocal1_3 [Harg1_p'] [Hp0_p']
            · rw [harg1_eq2]; iexact Harg1_p'
            · isplitl [Hp0_p']; · iexact Hp0_p'
              iexact Hp0_inb
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hvt_live'' Hret_tok Harg1_tok Hvt_tok Hdst Hcont] Hld_d2
            iintro %vd' %tyd' ⟨⟨%hvd', %htyd'⟩, Harg1_p3, Hp0_p3, _⟩
            subst hvd' htyd'
            iexists d_ptr, dtVTDynRefPtrTy
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            rw [hd_thin_eq]
            iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env TermPost) tid)
              $$ [Harg1_p3 Hp0_p3 Hvt_live'' Hret_tok Harg1_tok Hvt_tok Hdst Hcont] []
            rotate_left
            · iapply (LArgListWP_nil κ0 γt γf (threadWP pc.env TermPost) tid _); itrivial
            · iintro %evalRest %hevalRest
              subst hevalRest
              iexists dtU32Ty
              isplitr
              · ipureintro
                refine ⟨hfn_impl_wf, dtDynImplFn_validSize, rfl, rfl, dtCheckAbi_u32, rfl, ?_⟩
                intro loc cval cty hmem
                simp only [dtDynImplFn, List.zip_cons_cons, List.zip_nil_right,
                  List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem
                rcases hmem with ⟨rfl, rfl, rfl⟩
                exact ⟨.Ptr dtDynRawVoidPtrTy, rfl, dtCheckAbi_rawVoidPtr, hwf_raw⟩
              isplitr
              · simp only [listSep]
                isplitr
                · iapply (dt_val_valid_raw_none pc.env p₀ hp0_inb_addr hp0_m); itrivial
                · itrivial
              isplitl [Hp0_p3]
              · dsimp only [dtDynImplSpec]
                isplitr; · ipureintro; exact ⟨rfl, rfl, hp0_m, hp0_al, hcan⟩
                iframe Hp0_p3 Hp0_inb
              · iintro %ret_val %cth %hjmp Hpost Hret_res
                irevert Hpost; dsimp only [dtDynImplSpec]; iintro ⟨⟨%hrv, _⟩, Hp0_ret⟩
                subst hrv
                have hcth_eq : cth = { stack := (callers ++ [caller_fr]) ++ [fr3.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := up } := by
                  have hj := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr3 .Enabled up ⟨mkName 1⟩
                  rw [hj] at hjmp; cases hjmp; rfl
                subst hcth_eq
                let fr4 := fr3.jumpToBlock ⟨mkName 1⟩
                have hbb1 : fr4.func.blocks.get fr4.next_block = some blk1 := by
                  change callee_fr.func.blocks.get ⟨mkName 1⟩ = some blk1
                  rw [hfr_eq]; rfl
                have hfr4_stmts : fr4.next_stmt = 0 := rfl
                have hfty2_4 : fr4.func.locals.indexAtM ⟨mkName 2⟩ = .ret (.Ptr dtDynVtPtrTy) := by
                  change callee_fr.func.locals.indexAtM ⟨mkName 2⟩ = _; rw [hfr_eq]; rfl
                have hrem2_dead : fr4.locals.remove ⟨mkName 2⟩ = (some vt_ptr, callee_fr.locals) := by
                  change (callee_fr.locals.insertOnly ⟨mkName 2⟩ vt_ptr).remove ⟨mkName 2⟩ = _
                  cases hloc : callee_fr.locals with | mk es =>
                  have hkeys' : ∀ p ∈ es, p.1 = ⟨mkName 0⟩ ∨ p.1 = ⟨mkName 1⟩ := by
                    intro p hp; exact hkeys01 p (hloc ▸ hp)
                  exact dt_specMap_insertOnly_remove_2 vt_ptr es hkeys'
                -- Block 1, Statement 0: `StorageDead ⟨mkName 2⟩`
                iapply (LCfgWP_stmt κ0 γt γf TermPost tid _ (callers ++ [caller_fr]) fr4 up
                  blk1 (.StorageDead ⟨mkName 2⟩) hbb1 (by rw [hfr4_stmts]; rfl) (by rw [hfr4_stmts]; rfl))
                inext
                ihave Hsd2 := dt_lstmt_storageDead κ0 γt γf TermPost tid (F := F)
                  { stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up }
                  (callers ++ [caller_fr]) fr4
                  ⟨mkName 2⟩ (.Ptr dtDynVtPtrTy) ⟨8⟩ ⟨3⟩ vt_ptr callee_fr.locals
                  vt_id (.Ptr (vtPtr.widen none)) rfl hfty2_4 dtDynVtPtrTy_layout hrem2_dead rfl $$ [Hvt_tok Hvt_live'']
                · irevert Hvt_live''; rw [hvt_eq2]; iintro Hvt_live''
                  iframe Hvt_tok Hvt_live''
                iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
                  [Hret_tok Hret_res Harg1_tok Harg1_p3 Hdst Hp0_ret Hcont] Hsd2
                iintro %th_dead %hth_dead
                subst hth_dead
                iexists (callers ++ [caller_fr]), { fr4 with locals := callee_fr.locals }
                isplitr; · ipureintro; exact ⟨rfl, rfl⟩
                dsimp only
                let fr5 : StackFrame (BasicMem X86_64) :=
                  { fr4 with locals := callee_fr.locals, next_stmt := fr4.next_stmt + 1 }
                have hbb1_5 : fr5.func.blocks.get fr5.next_block = some blk1 := hbb1
                have hstmts_5 : (fr5.next_stmt == blk1.statements.len) = true := by
                  simp [fr5, fr4, StackFrame.jumpToBlock, blk1]; rfl
                have hret5 : fr5.func.locals.get fr5.func.ret = some dtU32Ty := by
                  change callee_fr.func.locals.get callee_fr.func.ret = some dtU32Ty
                  rw [hfr_eq]; exact hret_eq
                have hperm5 : List.Perm fr5.locals.entries ((fr5.func.ret, ret_ptr) :: fr5.func.args.zip [arg1_ptr]) := by
                  change callee_fr.locals.entries.Perm ((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg1_ptr])
                  rw [hfr_eq]; exact hperm
                have hnodup5 : (((fr5.func.ret, ret_ptr) :: fr5.func.args.zip [arg1_ptr]).map Prod.fst).Nodup := by
                  change (((callee_fr.func.ret, ret_ptr) :: callee_fr.func.args.zip [arg1_ptr]).map Prod.fst).Nodup
                  rw [hfr_eq]; exact hnodup
                have hlen1_5 : fr5.func.args.length = [(MiniRust.Value.Ptr d_ptr, MiniRust.Ty.Ptr dtVTDynRefPtrTy)].length := by
                  change callee_fr.func.args.length = _; rw [hfr_eq]; exact hlen1
                have hstk5 : ({ stack := (callers ++ [caller_fr]) ++ [{ fr4 with locals := callee_fr.locals, next_stmt := fr4.next_stmt + 1 }], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)) = { stack := callers ++ [caller_fr, fr5], state := .Enabled, unwind_payloads := up } := by
                  simp [fr5, List.append_assoc]
                rw [hstk5]
                iapply (dt_return_u32_live κ0 γt γf TermPost tid _ caller_fr fr5 callers up
                  blk1 nb ub caller_ret_ptr ret_ptr [arg1_ptr] [(.Ptr d_ptr, .Ptr dtVTDynRefPtrTy)] n₀
                  hbb1_5 hstmts_5 rfl hpop hret5 hperm5 hnodup5 hlen1_5 hlen2 hcan
                  ret_id ret_sz ret_al hret_prov hret_lay)
                isplitl [Hret_tok]; · iexact Hret_tok
                isplitl [Hret_res]; · rw [← hret_eq2]; iexact Hret_res
                have hfr5_fn : fr5.func = dtDynDispatchFn := by
                  change callee_fr.func = _; exact hfr_eq
                isplitl [Harg1_tok Harg1_p3]
                · unfold live_frame_args_pts
                  rw [hfr5_fn]
                  simp only [dtDynDispatchFn, List.zip_cons_cons, List.zip_nil_right, listSep]
                  isplitl [Harg1_tok Harg1_p3]
                  · unfold live_frame_arg_pts
                    iexists arg1_id, arg1_sz, arg1_al, (.Ptr dtVTDynRefPtrTy)
                    isplitr; · ipureintro; exact ⟨hloc_arg1, by rw [hfr5_fn]; rfl, harg1_compat, harg1_prov, harg1_pos, harg1_al_ok, harg1_lay⟩
                    rw [← harg1_eq2]; iframe Harg1_tok Harg1_p3
                  · itrivial
                isplitl [Hdst]; · iexact Hdst
                iintro %cth2 %hjmp2 Hpool_ret2 Hdst_ret2
                iapply Hcont $$ [] [Hp0_ret] Hpool_ret2 Hdst_ret2
                · ipureintro; exact hjmp2
                · iframe Hp0_ret
                  ipureintro; exact ⟨rfl, hcan⟩
    · cases hsp

private theorem dt_inBounds_u64_of_add4 (addr : Int) (hpos : addr > 0)
    (hadd : SpecInt.inBounds (addr + dtSz4.bytes) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true := by
  have h1 : SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true := hadd
  have hsimp (x : Int) : SpecInt.inBounds x .Unsigned (Target.ptrSize X86_64) =
      (x == x.emod (Int.ofNat (2 ^ (8 * 8)))) := rfl
  rw [hsimp] at h1 ⊢
  rw [beq_iff_eq] at h1 ⊢
  have hlt : addr + 4 < Int.ofNat (2 ^ (8 * 8)) := by
    have hlt0 := Int.emod_lt_of_pos (addr + 4) (by decide : (0 : Int) < Int.ofNat (2 ^ (8 * 8)))
    change (addr + 4).emod (Int.ofNat (2 ^ (8 * 8))) < Int.ofNat (2 ^ (8 * 8)) at hlt0
    omega
  change addr = addr % Int.ofNat (2 ^ (8 * 8))
  exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

/-- Spec for `dtDynMainFn` (`⟨mkName 3⟩`): starting with clean `stdout = ""`,
    allocates `42 : u32`, constructs `&dyn MyTrait` via `ConstructWidePointer`,
    calls `dyn_dispatch`, assumes `res == 42`, prints `"42\n"` via `PrintStdout`,
    and returns `()`. -/
noncomputable def dtDynMainSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) : LFnSpec GF where
  Pre := fun _ args =>
    match args with
    | [] => iprop(output_is pc.env.stdout "")
    | _ => iprop(⌜False⌝)
  Post := fun _ rv =>
    iprop(⌜rv = unitValue⌝ ∗ output_is pc.env.stdout "42\n")

/-- **Part 2 Main Verification**: verifies `dtDynMainFn` against `dtDynMainSpec`, composing
    `ConstructWidePointer`, `dynDispatchSpecs_verified` (`Call dyn_dispatch`),
    `Assume`, `PrintStdout`, `StorageDead`, and `Return`. -/
theorem dynDispatchMain_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (hpc_prog : pc.env.prog = dynDispatchProg)
    (hfn_impl : ∃ implPtr : MrThinPtr,
      FnPtrDomValid pc.env ⟨mkName 1⟩ implPtr ∧
      SpecInt.inBounds implPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      implPtr.addr ≠ 0)
    (hfn_disp : ∃ dispPtr : MrThinPtr,
      FnPtrDomValid pc.env ⟨mkName 2⟩ dispPtr)
    (hvt0 : ∃ vtPtr : MrThinPtr,
      pc.env.vtable_ptrs.get dtVt0Name = some vtPtr ∧
      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      (pc.env.vtableFromPtr vtPtr).run = .ret (.ok dtVTable0)) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost dtDynMainFn (dtDynMainSpec pc) := by
  let κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) := InstCtx.empty
  rcases hfn_disp with ⟨dispPtr, ⟨hfn_disp_get, hfn_disp_inj⟩⟩
  rcases hvt0 with ⟨vtPtr, hvt_get, hvt_inb, hvt_from⟩
  have hfn_disp_prog : pc.env.prog.functions.get ⟨mkName 2⟩ = some dtDynDispatchFn := by
    rw [hpc_prog]; rfl
  have hdisp_from : (pc.env.fnFromPtr (.Ptr (dispPtr.widen none))).run = .ret (.ok dtDynDispatchFn) :=
    fnFromPtr_of_fn_ptrs_dom_basicMem pc.env ⟨mkName 2⟩ dtDynDispatchFn dispPtr
      hfn_disp_prog hfn_disp_get hfn_disp_inj
  have hwf_u32 : dtU32Ty.Wf X86_64 pc.env.prog := dtU32Ty_wf pc.env.prog
  have hwf_unit : MiniRust.unitTy.Wf X86_64 pc.env.prog := dtUnitTy_wf pc.env.prog
  have hwf_bool : MiniRust.Ty.Bool.Wf X86_64 pc.env.prog := dtBoolTy_wf pc.env.prog
  have hwf_raw : (MiniRust.Ty.Ptr dtDynRawVoidPtrTy).Wf X86_64 pc.env.prog :=
    dtDynRawVoidPtrTy_wf pc.env.prog
  have hwf_dyn : (MiniRust.Ty.Ptr dtVTDynRefPtrTy).Wf X86_64 pc.env.prog :=
    hpc_prog ▸ dtVTDynRefPtrTy_wf
  have hno_u32 : dtU32Ty.hasNoSafePtrs = true := by
    unfold dtU32Ty MiniRust.Ty.hasNoSafePtrs; rfl
  have hno_raw : (MiniRust.Ty.Ptr dtDynRawVoidPtrTy).hasNoSafePtrs = true := by
    unfold dtDynRawVoidPtrTy MiniRust.Ty.hasNoSafePtrs PtrType.safePointee; rfl
  have hno_bool : MiniRust.Ty.Bool.hasNoSafePtrs = true := by
    unfold MiniRust.Ty.hasNoSafePtrs; rfl
  have hsz4 : Target.validSize X86_64 dtSz4 = true := by decide
  have hsz8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hsz16 : Target.validSize X86_64 ⟨16⟩ = true := by decide
  have hsz1 : Target.validSize X86_64 ⟨1⟩ = true := by decide
  have hcan42 : dtU32Int.canRepresent 42 = true := by decide
  iapply (lfn_wp_of_LCfgWP_ctx κ0 TermPost dtDynMainFn _ (iprop(True)) ?_) $$ []
  · intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
      callee_ret_ty st up
    cases args with
    | cons _ _ => dsimp only [dtDynMainSpec]; iintro _ _ Hpre _ _ _ _; iexfalso; iexact Hpre
    | nil =>
      dsimp only [dtDynMainSpec]
      iintro _ %hp Hout Hret Hargs Hdst Hcont
      obtain ⟨rfl, hret_eq, hfr_eq, hpop, hstart, hstmt0, _, hperm, hlen1, hlen2, _⟩ := hp
      have hcret : callee_ret_ty = MiniRust.unitTy := by cases hret_eq; rfl
      subst hcret
      cases arg_ptrs with
      | cons _ _ => simp at hlen2
      | nil =>
      iunfold live_frame_ret_pts at Hret
      icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨_, hret_prov, _, _, hret_lay, _⟩,
        Hret_tok, Hret_uninit⟩
      have hret_sz_eq : ret_sz = Size.ZERO := by
        rw [dtUnitTy_layout] at hret_lay; cases hret_lay; rfl
      have hret_al_eq : ret_al = Align.ONE := by
        rw [dtUnitTy_layout] at hret_lay; cases hret_lay; rfl
      subst hret_sz_eq hret_al_eq
      icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr Size.ZERO Align.ONE $$ Hret_tok with
        ⟨Hret_tok, #Hret_info⟩
      have hloc_entries : callee_fr.locals.entries = [(⟨mkName 0⟩, ret_ptr)] := by
        have hperm' : List.Perm callee_fr.locals.entries [(⟨mkName 0⟩, ret_ptr)] := by
          simpa [dtDynMainFn] using hperm
        exact List.perm_singleton.mp hperm'
      have hloc_map : callee_fr.locals = SpecMap.mk [(⟨mkName 0⟩, ret_ptr)] := by
        cases hloc : callee_fr.locals with | mk es =>
        simp only [hloc] at hloc_entries
        exact congrArg SpecMap.mk hloc_entries
      have hret_ptr_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
        rcases ret_ptr with ⟨_, _⟩; dsimp only at hret_prov; rw [hret_prov]
      ihave #Hlocal0 := mk_localPlace (x := 0) (id := ret_id) (ba := ret_ptr.addr)
        (ty := MiniRust.unitTy) (sz := Size.ZERO) (al := Align.ONE)
        (by rw [hfr_eq]; rfl) (by rw [hloc_map, hret_ptr_eq]; rfl) $$ Hret_info
      let blk0 : BasicBlock := {
        statements :=
          [.StorageLive ⟨mkName 1⟩,
           .Assign (.Local ⟨mkName 1⟩) (.Constant (.Int 42) dtU32Ty),
           .StorageLive ⟨mkName 2⟩,
           .Assign (.Local ⟨mkName 2⟩) (.AddrOf (.Local ⟨mkName 1⟩) dtDynRawVoidPtrTy),
           .StorageLive ⟨mkName 3⟩,
           .Assign (.Local ⟨mkName 3⟩)
             (.BinOp (.ConstructWidePointer dtVTDynRefPtrTy) (.Load (.Local ⟨mkName 2⟩))
               (.Constant (.VTablePointer dtVt0Name) (.Ptr dtDynVtPtrTy))),
           .StorageLive ⟨mkName 4⟩]
        terminator := .Call (.Constant (.FnPointer ⟨mkName 2⟩) (.Ptr .FnPtr)) .Rust
          [.ByValue (.Load (.Local ⟨mkName 3⟩))] (.Local ⟨mkName 4⟩) (some ⟨mkName 1⟩) none
        kind := .Regular }
      let blk1 : BasicBlock := {
        statements :=
          [.StorageLive ⟨mkName 5⟩,
           .Assign (.Local ⟨mkName 5⟩)
             (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName 4⟩)) (.Constant (.Int 42) dtU32Ty))]
        terminator := .Intrinsic .Assume [.Load (.Local ⟨mkName 5⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 2⟩)
        kind := .Regular }
      let blk2 : BasicBlock := {
        statements := []
        terminator := .Intrinsic .PrintStdout [.Load (.Local ⟨mkName 4⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 3⟩)
        kind := .Regular }
      let blk3 : BasicBlock := {
        statements :=
          [.StorageDead ⟨mkName 5⟩, .StorageDead ⟨mkName 4⟩, .StorageDead ⟨mkName 3⟩,
           .StorageDead ⟨mkName 2⟩, .StorageDead ⟨mkName 1⟩]
        terminator := .Return
        kind := .Regular }
      have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some blk0 := by
        rw [hfr_eq, hstart]; rfl
      have hstk0 : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by simp
      have hst0 : ({ stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)) =
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } := by
        rw [hstk0]
      -- Block 0, Stmt 0: `StorageLive 1`
      rw [hst0]
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) callee_fr up blk0 _
        hbb0 (by rw [hstmt0]; rfl) (by rw [hstmt0]; rfl))
      inext
      let th0 : Thread (BasicMem X86_64) :=
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
      ihave Hsl1 := dt_lstmt_storageLive κ0 γt γf TermPost tid (F := F) th0 (callers ++ [caller_fr]) callee_fr
        ⟨mkName 1⟩ dtU32Ty dtSz4 dtAl4 callee_fr.locals
        rfl (by rw [hfr_eq]; rfl) dtU32Ty_layout (by rw [hloc_map]; rfl) hsz4 $$ []
      · itrivial
      iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hout Hret_tok Hret_uninit Hdst Hcont] Hsl1
      iintro %th1 ⟨%id1, %addr1, ⟨%hpos1, %hal1, %hinb1, %hth1⟩, Htok1, H1_uninit⟩
      subst th1
      let p1_thin : MrThinPtr := { addr := addr1, provenance := some (id1, ()) }
      let p1_mr : MrPtr := p1_thin.widen none
      have hinb1_addr : SpecInt.inBounds p1_thin.addr .Unsigned (Target.ptrSize X86_64) = true :=
        dt_inBounds_u64_of_add4 addr1 hpos1 hinb1
      icases stackSlotTok_extract_info id1 .Stack addr1 dtSz4 dtAl4 $$ Htok1 with ⟨Htok1, #H1_info⟩
      ihave #H1_inb := live_place_inbounds_of_whole_alloc id1 .Stack addr1 dtSz4 dtAl4 $$ H1_info
      let loc1 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)) :=
        SpecMap.mk [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1_thin)]
      have hloc1_eq : callee_fr.locals.insertOnly ⟨mkName 1⟩ p1_thin = loc1 := by
        rw [hloc_map]; rfl
      let fr1_pre : StackFrame (BasicMem X86_64) := { callee_fr with locals := loc1 }
      iexists (callers ++ [caller_fr]), fr1_pre
      isplitr; · ipureintro; exact ⟨by rw [hloc1_eq], rfl⟩
      let fr1 : StackFrame (BasicMem X86_64) :=
        { callee_fr with locals := loc1, next_stmt := callee_fr.next_stmt + 1 }
      have hbb1 : fr1.func.blocks.get fr1.next_block = some blk0 := by rw [hfr_eq, hstart]; rfl
      ihave #Hlocal1 := mk_localPlace (frame := fr1) (x := 1) (id := id1) (ba := addr1)
        (ty := dtU32Ty) (sz := dtSz4) (al := dtAl4)
        (by rw [hfr_eq]; rfl) rfl $$ H1_info
      -- Block 0, Stmt 1: `Assign (Local 1) (Const 42)`
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr1 up blk0 _
        hbb1 (by dsimp only [fr1]; rw [hstmt0]; rfl) (by dsimp only [fr1]; rw [hstmt0]; rfl))
      inext
      let th1 : Thread (BasicMem X86_64) :=
        { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
      ihave Hass1 : LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          th1 (.Assign (.Local ⟨mkName 1⟩) (.Constant (.Int 42) dtU32Ty))
          (fun th' => iprop(⌜th' = th1⌝ ∗ live_place_pts X86_64 pc.env ⟨p1_mr, true⟩ (.own 1) (.Int 42) dtU32Ty)) $$ [H1_uninit]
      · iapply (lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F)
          th1 (.Local ⟨mkName 1⟩) (.Constant (.Int 42) dtU32Ty) _ _ .rfl)
        ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th1 fr1 1 id1 addr1
          dtU32Ty dtSz4 dtAl4 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlocal1
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H1_uninit] Hpl1
        iintro %pl1 %ty1 ⟨%hp1_eq, %hty1_eq⟩
        rw [show stackPlace id1 addr1 = ⟨p1_mr, true⟩ from rfl] at hp1_eq
        subst hp1_eq hty1_eq
        ihave Hvl1 := lval_const_int κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th1 42 dtU32Ty $$ []
        · itrivial
        iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H1_uninit] Hvl1
        iintro %mv %mty %hmv
        rcases hmv with ⟨rfl, rfl⟩
        isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, hwf_u32⟩
        isplitl [H1_uninit]; · iexact H1_uninit
        isplitr; · dsimp only [dtU32Ty]; iunfold val_valid; ipureintro; exact hcan42
        iintro H1_pts
        isplitr; · ipureintro; exact rfl
        iexact H1_pts
      iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hout Hret_tok Hret_uninit Hdst Hcont Htok1] Hass1
      iintro %th1' ⟨%hth1', H1_pts⟩
      subst th1'
      iexists (callers ++ [caller_fr]), fr1
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr1b : StackFrame (BasicMem X86_64) := { fr1 with next_stmt := fr1.next_stmt + 1 }
      have hbb1b : fr1b.func.blocks.get fr1b.next_block = some blk0 := by rw [hfr_eq, hstart]; rfl
      -- Block 0, Stmt 2: `StorageLive 2`
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr1b up blk0 _
        hbb1b (by dsimp only [fr1b, fr1]; rw [hstmt0]; rfl) (by dsimp only [fr1b, fr1]; rw [hstmt0]; rfl))
      inext
      let th1b : Thread (BasicMem X86_64) :=
        { stack := (callers ++ [caller_fr]) ++ [fr1b], state := .Enabled, unwind_payloads := up }
      ihave Hsl2 := dt_lstmt_storageLive κ0 γt γf TermPost tid (F := F) th1b (callers ++ [caller_fr]) fr1b
        ⟨mkName 2⟩ (.Ptr dtDynRawVoidPtrTy) ⟨8⟩ ⟨3⟩ fr1b.locals
        rfl (by rw [hfr_eq]; rfl) dtDynRawVoidPtrTy_layout rfl hsz8 $$ []
      · itrivial
      iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hout Hret_tok Hret_uninit Hdst Hcont Htok1 H1_pts] Hsl2
      iintro %th2 ⟨%id2, %addr2, ⟨_, _, _, %hth2⟩, Htok2, H2_uninit⟩
      subst th2
      let p2_thin : MrThinPtr := { addr := addr2, provenance := some (id2, ()) }
      let p2_mr : MrPtr := p2_thin.widen none
      icases stackSlotTok_extract_info id2 .Stack addr2 ⟨8⟩ ⟨3⟩ $$ Htok2 with ⟨Htok2, #H2_info⟩
      let loc2 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)) :=
        SpecMap.mk [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1_thin), (⟨mkName 2⟩, p2_thin)]
      let fr2_pre : StackFrame (BasicMem X86_64) := { fr1b with locals := loc2 }
      iexists (callers ++ [caller_fr]), fr2_pre
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr2 : StackFrame (BasicMem X86_64) := { fr1b with locals := loc2, next_stmt := fr1b.next_stmt + 1 }
      have hbb2 : fr2.func.blocks.get fr2.next_block = some blk0 := by rw [hfr_eq, hstart]; rfl
      ihave #Hlocal2 := mk_localPlace (frame := fr2) (x := 2) (id := id2) (ba := addr2)
        (ty := .Ptr dtDynRawVoidPtrTy) (sz := ⟨8⟩) (al := ⟨3⟩)
        (by rw [hfr_eq]; rfl) rfl $$ H2_info
      ihave #Hlocal1_2 := mk_localPlace (frame := fr2) (x := 1) (id := id1) (ba := addr1)
        (ty := dtU32Ty) (sz := dtSz4) (al := dtAl4)
        (by rw [hfr_eq]; rfl) rfl $$ H1_info
      -- Block 0, Stmt 3: `Assign (Local 2) (AddrOf (Local 1) dtDynRawVoidPtrTy)`
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr2 up blk0 _
        hbb2 (by dsimp only [fr2, fr1b, fr1]; rw [hstmt0]; rfl) (by dsimp only [fr2, fr1b, fr1]; rw [hstmt0]; rfl))
      inext
      let th2 : Thread (BasicMem X86_64) :=
        { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
      ihave Hass2 : LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          th2 (.Assign (.Local ⟨mkName 2⟩) (.AddrOf (.Local ⟨mkName 1⟩) dtDynRawVoidPtrTy))
          (fun th' => iprop(⌜th' = th2⌝ ∗
            live_place_pts X86_64 pc.env ⟨p2_mr, true⟩ (.own 1) (.Ptr p1_mr) (.Ptr dtDynRawVoidPtrTy))) $$ [H2_uninit]
      · iapply (lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F)
          th2 (.Local ⟨mkName 2⟩) (.AddrOf (.Local ⟨mkName 1⟩) dtDynRawVoidPtrTy) _ _ .rfl)
        ihave Hpl2 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th2 fr2 2 id2 addr2
          (.Ptr dtDynRawVoidPtrTy) ⟨8⟩ ⟨3⟩ (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) $$ Hlocal2
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H2_uninit] Hpl2
        iintro %pl2 %ty2 ⟨%hp2_eq, %hty2_eq⟩
        rw [show stackPlace id2 addr2 = ⟨p2_mr, true⟩ from rfl] at hp2_eq
        subst hp2_eq hty2_eq
        ihave Hvl2 : LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
            th2 (.AddrOf (.Local ⟨mkName 1⟩) dtDynRawVoidPtrTy)
            (fun mv mty => iprop(⌜mv = .Ptr p1_mr ∧ mty = .Ptr dtDynRawVoidPtrTy⌝)) $$ []
        · dsimp only [dtDynRawVoidPtrTy]
          iapply (lval_addrOf_raw κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th2
            (.Local ⟨mkName 1⟩) .None _ _ .rfl)
          ihave Hpl1_2 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th2 fr2 1 id1 addr1
            dtU32Ty dtSz4 dtAl4 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up) $$ Hlocal1_2
          iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl1_2
          iintro %pl %ty ⟨%hpl, %hty⟩
          rw [show stackPlace id1 addr1 = ⟨p1_mr, true⟩ from rfl] at hpl
          subst hpl hty
          isplitr; · ipureintro; refine ⟨by simp [th2], hinb1_addr, trivial⟩
          ipureintro; exact ⟨rfl, rfl⟩
        iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H2_uninit] Hvl2
        iintro %mv %mty %hmv
        rcases hmv with ⟨rfl, rfl⟩
        isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, hwf_raw⟩
        isplitl [H2_uninit]; · iexact H2_uninit
        isplitr
        · unfold dtDynRawVoidPtrTy; iapply (dt_val_valid_raw_none pc.env p1_mr hinb1_addr rfl); itrivial
        iintro H2_pts
        isplitr; · ipureintro; exact rfl
        iexact H2_pts
      iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hout Hret_tok Hret_uninit Hdst Hcont Htok1 H1_pts Htok2] Hass2
      iintro %th2' ⟨%hth2', H2_pts⟩
      subst th2'
      iexists (callers ++ [caller_fr]), fr2
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr2b : StackFrame (BasicMem X86_64) := { fr2 with next_stmt := fr2.next_stmt + 1 }
      have hbb2b : fr2b.func.blocks.get fr2b.next_block = some blk0 := by rw [hfr_eq, hstart]; rfl
      -- Block 0, Stmt 4: `StorageLive 3`
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr2b up blk0 _
        hbb2b (by dsimp only [fr2b, fr2, fr1b, fr1]; rw [hstmt0]; rfl) (by dsimp only [fr2b, fr2, fr1b, fr1]; rw [hstmt0]; rfl))
      inext
      let th2b : Thread (BasicMem X86_64) :=
        { stack := (callers ++ [caller_fr]) ++ [fr2b], state := .Enabled, unwind_payloads := up }
      ihave Hsl3 := dt_lstmt_storageLive κ0 γt γf TermPost tid (F := F) th2b (callers ++ [caller_fr]) fr2b
        ⟨mkName 3⟩ (.Ptr dtVTDynRefPtrTy) ⟨16⟩ ⟨3⟩ fr2b.locals
        rfl (by rw [hfr_eq]; rfl) dtVTDynRefPtrTy_layout rfl hsz16 $$ []
      · itrivial
      iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hout Hret_tok Hret_uninit Hdst Hcont Htok1 H1_pts Htok2 H2_pts] Hsl3
      iintro %th3 ⟨%id3, %addr3, ⟨_, _, _, %hth3⟩, Htok3, H3_uninit⟩
      subst th3
      let p3_thin : MrThinPtr := { addr := addr3, provenance := some (id3, ()) }
      let p3_mr : MrPtr := p3_thin.widen none
      icases stackSlotTok_extract_info id3 .Stack addr3 ⟨16⟩ ⟨3⟩ $$ Htok3 with ⟨Htok3, #H3_info⟩
      let loc3 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)) :=
        SpecMap.mk [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1_thin), (⟨mkName 2⟩, p2_thin), (⟨mkName 3⟩, p3_thin)]
      let fr3_pre : StackFrame (BasicMem X86_64) := { fr2b with locals := loc3 }
      iexists (callers ++ [caller_fr]), fr3_pre
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr3 : StackFrame (BasicMem X86_64) := { fr2b with locals := loc3, next_stmt := fr2b.next_stmt + 1 }
      have hbb3 : fr3.func.blocks.get fr3.next_block = some blk0 := by rw [hfr_eq, hstart]; rfl
      ihave #Hlocal3 := mk_localPlace (frame := fr3) (x := 3) (id := id3) (ba := addr3)
        (ty := .Ptr dtVTDynRefPtrTy) (sz := ⟨16⟩) (al := ⟨3⟩)
        (by rw [hfr_eq]; rfl) rfl $$ H3_info
      ihave #Hlocal2_3 := mk_localPlace (frame := fr3) (x := 2) (id := id2) (ba := addr2)
        (ty := .Ptr dtDynRawVoidPtrTy) (sz := ⟨8⟩) (al := ⟨3⟩)
        (by rw [hfr_eq]; rfl) rfl $$ H2_info
      -- Block 0, Stmt 5: `Assign (Local 3) (ConstructWidePointer (Load 2) (VTablePointer dtVt0Name))`
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr3 up blk0 _
        hbb3 (by dsimp only [fr3, fr2b, fr2, fr1b, fr1]; rw [hstmt0]; rfl)
        (by dsimp only [fr3, fr2b, fr2, fr1b, fr1]; rw [hstmt0]; rfl))
      inext
      let th3 : Thread (BasicMem X86_64) :=
        { stack := (callers ++ [caller_fr]) ++ [fr3], state := .Enabled, unwind_payloads := up }
      let d_ptr : MrPtr := p1_thin.widen (some (.VTablePointer vtPtr))
      have hvt_lk : pc.env.vtableLookup vtPtr = .ret dtVTable0 :=
        vtableLookup_of_vtableFromPtr pc.env vtPtr dtVTable0 hvt_from
      have hd_sz : pc.env.computeSize dtDynTraitPointee.layout d_ptr.metadata = .ret dtSz4 := by
        unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign dtDynTraitPointee
        dsimp only [d_ptr, ThinPointer.widen]
        rw [hvt_lk]
        rfl
      have hd_al : pc.env.computeAlign dtDynTraitPointee.layout d_ptr.metadata = .ret dtAl4 := by
        unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign dtDynTraitPointee
        dsimp only [d_ptr, ThinPointer.widen]
        rw [hvt_lk]
        rfl
      have hvalid_d : (emp : IProp GF) ⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy) := by
        iintro _
        unfold val_valid ptr_valid
        dsimp only [PtrType.metaKind, PtrType.safePointee, dtVTDynRefPtrTy]
        isplitr; · ipureintro; exact hinb1_addr
        isplitr; · ipureintro; exact ⟨hvt_inb, dtVTable0, hvt_from, rfl⟩
        iexists dtSz4, dtAl4
        ipureintro; exact ⟨hd_sz, hd_al, by decide, Int.ne_of_gt hpos1, hal1, rfl⟩
      ihave Hass3 : LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          th3 (.Assign (.Local ⟨mkName 3⟩)
            (.BinOp (.ConstructWidePointer dtVTDynRefPtrTy) (.Load (.Local ⟨mkName 2⟩))
              (.Constant (.VTablePointer dtVt0Name) (.Ptr dtDynVtPtrTy))))
          (fun th' => iprop(⌜th' = th3⌝ ∗
            live_place_pts X86_64 pc.env ⟨p1_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
            stackSlotTok X86_64 id1 .Stack addr1 dtSz4 dtAl4 ∗
            live_place_pts X86_64 pc.env ⟨p2_mr, true⟩ (.own 1) (.Ptr p1_mr) (.Ptr dtDynRawVoidPtrTy) ∗
            live_place_pts X86_64 pc.env ⟨p3_mr, true⟩ (.own 1) (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy))) $$
          [H1_pts Htok1 H2_pts H3_uninit]
      · iapply (lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F)
          th3 (.Local ⟨mkName 3⟩)
          (.BinOp (.ConstructWidePointer dtVTDynRefPtrTy) (.Load (.Local ⟨mkName 2⟩))
            (.Constant (.VTablePointer dtVt0Name) (.Ptr dtDynVtPtrTy)))
          _ _ .rfl)
        ihave Hpl3 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th3 fr3 3 id3 addr3
          (.Ptr dtVTDynRefPtrTy) ⟨16⟩ ⟨3⟩ (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr3 .Enabled up) $$ Hlocal3
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
          [H1_pts Htok1 H2_pts H3_uninit] Hpl3
        iintro %pl3 %ty3 ⟨%hp3_eq, %hty3_eq⟩
        rw [show stackPlace id3 addr3 = ⟨p3_mr, true⟩ from rfl] at hp3_eq
        subst hp3_eq hty3_eq
        ihave Hvl3 : LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
            th3 (.BinOp (.ConstructWidePointer dtVTDynRefPtrTy) (.Load (.Local ⟨mkName 2⟩))
              (.Constant (.VTablePointer dtVt0Name) (.Ptr dtDynVtPtrTy)))
            (fun mv mty => iprop(live_place_pts X86_64 pc.env ⟨p1_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
              stackSlotTok X86_64 id1 .Stack addr1 dtSz4 dtAl4 ∗
              live_place_pts X86_64 pc.env ⟨p2_mr, true⟩ (.own 1) (.Ptr p1_mr) (.Ptr dtDynRawVoidPtrTy) ∗
              ⌜mv = .Ptr d_ptr ∧ mty = .Ptr dtVTDynRefPtrTy⌝)) $$ [H1_pts Htok1 H2_pts]
        · iapply (lval_constructWidePointer_vtable_safe κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
            (E := ⊤) (F₁ := F) (F₂ := F) (F₃ := F)
            th3 dtVTDynRefPtrTy dtDynTraitPointee dtDynTraitName
            (.Load (.Local ⟨mkName 2⟩)) (.Constant (.VTablePointer dtVt0Name) (.Ptr dtDynVtPtrTy))
            rfl rfl _
            iprop(live_place_pts X86_64 pc.env ⟨p1_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
              stackSlotTok X86_64 id1 .Stack addr1 dtSz4 dtAl4 ∗
              live_place_pts X86_64 pc.env ⟨p2_mr, true⟩ (.own 1) (.Ptr p1_mr) (.Ptr dtDynRawVoidPtrTy) ∗
              localPlace X86_64 fr3 2 id2 addr2 (.Ptr dtDynRawVoidPtrTy) ⟨8⟩ ⟨3⟩))
          · iintro ⟨H1p, Htk1, H2p, #Hloc2_3⟩
            irevert H2p
            rw [show ({ ptr := p2_mr, aligned := true } : MrPlace) = stackPlace id2 addr2 from rfl]
            iintro H2p
            ihave Hld2 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
              (F := F) th3 fr3 2 id2 addr2 (.Ptr dtDynRawVoidPtrTy) ⟨8⟩ ⟨3⟩ (.own 1) (.Ptr p1_mr)
              (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr3 .Enabled up) hwf_raw hno_raw $$ Hloc2_3 H2p
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H1p Htk1] Hld2
            iintro %lv %lty ⟨⟨%hlv, %hlty⟩, H2p'⟩
            subst hlv hlty
            irevert H2p'
            rw [show stackPlace id2 addr2 = ({ ptr := p2_mr, aligned := true } : MrPlace) from rfl]
            iintro H2p'
            ihave Hvt_c := lval_const_vtablePointer_pure κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
              th3 dtVt0Name (.Ptr dtDynVtPtrTy) vtPtr hvt_get $$ []
            · itrivial
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H1p Htk1 H2p'] Hvt_c
            iintro %rv %rty %hrv
            rcases hrv with ⟨rfl, rfl⟩
            icases ptr_inbounds_alive_of_stackSlotTok_live pc.env id1 .Stack ⟨p1_mr, true⟩ (.own 1) (.Int 42)
              dtU32Ty dtSz4 dtAl4 rfl rfl rfl dtU32Ty_layout $$ [Htk1 H1p] with
              ⟨Htk1, %dq_al, Hpi, Hclose_pi⟩
            · isplitl [Htk1]; · dsimp only [p1_mr, ThinPointer.widen, p1_thin]; iexact Htk1
              iexact H1p
            irevert Htk1 Hpi Hclose_pi
            dsimp only [p1_mr, ThinPointer.widen, p1_thin]
            iintro Htk1 Hpi Hclose_pi
            iexists p1_thin, vtPtr, dtVTable0, dq_al
            isplitr
            · ipureintro
              refine ⟨rfl, rfl, hinb1_addr, hvt_inb, hvt_from, rfl, by decide, Int.ne_of_gt hpos1, hal1, rfl⟩
            isplitl [Hpi]; · dsimp only [dtVTable0]; iexact Hpi
            iintro Hpi'
            ihave H1p' := Hclose_pi $$ [Hpi']
            · irevert Hpi'; dsimp only [dtVTable0]; iintro Hpi'; iexact Hpi'
            iframe H1p' Htk1 H2p'
            ipureintro; exact ⟨rfl, rfl⟩
          · isplitl [H1_pts]; · iexact H1_pts
            isplitl [Htok1]; · iexact Htok1
            isplitl [H2_pts]; · iexact H2_pts
            iexact Hlocal2_3
        iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H3_uninit] Hvl3
        iintro %mv %mty ⟨H1p', Htk1, H2p', %hmv, %hty⟩
        subst hmv hty
        isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, hwf_dyn⟩
        isplitl [H3_uninit]; · iexact H3_uninit
        isplitr; · iapply hvalid_d; itrivial
        iintro H3_pts
        isplitr; · ipureintro; exact rfl
        iframe H1p' Htk1 H2p' H3_pts
      iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hout Hret_tok Hret_uninit Hdst Hcont Htok2 Htok3] Hass3
      iintro %th3' ⟨%hth3', H1_pts, Htok1, H2_pts, H3_pts⟩
      subst th3'
      iexists (callers ++ [caller_fr]), fr3
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr3b : StackFrame (BasicMem X86_64) := { fr3 with next_stmt := fr3.next_stmt + 1 }
      have hbb3b : fr3b.func.blocks.get fr3b.next_block = some blk0 := by rw [hfr_eq, hstart]; rfl
      -- Block 0, Stmt 6: `StorageLive 4`
      iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr3b up blk0 _
        hbb3b (by dsimp only [fr3b, fr3, fr2b, fr2, fr1b, fr1]; rw [hstmt0]; rfl)
        (by dsimp only [fr3b, fr3, fr2b, fr2, fr1b, fr1]; rw [hstmt0]; rfl))
      inext
      let th3b : Thread (BasicMem X86_64) :=
        { stack := (callers ++ [caller_fr]) ++ [fr3b], state := .Enabled, unwind_payloads := up }
      ihave Hsl4 := dt_lstmt_storageLive κ0 γt γf TermPost tid (F := F) th3b (callers ++ [caller_fr]) fr3b
        ⟨mkName 4⟩ dtU32Ty dtSz4 dtAl4 fr3b.locals
        rfl (by rw [hfr_eq]; rfl) dtU32Ty_layout rfl hsz4 $$ []
      · itrivial
      iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
        [Hout Hret_tok Hret_uninit Hdst Hcont Htok1 H1_pts Htok2 H2_pts Htok3 H3_pts] Hsl4
      iintro %th4 ⟨%id4, %addr4, ⟨_, _, _, %hth4⟩, Htok4, H4_uninit⟩
      subst th4
      let p4_thin : MrThinPtr := { addr := addr4, provenance := some (id4, ()) }
      let p4_mr : MrPtr := p4_thin.widen none
      icases stackSlotTok_extract_info id4 .Stack addr4 dtSz4 dtAl4 $$ Htok4 with ⟨Htok4, #H4_info⟩
      let loc4 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)) :=
        SpecMap.mk [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1_thin), (⟨mkName 2⟩, p2_thin), (⟨mkName 3⟩, p3_thin), (⟨mkName 4⟩, p4_thin)]
      let fr4_pre : StackFrame (BasicMem X86_64) := { fr3b with locals := loc4 }
      iexists (callers ++ [caller_fr]), fr4_pre
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr4 : StackFrame (BasicMem X86_64) := { fr3b with locals := loc4, next_stmt := fr3b.next_stmt + 1 }
      have hbb4 : fr4.func.blocks.get fr4.next_block = some blk0 := by rw [hfr_eq, hstart]; rfl
      ihave #Hlocal4 := mk_localPlace (frame := fr4) (x := 4) (id := id4) (ba := addr4)
        (ty := dtU32Ty) (sz := dtSz4) (al := dtAl4)
        (by rw [hfr_eq]; rfl) rfl $$ H4_info
      ihave #Hlocal3_4 := mk_localPlace (frame := fr4) (x := 3) (id := id3) (ba := addr3)
        (ty := .Ptr dtVTDynRefPtrTy) (sz := ⟨16⟩) (al := ⟨3⟩)
        (by rw [hfr_eq]; rfl) rfl $$ H3_info
      -- Block 0, Terminator: `Call dyn_dispatch (.ByValue (Load 3)) -> Local 4, next blk1`
      iapply (lcfg_call_uninit_spec polyTrait_widePtrWf κ0 γt γf TermPost tid (F := F)
        (fun _ _ => iprop(⌜False⌝)) (callers ++ [caller_fr]) fr4 up blk0
        (.Constant (.FnPointer ⟨mkName 2⟩) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 3⟩))] (.Local ⟨mkName 4⟩) ⟨mkName 1⟩ none
        (dynDispatchSpecs pc p1_mr 42) ⟨mkName 2⟩ dtDynDispatchFn (dtDynDispatchSpec pc p1_mr 42)
        iprop(live_place_pts X86_64 pc.env ⟨p1_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
          stackSlotTok X86_64 id1 .Stack addr1 dtSz4 dtAl4 ∗
          live_place_pts X86_64 pc.env ⟨p3_mr, true⟩ (.own 1) (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy) ∗
          live_place_pts_uninit X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) dtU32Ty ∗
          output_is pc.env.stdout "" ∗
          stackSlotTok X86_64 id2 .Stack addr2 ⟨8⟩ ⟨3⟩ ∗
          live_place_pts X86_64 pc.env ⟨p2_mr, true⟩ (.own 1) (.Ptr p1_mr) (.Ptr dtDynRawVoidPtrTy) ∗
          stackSlotTok X86_64 id3 .Stack addr3 ⟨16⟩ ⟨3⟩ ∗
          stackSlotTok X86_64 id4 .Stack addr4 dtSz4 dtAl4 ∗
          stackSlotTok X86_64 ret_id .Stack ret_ptr.addr Size.ZERO Align.ONE ∗
          live_place_pts_uninit X86_64 pc.env ⟨ret_ptr.widen none, true⟩ (.own 1) MiniRust.unitTy ∗
          live_place_pts_uninit X86_64 pc.env ⟨caller_ret_ptr.widen none, true⟩ (.own 1) MiniRust.unitTy ∗
          localPlace X86_64 fr4 4 id4 addr4 dtU32Ty dtSz4 dtAl4 ∗
          localPlace X86_64 fr4 3 id3 addr3 (.Ptr dtVTDynRefPtrTy) ⟨16⟩ ⟨3⟩ ∗
          live_place_inbounds X86_64 ⟨p1_mr, true⟩ dtSz4 ∗
          (∀ ret_val caller_th',
            ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
            (⌜ret_val = unitValue⌝ ∗ output_is pc.env.stdout "42\n") -∗
            NaPool γt F -∗
            live_place_pts X86_64 pc.env ⟨caller_ret_ptr.widen none, true⟩ (.own 1) ret_val MiniRust.unitTy -∗
            threadWP pc.env TermPost tid caller_th'))
        hbb4 (by dsimp only [fr4, fr3b, fr3, fr2b, fr2, fr1b, fr1]; rw [hstmt0]; rfl) rfl hfn_disp_prog
        (by dsimp [dynDispatchSpecs]; rw [show ((⟨mkName 2⟩ : FnName) == ⟨mkName 1⟩) = false from by decide]; rfl))
      · iintro ⟨H1p, Htk1, H3p, H4u, Hout0, Htk2, H2p, Htk3, Htk4, Hrtk, Hrun, Hdst, #Hloc4_p, #Hloc3_4p, #H1_inb_p, Hcont⟩
        let th4 : Thread (BasicMem X86_64) :=
          { stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up }
        isplitr
        · iapply (dynDispatchSpecs_verified pc TermPost hpc_prog hfn_impl p1_mr 42)
        ihave Hpl4 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th4 fr4 4 id4 addr4
          dtU32Ty dtSz4 dtAl4 (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr4 .Enabled up) $$ Hloc4_p
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
          [H1p Htk1 H3p H4u Hout0 Htk2 H2p Htk3 Htk4 Hrtk Hrun Hdst Hcont] Hpl4
        iintro %ret_p4 %ret_t4 ⟨%hret4_eq, %hret4_ty⟩
        rw [show stackPlace id4 addr4 = ⟨p4_mr, true⟩ from rfl] at hret4_eq
        subst hret4_eq hret4_ty
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        isplitl [H4u]; · iexact H4u
        ihave Hfn_vl := lval_const_fnPointer κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
          th4 ⟨mkName 2⟩ (.Ptr .FnPtr) dispPtr hfn_disp_get $$ []
        · itrivial
        iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
          [H1p Htk1 H3p Hout0 Htk2 H2p Htk3 Htk4 Hrtk Hrun Hdst Hcont] Hfn_vl
        iintro %cal_v %cal_t %hcal
        rcases hcal with ⟨rfl, rfl⟩
        isplitr; · ipureintro; exact hdisp_from
        icases live_place_pts_extract_valid pc.env ⟨p3_mr, true⟩ (.own 1) (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy) $$ H3p with
          ⟨H3p, H3_val⟩
        icases ptr_inbounds_alive_of_stackSlotTok_live pc.env id1 .Stack ⟨p1_mr, true⟩ (.own 1) (.Int 42)
          dtU32Ty dtSz4 dtAl4 rfl rfl rfl dtU32Ty_layout $$ [Htk1 H1p] with
          ⟨Htk1, %dq_al, Hpi, Hclose_pi⟩
        · isplitl [Htk1]; · dsimp only [p1_mr, ThinPointer.widen, p1_thin]; iexact Htk1
          iexact H1p
        irevert Htk1 Hpi Hclose_pi
        dsimp only [p1_mr, ThinPointer.widen, p1_thin]
        iintro Htk1 Hpi Hclose_pi
        have hd_deref : ptr_inbounds_alive X86_64 p1_thin dtSz4.bytes dq_al ⊢@{IProp GF}
            WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy)).run) @>
              langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
              {{ fun _ => ptr_inbounds_alive X86_64 p1_thin dtSz4.bytes dq_al }} :=
          iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) NoErrPost tid pc.env d_ptr dtVTDynRefPtrTy _ _
            (iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) NoErrPost tid pc.env d_ptr dtVTDynRefPtrTy
              dtDynTraitPointee dtSz4 dq_al rfl hd_sz)
        ihave Hargs_wp : LArgListWP κ0 γt γf (threadWP pc.env TermPost) tid F F th4
            [.ByValue (.Load (.Local ⟨mkName 3⟩))]
            (fun evalArgs => iprop(live_place_pts X86_64 pc.env ⟨p3_mr, true⟩ (.own 1) (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy) ∗
              ptr_inbounds_alive X86_64 p1_thin dtSz4.bytes dq_al ∗
              ⌜evalArgs = [(.Ptr d_ptr, .Ptr dtVTDynRefPtrTy)]⌝)) $$ [H3p Hpi]
        · iapply (LArgListWP_cons κ0 γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F)
            th4 (.ByValue (.Load (.Local ⟨mkName 3⟩))) [] _
            iprop(live_place_pts X86_64 pc.env ⟨p3_mr, true⟩ (.own 1) (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy) ∗
              ptr_inbounds_alive X86_64 p1_thin dtSz4.bytes dq_al ∗
              localPlace X86_64 fr4 3 id3 addr3 (.Ptr dtVTDynRefPtrTy) ⟨16⟩ ⟨3⟩))
          · iintro ⟨H3p, Hpi, #Hloc3_4_inner⟩
            irevert H3p
            rw [show ({ ptr := p3_mr, aligned := true } : MrPlace) = stackPlace id3 addr3 from rfl]
            iintro H3p
            ihave Hld3 := lval_load_local_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th4 fr4
              3 id3 addr3 (.Ptr dtVTDynRefPtrTy) ⟨16⟩ ⟨3⟩ (.own 1) (.Ptr d_ptr)
              (ptr_inbounds_alive X86_64 p1_thin dtSz4.bytes dq_al)
              (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr4 .Enabled up)
              hwf_dyn hd_deref $$ Hloc3_4_inner H3p Hpi
            iapply (larg_byValue κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th4 (.Load (.Local ⟨mkName 3⟩)))
            iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hld3
            iintro %av %aty ⟨⟨%hav, %haty⟩, H3p', Hpi'⟩
            subst hav haty
            irevert H3p'
            rw [show stackPlace id3 addr3 = ({ ptr := p3_mr, aligned := true } : MrPlace) from rfl]
            iintro H3p'
            ihave Hnil := LArgListWP_nil κ0 γt γf (threadWP pc.env TermPost) tid (F := F) th4 $$ []
            · itrivial
            iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env TermPost) tid) $$ [H3p' Hpi'] Hnil
            iintro %vs %hvs; subst hvs
            iframe H3p' Hpi'
            ipureintro; rfl
          · isplitl [H3p]; · iexact H3p
            isplitl [Hpi]; · iexact Hpi
            iexact Hloc3_4p
        iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env TermPost) tid) $$
          [Htk1 Hclose_pi H3_val Hout0 Htk2 H2p Htk3 Htk4 Hrtk Hrun Hdst Hcont] Hargs_wp
        iintro %evalArgs ⟨H3p', Hpi', %heval⟩
        subst heval
        ihave H1p' := Hclose_pi $$ [Hpi']
        · iexact Hpi'
        iexists dtU32Ty
        isplitr
        · ipureintro
          refine ⟨hpc_prog ▸ dtDynDispatchFn_wf, dtDynDispatchFn_validSize, rfl, rfl, dtCheckAbi_u32, rfl, ?_⟩
          intro loc cval cty hmem
          simp only [dtDynDispatchFn, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl, rfl⟩
          exact ⟨.Ptr dtVTDynRefPtrTy, rfl, by rw [checkAbiCompatibility.eq_def]; simp [dtVTDynRefPtrTy, PtrType.metaKind]; rfl, hwf_dyn⟩
        isplitl [H3_val]
        · dsimp only [listSep]; isplitl [H3_val]; · iexact H3_val
          itrivial
        isplitl [H1p']
        · dsimp only [dtDynDispatchSpec]
          iexists d_ptr, vtPtr
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, hal1, hinb1_addr, hvt_inb, hvt_from, hcan42⟩
          isplitl [H1p']; · iexact H1p'
          iexact H1_inb_p
        iintro %ret_val %caller_th1 %hjmp1 Hpost_disp H4_pts
        irevert Hpost_disp
        dsimp only [dtDynDispatchSpec]
        iintro ⟨⟨%hrv, _⟩, H1p_ret⟩
        subst hrv
        icases stackSlotTok_extract_info id4 .Stack addr4 dtSz4 dtAl4 $$ Htk4 with ⟨Htk4, #H4_info⟩
        icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr Size.ZERO Align.ONE $$ Hrtk with ⟨Hrtk, #Hret_info⟩
        have hth1_eq : caller_th1 =
            { stack := (callers ++ [caller_fr]) ++ [fr4.jumpToBlock ⟨mkName 1⟩],
              state := .Enabled, unwind_payloads := up } := by
          have hjmp' := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr4 .Enabled up ⟨mkName 1⟩
          rw [hjmp'] at hjmp1; cases hjmp1; rfl
        subst hth1_eq
        let fr5 : StackFrame (BasicMem X86_64) := fr4.jumpToBlock ⟨mkName 1⟩
        have hbb5 : fr5.func.blocks.get fr5.next_block = some blk1 := by
          dsimp only [fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
        have hst5_eq : fr5.next_stmt = 0 := rfl
        -- Block 1, Stmt 0: `StorageLive 5`
        iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr5 up blk1 _
          hbb5 (by rw [hst5_eq]; rfl) (by rw [hst5_eq]; rfl))
        inext
        let th5 : Thread (BasicMem X86_64) :=
          { stack := (callers ++ [caller_fr]) ++ [fr5], state := .Enabled, unwind_payloads := up }
        ihave Hsl5 := dt_lstmt_storageLive κ0 γt γf TermPost tid (F := F) th5 (callers ++ [caller_fr]) fr5
          ⟨mkName 5⟩ .Bool ⟨1⟩ Align.ONE fr5.locals
          rfl (by dsimp only [fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) dtBoolTy_layout rfl hsz1 $$ []
        · itrivial
        iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
          [H1p_ret H4_pts Hout0 Htk4 Htk3 H3p' Htk2 H2p Htk1 Hrtk Hrun Hdst Hcont] Hsl5
        iintro %th5' ⟨%id5, %addr5, ⟨_, _, _, %hth5⟩, Htok5, H5_uninit⟩
        subst th5'
        let p5_thin : MrThinPtr := { addr := addr5, provenance := some (id5, ()) }
        let p5_mr : MrPtr := p5_thin.widen none
        icases stackSlotTok_extract_info id5 .Stack addr5 ⟨1⟩ Align.ONE $$ Htok5 with ⟨Htok5, #H5_info⟩
        let loc5 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)) :=
          SpecMap.mk [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1_thin), (⟨mkName 2⟩, p2_thin),
            (⟨mkName 3⟩, p3_thin), (⟨mkName 4⟩, p4_thin), (⟨mkName 5⟩, p5_thin)]
        have hloc5_eq : fr5.locals.insertOnly ⟨mkName 5⟩ p5_thin = loc5 := rfl
        let fr6_pre : StackFrame (BasicMem X86_64) := { fr5 with locals := loc5 }
        iexists (callers ++ [caller_fr]), fr6_pre
        isplitr; · ipureintro; exact ⟨by rw [hloc5_eq], rfl⟩
        let fr6 : StackFrame (BasicMem X86_64) := { fr5 with locals := loc5, next_stmt := fr5.next_stmt + 1 }
        have hbb6 : fr6.func.blocks.get fr6.next_block = some blk1 := by
          dsimp only [fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
        ihave #Hlocal5 := mk_localPlace (frame := fr6) (x := 5) (id := id5) (ba := addr5)
          (ty := .Bool) (sz := ⟨1⟩) (al := Align.ONE)
          (by dsimp only [fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) rfl $$ H5_info
        ihave #Hlocal4_6 := mk_localPlace (frame := fr6) (x := 4) (id := id4) (ba := addr4)
          (ty := dtU32Ty) (sz := dtSz4) (al := dtAl4)
          (by dsimp only [fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) rfl $$ H4_info
        -- Block 1, Stmt 1: `Assign (Local 5) (BinOp (Rel Eq) (Load 4) (Const 42))`
        iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr6 up blk1 _
          hbb6 (by dsimp only [fr6]; rw [hst5_eq]; rfl) (by dsimp only [fr6]; rw [hst5_eq]; rfl))
        inext
        let th6 : Thread (BasicMem X86_64) :=
          { stack := (callers ++ [caller_fr]) ++ [fr6], state := .Enabled, unwind_payloads := up }
        ihave Hass5 : LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
            th6 (.Assign (.Local ⟨mkName 5⟩)
              (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName 4⟩)) (.Constant (.Int 42) dtU32Ty)))
            (fun th' => iprop(⌜th' = th6⌝ ∗
              live_place_pts X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
              live_place_pts X86_64 pc.env ⟨p5_mr, true⟩ (.own 1) (.Bool true) .Bool)) $$
            [H4_pts H5_uninit]
        · iapply (lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F)
            th6 (.Local ⟨mkName 5⟩)
            (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName 4⟩)) (.Constant (.Int 42) dtU32Ty))
            _ _ .rfl)
          ihave Hpl5 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th6 fr6 5 id5 addr5
            .Bool ⟨1⟩ Align.ONE (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr6 .Enabled up) $$ Hlocal5
          iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H4_pts H5_uninit] Hpl5
          iintro %pl5 %ty5 ⟨%hp5_eq, %hty5_eq⟩
          rw [show stackPlace id5 addr5 = ⟨p5_mr, true⟩ from rfl] at hp5_eq
          subst hp5_eq hty5_eq
          ihave Hvl5 : LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
              th6 (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName 4⟩)) (.Constant (.Int 42) dtU32Ty))
              (fun mv mty => iprop(live_place_pts X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
                ⌜mv = .Bool true ∧ mty = .Bool⌝)) $$ [H4_pts]
          · iapply (lval_binOp_rel_int κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
              (E := ⊤) (F₁ := F) (F₂ := F) (F₃ := F)
              th6 .Eq (.Load (.Local ⟨mkName 4⟩)) (.Constant (.Int 42) dtU32Ty) _
              iprop(live_place_pts X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
                localPlace X86_64 fr6 4 id4 addr4 dtU32Ty dtSz4 dtAl4))
            · iintro ⟨H4p, #Hloc4_6p⟩
              irevert H4p
              rw [show ({ ptr := p4_mr, aligned := true } : MrPlace) = stackPlace id4 addr4 from rfl]
              iintro H4p
              ihave Hld4 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
                (F := F) th6 fr6 4 id4 addr4 dtU32Ty dtSz4 dtAl4 (.own 1) (.Int 42)
                (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr6 .Enabled up) hwf_u32 hno_u32 $$ Hloc4_6p H4p
              iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hld4
              iintro %lv %lty ⟨⟨%hlv, %hlty⟩, H4p'⟩
              subst hlv hlty
              irevert H4p'
              rw [show stackPlace id4 addr4 = ({ ptr := p4_mr, aligned := true } : MrPlace) from rfl]
              iintro H4p'
              ihave Hc42 := lval_const_int κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th6 42 dtU32Ty $$ []
              · itrivial
              iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H4p'] Hc42
              iintro %rv %rty %hrv
              rcases hrv with ⟨rfl, rfl⟩
              iexists dtU32Int, 42, 42
              isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
              isplitl [H4p']; · iexact H4p'
              ipureintro; exact ⟨rfl, rfl⟩
            · isplitl [H4_pts]; · iexact H4_pts
              iexact Hlocal4_6
          iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H5_uninit] Hvl5
          iintro %mv %mty ⟨H4p', %hbool_eq⟩
          rcases hbool_eq with ⟨rfl, rfl⟩
          isplitr; · ipureintro; exact ⟨rfl, polyTrait_widePtrWf, hwf_bool⟩
          isplitl [H5_uninit]; · iexact H5_uninit
          isplitr; · iunfold val_valid; ipureintro; exact trivial
          iintro H5_pts
          isplitr; · ipureintro; exact rfl
          iframe H4p' H5_pts
        iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
          [H1p_ret Hout0 Htok5 Htk4 Htk3 H3p' Htk2 H2p Htk1 Hrtk Hrun Hdst Hcont] Hass5
        iintro %th6' ⟨%hth6', H4_pts, H5_pts⟩
        subst th6'
        iexists (callers ++ [caller_fr]), fr6
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        let fr7 : StackFrame (BasicMem X86_64) := { fr6 with next_stmt := fr6.next_stmt + 1 }
        have hbb7 : fr7.func.blocks.get fr7.next_block = some blk1 := by
          dsimp only [fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
        have hst7_eq : fr7.next_stmt = blk1.statements.len := by dsimp only [fr7, fr6]; rw [hst5_eq]; rfl
        ihave #Hlocal5_7 := mk_localPlace (frame := fr7) (x := 5) (id := id5) (ba := addr5)
          (ty := .Bool) (sz := ⟨1⟩) (al := Align.ONE)
          (by dsimp only [fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) rfl $$ H5_info
        ihave #Hlocal0_7 := mk_localPlace (frame := fr7) (x := 0) (id := ret_id) (ba := ret_ptr.addr)
          (ty := MiniRust.unitTy) (sz := Size.ZERO) (al := Align.ONE)
          (by dsimp only [fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl)
          (by dsimp only [fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [← hret_ptr_eq]; rfl) $$ Hret_info
        -- Block 1, Terminator: `Intrinsic .Assume [Load 5] -> Local 0, next blk2`
        iapply (lcfg_intrinsic_assume polyTrait_widePtrWf κ0 γt γf TermPost tid (F := F)
          (fun _ _ => iprop(⌜False⌝))
          (callers ++ [caller_fr]) fr7 up blk1 [.Load (.Local ⟨mkName 5⟩)] (.Local ⟨mkName 0⟩) ⟨mkName 2⟩
          hbb7 (by rw [hst7_eq]; rfl) rfl hwf_unit
          iprop(live_place_pts X86_64 pc.env ⟨p5_mr, true⟩ (.own 1) (.Bool true) .Bool ∗
            live_place_pts_uninit X86_64 pc.env ⟨ret_ptr.widen none, true⟩ (.own 1) MiniRust.unitTy ∗
            live_place_pts X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
            output_is pc.env.stdout "" ∗
            stackSlotTok X86_64 id5 .Stack addr5 ⟨1⟩ Align.ONE ∗
            stackSlotTok X86_64 id4 .Stack addr4 dtSz4 dtAl4 ∗
            stackSlotTok X86_64 id3 .Stack addr3 ⟨16⟩ ⟨3⟩ ∗
            live_place_pts X86_64 pc.env ⟨p3_mr, true⟩ (.own 1) (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy) ∗
            stackSlotTok X86_64 id2 .Stack addr2 ⟨8⟩ ⟨3⟩ ∗
            live_place_pts X86_64 pc.env ⟨p2_mr, true⟩ (.own 1) (.Ptr p1_mr) (.Ptr dtDynRawVoidPtrTy) ∗
            stackSlotTok X86_64 id1 .Stack addr1 dtSz4 dtAl4 ∗
            live_place_pts X86_64 pc.env ⟨p1_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
            stackSlotTok X86_64 ret_id .Stack ret_ptr.addr Size.ZERO Align.ONE ∗
            live_place_pts_uninit X86_64 pc.env ⟨caller_ret_ptr.widen none, true⟩ (.own 1) MiniRust.unitTy ∗
            localPlace X86_64 fr7 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
            localPlace X86_64 fr7 5 id5 addr5 .Bool ⟨1⟩ Align.ONE ∗
            (∀ ret_val caller_th',
              ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
                Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
              (⌜ret_val = unitValue⌝ ∗ output_is pc.env.stdout "42\n") -∗
              NaPool γt F -∗
              live_place_pts X86_64 pc.env ⟨caller_ret_ptr.widen none, true⟩ (.own 1) ret_val MiniRust.unitTy -∗
              threadWP pc.env TermPost tid caller_th')))
        · iintro ⟨H5p, Hrun, H4p, Hout0, Htk5, Htk4, Htk3, H3p, Htk2, H2p, Htk1, H1p, Hrtk, Hdst, #Hloc0_7p, #Hloc5_7p, Hcont⟩
          let th7 : Thread (BasicMem X86_64) :=
            { stack := (callers ++ [caller_fr]) ++ [fr7], state := .Enabled, unwind_payloads := up }
          ihave Hpl0_7 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th7 fr7 0 ret_id ret_ptr.addr
            MiniRust.unitTy Size.ZERO Align.ONE (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr7 .Enabled up) $$ Hloc0_7p
          iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [H5p Hrun H4p Hout0 Htk5 Htk4 Htk3 H3p Htk2 H2p Htk1 H1p Hrtk Hdst Hcont] Hpl0_7
          iintro %ret_p0 %ret_t0 ⟨%hret0_eq, %hret0_ty⟩
          rw [show stackPlace ret_id ret_ptr.addr = ⟨ret_ptr.widen none, true⟩ from by rw [hret_ptr_eq]; rfl] at hret0_eq
          subst hret0_eq hret0_ty
          ihave Hvt7 : LValTypedListWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th7
              [.Load (.Local ⟨mkName 5⟩)]
              (fun evalArgs => iprop(live_place_pts X86_64 pc.env ⟨p5_mr, true⟩ (.own 1) (.Bool true) .Bool ∗
                ⌜evalArgs = [(.Bool true, .Bool)]⌝)) $$ [H5p]
          · iapply (LValTypedListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
              (F₁ := F) (F₂ := F) (F₃ := F) th7 (.Load (.Local ⟨mkName 5⟩)) [] _
              iprop(live_place_pts X86_64 pc.env ⟨p5_mr, true⟩ (.own 1) (.Bool true) .Bool ∗
                localPlace X86_64 fr7 5 id5 addr5 .Bool ⟨1⟩ Align.ONE))
            · iintro ⟨H5p, #Hloc5_7_inner⟩
              irevert H5p
              rw [show ({ ptr := p5_mr, aligned := true } : MrPlace) = stackPlace id5 addr5 from rfl]
              iintro H5p
              ihave Hld5 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
                (F := F) th7 fr7 5 id5 addr5 .Bool ⟨1⟩ Align.ONE (.own 1) (.Bool true)
                (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr7 .Enabled up) hwf_bool hno_bool $$ Hloc5_7_inner H5p
              iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hld5
              iintro %av %aty ⟨⟨%hav, %haty⟩, H5p'⟩
              subst hav haty
              irevert H5p'
              rw [show stackPlace id5 addr5 = ({ ptr := p5_mr, aligned := true } : MrPlace) from rfl]
              iintro H5p'
              ihave Hnil7 := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th7 $$ []
              · itrivial
              iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H5p'] Hnil7
              iintro %vs %hvs; subst hvs
              isplitl [H5p']; · iexact H5p'
              ipureintro; rfl
            · isplitl [H5p]; · iexact H5p
              iexact Hloc5_7p
          iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
            [Hrun H4p Hout0 Htk5 Htk4 Htk3 H3p Htk2 H2p Htk1 H1p Hrtk Hdst Hcont] Hvt7
          iintro %evalArgs ⟨H5p', %heval⟩
          subst heval
          iexists true, .Bool
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
          isplitl [Hrun]; · iexact Hrun
          iintro %th8 %hjmp8 Hret_live
          have hth8_eq : th8 =
              { stack := (callers ++ [caller_fr]) ++ [fr7.jumpToBlock ⟨mkName 2⟩],
                state := .Enabled, unwind_payloads := up } := by
            have hjmp' := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr7 .Enabled up ⟨mkName 2⟩
            rw [hjmp'] at hjmp8; cases hjmp8; rfl
          subst hth8_eq
          ihave Hrun_2 := live_place_pts_to_uninit pc.env ⟨ret_ptr.widen none, true⟩ (.own 1) unitValue MiniRust.unitTy $$ Hret_live
          let fr8 : StackFrame (BasicMem X86_64) := fr7.jumpToBlock ⟨mkName 2⟩
          have hbb8 : fr8.func.blocks.get fr8.next_block = some blk2 := by
            dsimp only [fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
          have hst8_eq : fr8.next_stmt = blk2.statements.len := rfl
          icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr Size.ZERO Align.ONE $$ Hrtk with ⟨Hrtk, #Hret_info8⟩
          icases stackSlotTok_extract_info id4 .Stack addr4 dtSz4 dtAl4 $$ Htk4 with ⟨Htk4, #H4_info8⟩
          ihave #Hlocal0_8 := mk_localPlace (frame := fr8) (x := 0) (id := ret_id) (ba := ret_ptr.addr)
            (ty := MiniRust.unitTy) (sz := Size.ZERO) (al := Align.ONE)
            (by dsimp only [fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl)
            (by dsimp only [fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [← hret_ptr_eq]; rfl) $$ Hret_info8
          ihave #Hlocal4_8 := mk_localPlace (frame := fr8) (x := 4) (id := id4) (ba := addr4)
            (ty := dtU32Ty) (sz := dtSz4) (al := dtAl4)
            (by dsimp only [fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) rfl $$ H4_info8
          -- Block 2, Terminator: `Intrinsic .PrintStdout [Load 4] -> Local 0, next blk3`
          iapply (lcfg_intrinsic_printStdout polyTrait_widePtrWf κ0 γt γf TermPost tid (F := F)
            (fun _ _ => iprop(⌜False⌝))
            (callers ++ [caller_fr]) fr8 up blk2 [.Load (.Local ⟨mkName 4⟩)] (.Local ⟨mkName 0⟩) ⟨mkName 3⟩
            hbb8 (by rw [hst8_eq]; rfl) rfl hwf_unit ""
            iprop(live_place_pts X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
              output_is pc.env.stdout "" ∗
              live_place_pts_uninit X86_64 pc.env ⟨ret_ptr.widen none, true⟩ (.own 1) MiniRust.unitTy ∗
              stackSlotTok X86_64 id5 .Stack addr5 ⟨1⟩ Align.ONE ∗
              live_place_pts X86_64 pc.env ⟨p5_mr, true⟩ (.own 1) (.Bool true) .Bool ∗
              stackSlotTok X86_64 id4 .Stack addr4 dtSz4 dtAl4 ∗
              stackSlotTok X86_64 id3 .Stack addr3 ⟨16⟩ ⟨3⟩ ∗
              live_place_pts X86_64 pc.env ⟨p3_mr, true⟩ (.own 1) (.Ptr d_ptr) (.Ptr dtVTDynRefPtrTy) ∗
              stackSlotTok X86_64 id2 .Stack addr2 ⟨8⟩ ⟨3⟩ ∗
              live_place_pts X86_64 pc.env ⟨p2_mr, true⟩ (.own 1) (.Ptr p1_mr) (.Ptr dtDynRawVoidPtrTy) ∗
              stackSlotTok X86_64 id1 .Stack addr1 dtSz4 dtAl4 ∗
              live_place_pts X86_64 pc.env ⟨p1_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
              stackSlotTok X86_64 ret_id .Stack ret_ptr.addr Size.ZERO Align.ONE ∗
              live_place_pts_uninit X86_64 pc.env ⟨caller_ret_ptr.widen none, true⟩ (.own 1) MiniRust.unitTy ∗
              localPlace X86_64 fr8 0 ret_id ret_ptr.addr MiniRust.unitTy Size.ZERO Align.ONE ∗
              localPlace X86_64 fr8 4 id4 addr4 dtU32Ty dtSz4 dtAl4 ∗
              (∀ ret_val caller_th',
                ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
                  Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
                (⌜ret_val = unitValue⌝ ∗ output_is pc.env.stdout "42\n") -∗
                NaPool γt F -∗
                live_place_pts X86_64 pc.env ⟨caller_ret_ptr.widen none, true⟩ (.own 1) ret_val MiniRust.unitTy -∗
                threadWP pc.env TermPost tid caller_th')))
          · iintro ⟨H4p, Hout0, Hrun2, Htk5, H5p', Htk4, Htk3, H3p, Htk2, H2p, Htk1, H1p, Hrtk, Hdst, #Hloc0_8p, #Hloc4_8p, Hcont⟩
            let th8 : Thread (BasicMem X86_64) :=
              { stack := (callers ++ [caller_fr]) ++ [fr8], state := .Enabled, unwind_payloads := up }
            ihave Hpl0_8 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th8 fr8 0 ret_id ret_ptr.addr
              MiniRust.unitTy Size.ZERO Align.ONE (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr8 .Enabled up) $$ Hloc0_8p
            iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [H4p Hout0 Hrun2 Htk5 H5p' Htk4 Htk3 H3p Htk2 H2p Htk1 H1p Hrtk Hdst Hcont] Hpl0_8
            iintro %ret_p8 %ret_t8 ⟨%hret8_eq, %hret8_ty⟩
            rw [show stackPlace ret_id ret_ptr.addr = ⟨ret_ptr.widen none, true⟩ from by rw [hret_ptr_eq]; rfl] at hret8_eq
            subst hret8_eq hret8_ty
            ihave Hvt8 : LValTypedListWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th8
                [.Load (.Local ⟨mkName 4⟩)]
                (fun evalArgs => iprop(live_place_pts X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
                  ⌜evalArgs = [(.Int 42, dtU32Ty)]⌝)) $$ [H4p]
            · iapply (LValTypedListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
                (F₁ := F) (F₂ := F) (F₃ := F) th8 (.Load (.Local ⟨mkName 4⟩)) [] _
                iprop(live_place_pts X86_64 pc.env ⟨p4_mr, true⟩ (.own 1) (.Int 42) dtU32Ty ∗
                  localPlace X86_64 fr8 4 id4 addr4 dtU32Ty dtSz4 dtAl4))
              · iintro ⟨H4p, #Hloc4_8_inner⟩
                irevert H4p
                rw [show ({ ptr := p4_mr, aligned := true } : MrPlace) = stackPlace id4 addr4 from rfl]
                iintro H4p
                ihave Hld4_8 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
                  (F := F) th8 fr8 4 id4 addr4 dtU32Ty dtSz4 dtAl4 (.own 1) (.Int 42)
                  (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr8 .Enabled up) hwf_u32 hno_u32 $$ Hloc4_8_inner H4p
                iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hld4_8
                iintro %av %aty ⟨⟨%hav, %haty⟩, H4p'⟩
                subst hav haty
                irevert H4p'
                rw [show stackPlace id4 addr4 = ({ ptr := p4_mr, aligned := true } : MrPlace) from rfl]
                iintro H4p'
                ihave Hnil8 := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th8 $$ []
                · itrivial
                iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [H4p'] Hnil8
                iintro %vs %hvs; subst hvs
                isplitl [H4p']; · iexact H4p'
                ipureintro; rfl
              · isplitl [H4p]; · iexact H4p
                iexact Hloc4_8p
            iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hout0 Hrun2 Htk5 H5p' Htk4 Htk3 H3p Htk2 H2p Htk1 H1p Hrtk Hdst Hcont] Hvt8
            iintro %evalArgs ⟨H4p', %heval⟩
            subst heval
            isplitr
            · ipureintro; refine ⟨rfl, ?_⟩
              intro p hp; simp only [List.mem_singleton] at hp; subst hp
              exact Or.inl ⟨42, rfl⟩
            isplitl [Hout0]; · iexact Hout0
            isplitl [Hrun2]; · iexact Hrun2
            iintro %th9 %hjmp9 Hout42 Hret_live2
            have hth9_eq : th9 =
                { stack := (callers ++ [caller_fr]) ++ [fr8.jumpToBlock ⟨mkName 3⟩],
                  state := .Enabled, unwind_payloads := up } := by
              have hjmp' := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr8 .Enabled up ⟨mkName 3⟩
              rw [hjmp'] at hjmp9; cases hjmp9; rfl
            subst hth9_eq
            have hout42_eq : "" ++ evalPrintOutput [(.Int 42, dtU32Ty)] = "42\n" := by decide
            irevert Hout42; rw [hout42_eq]; iintro Hout42
            let fr9 : StackFrame (BasicMem X86_64) := fr8.jumpToBlock ⟨mkName 3⟩
            have hbb9 : fr9.func.blocks.get fr9.next_block = some blk3 := by
              dsimp only [fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
            have hst9_eq : fr9.next_stmt = 0 := rfl
            -- Block 3, Stmt 0: `StorageDead 5`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr9 up blk3 _
              hbb9 (by rw [hst9_eq]; rfl) (by rw [hst9_eq]; rfl))
            inext
            let th9 : Thread (BasicMem X86_64) :=
              { stack := (callers ++ [caller_fr]) ++ [fr9], state := .Enabled, unwind_payloads := up }
            ihave Hsd5 := dt_lstmt_storageDead κ0 γt γf TermPost tid (F := F) th9 (callers ++ [caller_fr]) fr9
              ⟨mkName 5⟩ .Bool ⟨1⟩ Align.ONE p5_thin loc4 id5 (.Bool true)
              rfl (by dsimp only [fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) dtBoolTy_layout rfl rfl $$ [Htk5 H5p']
            · isplitl [Htk5]; · iexact Htk5
              iexact H5p'
            iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Htk4 H4p' Htk3 H3p Htk2 H2p Htk1 H1p Hrtk Hret_live2 Hdst Hcont Hout42] Hsd5
            iintro %th10 %hth10; subst th10
            let fr10_pre : StackFrame (BasicMem X86_64) := { fr9 with locals := loc4 }
            iexists (callers ++ [caller_fr]), fr10_pre
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr10 : StackFrame (BasicMem X86_64) := { fr9 with locals := loc4, next_stmt := fr9.next_stmt + 1 }
            have hbb10 : fr10.func.blocks.get fr10.next_block = some blk3 := by
              dsimp only [fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
            -- Block 3, Stmt 1: `StorageDead 4`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr10 up blk3 _
              hbb10 (by dsimp only [fr10]; rw [hst9_eq]; rfl) (by dsimp only [fr10]; rw [hst9_eq]; rfl))
            inext
            let th10 : Thread (BasicMem X86_64) :=
              { stack := (callers ++ [caller_fr]) ++ [fr10], state := .Enabled, unwind_payloads := up }
            ihave Hsd4 := dt_lstmt_storageDead κ0 γt γf TermPost tid (F := F) th10 (callers ++ [caller_fr]) fr10
              ⟨mkName 4⟩ dtU32Ty dtSz4 dtAl4 p4_thin loc3 id4 (.Int 42)
              rfl (by dsimp only [fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) dtU32Ty_layout rfl rfl $$ [Htk4 H4p']
            · isplitl [Htk4]; · iexact Htk4
              iexact H4p'
            iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Htk3 H3p Htk2 H2p Htk1 H1p Hrtk Hret_live2 Hdst Hcont Hout42] Hsd4
            iintro %th11 %hth11; subst th11
            let fr11_pre : StackFrame (BasicMem X86_64) := { fr10 with locals := loc3 }
            iexists (callers ++ [caller_fr]), fr11_pre
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr11 : StackFrame (BasicMem X86_64) := { fr10 with locals := loc3, next_stmt := fr10.next_stmt + 1 }
            have hbb11 : fr11.func.blocks.get fr11.next_block = some blk3 := by
              dsimp only [fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
            -- Block 3, Stmt 2: `StorageDead 3`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr11 up blk3 _
              hbb11 (by dsimp only [fr11, fr10]; rw [hst9_eq]; rfl) (by dsimp only [fr11, fr10]; rw [hst9_eq]; rfl))
            inext
            let th11 : Thread (BasicMem X86_64) :=
              { stack := (callers ++ [caller_fr]) ++ [fr11], state := .Enabled, unwind_payloads := up }
            ihave Hsd3 := dt_lstmt_storageDead κ0 γt γf TermPost tid (F := F) th11 (callers ++ [caller_fr]) fr11
              ⟨mkName 3⟩ (.Ptr dtVTDynRefPtrTy) ⟨16⟩ ⟨3⟩ p3_thin loc2 id3 (.Ptr d_ptr)
              rfl (by dsimp only [fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) dtVTDynRefPtrTy_layout rfl rfl $$ [Htk3 H3p]
            · isplitl [Htk3]; · iexact Htk3
              iexact H3p
            iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Htk2 H2p Htk1 H1p Hrtk Hret_live2 Hdst Hcont Hout42] Hsd3
            iintro %th12 %hth12; subst th12
            let fr12_pre : StackFrame (BasicMem X86_64) := { fr11 with locals := loc2 }
            iexists (callers ++ [caller_fr]), fr12_pre
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr12 : StackFrame (BasicMem X86_64) := { fr11 with locals := loc2, next_stmt := fr11.next_stmt + 1 }
            have hbb12 : fr12.func.blocks.get fr12.next_block = some blk3 := by
              dsimp only [fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
            -- Block 3, Stmt 3: `StorageDead 2`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr12 up blk3 _
              hbb12 (by dsimp only [fr12, fr11, fr10]; rw [hst9_eq]; rfl) (by dsimp only [fr12, fr11, fr10]; rw [hst9_eq]; rfl))
            inext
            let th12 : Thread (BasicMem X86_64) :=
              { stack := (callers ++ [caller_fr]) ++ [fr12], state := .Enabled, unwind_payloads := up }
            ihave Hsd2 := dt_lstmt_storageDead κ0 γt γf TermPost tid (F := F) th12 (callers ++ [caller_fr]) fr12
              ⟨mkName 2⟩ (.Ptr dtDynRawVoidPtrTy) ⟨8⟩ ⟨3⟩ p2_thin loc1 id2 (.Ptr p1_mr)
              rfl (by dsimp only [fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) dtDynRawVoidPtrTy_layout rfl rfl $$ [Htk2 H2p]
            · isplitl [Htk2]; · iexact Htk2
              iexact H2p
            iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Htk1 H1p Hrtk Hret_live2 Hdst Hcont Hout42] Hsd2
            iintro %th13 %hth13; subst th13
            let fr13_pre : StackFrame (BasicMem X86_64) := { fr12 with locals := loc1 }
            iexists (callers ++ [caller_fr]), fr13_pre
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr13 : StackFrame (BasicMem X86_64) := { fr12 with locals := loc1, next_stmt := fr12.next_stmt + 1 }
            have hbb13 : fr13.func.blocks.get fr13.next_block = some blk3 := by
              dsimp only [fr13, fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
            -- Block 3, Stmt 4: `StorageDead 1`
            iapply (LCfgWP_stmt κ0 γt γf TermPost tid (F := F) _ (callers ++ [caller_fr]) fr13 up blk3 _
              hbb13 (by dsimp only [fr13, fr12, fr11, fr10]; rw [hst9_eq]; rfl)
              (by dsimp only [fr13, fr12, fr11, fr10]; rw [hst9_eq]; rfl))
            inext
            let th13 : Thread (BasicMem X86_64) :=
              { stack := (callers ++ [caller_fr]) ++ [fr13], state := .Enabled, unwind_payloads := up }
            let loc0 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)) :=
              SpecMap.mk [(⟨mkName 0⟩, ret_ptr)]
            ihave Hsd1 := dt_lstmt_storageDead κ0 γt γf TermPost tid (F := F) th13 (callers ++ [caller_fr]) fr13
              ⟨mkName 1⟩ dtU32Ty dtSz4 dtAl4 p1_thin loc0 id1 (.Int 42)
              rfl (by dsimp only [fr13, fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl) dtU32Ty_layout rfl rfl $$ [Htk1 H1p]
            · isplitl [Htk1]; · iexact Htk1
              iexact H1p
            iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
              [Hrtk Hret_live2 Hdst Hcont Hout42] Hsd1
            iintro %th14 %hth14; subst th14
            let fr14_pre : StackFrame (BasicMem X86_64) := { fr13 with locals := loc0 }
            iexists (callers ++ [caller_fr]), fr14_pre
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            let fr14 : StackFrame (BasicMem X86_64) := { fr13 with locals := loc0, next_stmt := fr13.next_stmt + 1 }
            have hbb14 : fr14.func.blocks.get fr14.next_block = some blk3 := by
              dsimp only [fr14, fr13, fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
            have hpop14 : fr14.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := hpop
            have hret14 : fr14.func.locals.get fr14.func.ret = some MiniRust.unitTy := by
              dsimp only [fr14, fr13, fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; rfl
            have hperm14 : List.Perm fr14.locals.entries ((fr14.func.ret, ret_ptr) :: fr14.func.args.zip []) := by
              dsimp only [fr14, fr13, fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; exact List.Perm.refl _
            have hnodup14 : (((fr14.func.ret, ret_ptr) :: fr14.func.args.zip []).map Prod.fst).Nodup := by
              dsimp only [fr14, fr13, fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; rw [hfr_eq]; simp [dtDynMainFn]
            have hfr14_fn : fr14.func = dtDynMainFn := by
              dsimp only [fr14, fr13, fr12, fr11, fr10, fr9, fr8, fr7, fr6, fr5, StackFrame.jumpToBlock]; exact hfr_eq
            -- Block 3, Terminator: `Return`
            dsimp only [th13, fr14_pre]
            rw [show callers ++ [caller_fr] ++ [fr14] = callers ++ [caller_fr, fr14] from by simp]
            iapply (dt_return_unit_live κ0 γt γf TermPost tid (F := F) _ caller_fr fr14 callers up
              blk3 nb ub caller_ret_ptr ret_ptr [] [] hbb14 (by dsimp only [fr14, fr13, fr12, fr11, fr10]; rw [hst9_eq]; rfl) rfl
              hpop14 hret14 hperm14 hnodup14 (by rw [hfr14_fn]; exact hlen1) hlen2 ret_id hret_prov)
            isplitl [Hrtk]; · iexact Hrtk
            isplitl [Hret_live2]; · iexact Hret_live2
            isplitr
            · unfold live_frame_args_pts; rw [hfr14_fn]; simp [dtDynMainFn, listSep]; itrivial
            isplitl [Hdst]; · iexact Hdst
            iintro %cth2 %hjmp2 Hpool_ret2 Hdst_ret2
            iapply Hcont $$ [] [Hout42] Hpool_ret2 Hdst_ret2
            · ipureintro; exact hjmp2
            · isplitr; · ipureintro; exact rfl
              iexact Hout42
          · inext; iframe H4p Hout0 Hrun_2 Htk5 H5p' Htk4 Htk3 H3p Htk2 H2p Htk1 H1p Hrtk Hdst Hlocal0_8 Hlocal4_8 Hcont
        · inext
          dsimp only [ThinPointer.widen, p1_mr, p1_thin]
          iframe H5_pts Hrun H4_pts Hout0 Htok5 Htk4 Htk3 H3p' Htk2 H2p Htk1 H1p_ret Hrtk Hdst Hlocal0_7 Hlocal5_7 Hcont
      · inext
        dsimp only [p1_mr, p1_thin]
        have hp1_inb_eq : ({ ptr := ({ addr := addr1, provenance := some (id1, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
            ⟨⟨⟨addr1, some (id1, ())⟩, none⟩, true⟩ := rfl
        rw [hp1_inb_eq]
        iframe H1_pts Htok1 H3_pts H4_uninit Hout Htok2 H2_pts Htok3 Htok4 Hret_tok Hret_uninit Hdst Hlocal4 Hlocal3_4 H1_inb Hcont
  · itrivial

/-! ### By-Value `dyn` Receiver Wrapping (`TermInst.callDynByVal` & `CallWP.lcfg_call_poly_dyn_byval_uninit`) -/

def dtCallDynByValInitSt : MonoState := {
  worklist := []
  assigned := []
  functions := SpecMap.empty
  nextFnId := 4
}

def dtDynTrampOut : FnName × Option PtrType × MonoState :=
  match internDynDispatchTrampoline? X86_64 polyTraitBundle 0 [] [] 1 [] [] [] [] [] [] [] []
      (some ([], [])) dtCallDynByValInitSt with
  | .ok res => res
  | .error _ => (⟨mkName 0⟩, none, dtCallDynByValInitSt)

def dtDynTrampSt1 : MonoState := dtDynTrampOut.2.2

def dtDynTrampFn : Function :=
  match dtDynTrampSt1.functions.get ⟨mkName 4⟩ with
  | some f => f
  | none => dtImplGetU32MonoFn

theorem dtDynTrampOut_ok :
    internDynDispatchTrampoline? X86_64 polyTraitBundle 0 [] [] 1 [] [] [] [] [] [] [] []
        (some ([], [])) dtCallDynByValInitSt =
      .ok (⟨mkName 4⟩, some (.Raw (.VTablePointer dtTraitName)), dtDynTrampSt1) := by
  rfl

/-- Concrete well-formed vtable for `dtTraitName` covering both methods (`⟨mkName 0⟩` and `⟨mkName 1⟩`)
    in `dtDynByValProg`. -/
def dtDynByValVTable : VTable where
  trait_name := dtTraitName
  size := dtSz4
  align := dtAl4
  cells := []
  methods := SpecMap.mk [(⟨mkName 0⟩, ⟨mkName 2⟩), (⟨mkName 1⟩, ⟨mkName 4⟩)]

def dtDynByValProg : Program where
  functions := SpecMap.mk (polyTraitProg.functions.entries ++ [(⟨mkName 4⟩, dtDynTrampFn)])
  start := polyTraitProg.start
  globals := SpecMap.empty
  traits := polyTraitProg.traits
  vtables := SpecMap.mk [(dtVt0Name, dtDynByValVTable)]

theorem dtDynByValProg_initOk : dtDynByValProg.InitOk X86_64 = true := by cbv

private theorem dtDynTrampFn_wf : Function.Wf X86_64 dtDynTrampFn dtDynByValProg :=
  (function_wf_of_initOk dtDynByValProg_initOk (fnName := ⟨mkName 4⟩) (fn := dtDynTrampFn) rfl).1

private theorem dtDynTrampFn_validSize : dtDynTrampFn.localsValidSize X86_64 = true :=
  (function_wf_of_initOk dtDynByValProg_initOk (fnName := ⟨mkName 4⟩) (fn := dtDynTrampFn) rfl).2

def dtDynByValTbl : MonoTables :=
  { polyTraitTbl with
    dynTrampoline := fun vtTid tid slotIdx superSlotPath argTys retTy =>
      if (vtTid, tid, slotIdx, superSlotPath, argTys, retTy) ==
          (0, 0, 1, [], [MiniRust.Ty.Ptr (.Raw (.VTablePointer dtTraitName))], dtU32Ty)
      then some ⟨mkName 4⟩
      else none }

theorem dtDynByVal_embedded :
    MonoTables.Embedded dtDynTrampSt1 dtDynByValProg dtDynByValTbl where
  fn_sub k nm h := by
    have h0 : dtDynTrampSt1.assigned = [] := rfl
    rw [h0] at h; simp at h
  vt_sub k nm h := by
    have h0 : dtDynTrampSt1.vtableAssigned = [] := rfl
    rw [h0] at h; simp at h
  synth_sub i env nm h := by
    have h0 : dtDynTrampSt1.synthVTables = [] := rfl
    rw [h0] at h; simp at h
  builtin_sub t pi d nm h := by
    have h0 : dtDynTrampSt1.builtinSizedVTables = [] := rfl
    rw [h0] at h; simp at h
  dropShim_sub t s d nm h := by
    have h0 : dtDynTrampSt1.dropShims = [] := rfl
    rw [h0] at h; simp at h
  vtableMethodShim_sub tid concreteFn dynRecvTy shimAbi isByValueSelf nm h := by
    have h0 : dtDynTrampSt1.vtableMethodShims = [] := rfl
    rw [h0] at h; simp at h
  dyn_sub vtTid tid slotIdx superSlotPath argTys retTy nm h := by
    have h0 : dtDynTrampSt1.dynTrampolines =
        [((0, 0, 1, [], [MiniRust.Ty.Ptr (.Raw (.VTablePointer dtTraitName))], dtU32Ty), ⟨mkName 4⟩)] := rfl
    rw [h0] at h
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.find?_cons,
      List.find?_nil] at h
    cases hkey : ((0, 0, 1, [], [MiniRust.Ty.Ptr (.Raw (.VTablePointer dtTraitName))], dtU32Ty) ==
        (vtTid, tid, slotIdx, superSlotPath, argTys, retTy))
    · simp [hkey] at h
    · simp only [hkey, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq, Prod.mk.injEq] at hkey
      rcases hkey with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp [dtDynByValTbl]
  super_sub v s nm h := by
    have h0 : dtDynTrampSt1.superGetters = [] := rfl
    rw [h0] at h; simp at h
  static_sub g t nm h := by
    have h0 : dtDynTrampSt1.staticGlobalGetters = [] := rfl
    rw [h0] at h; simp at h
  builtinCopyClone_sub isCloneFrom rSelf nm h := by
    have h0 : dtDynTrampSt1.builtinCopyClones = [] := rfl
    rw [h0] at h; simp at h
  staticInitAddr_sub gid inStaticInit nm h := by
    have h0 : dtDynTrampSt1.staticInitAddrs = [] := rfl
    rw [h0] at h; simp at h
  staticInitLock_sub lockName h := by
    have h0 : dtDynTrampSt1.staticInitLockGlobal? = none := rfl
    rw [h0] at h; cases h
  constInitCaches_sub funId env pair h := by
    have h0 : dtDynTrampSt1.constInitCaches = [] := rfl
    rw [h0] at h; simp at h
  staticInitData_sub gid pair h := by
    have h0 : dtDynTrampSt1.staticInitData = [] := rfl
    rw [h0] at h; simp at h
  used_globals_sub g hg := by
    have h0 : dtDynTrampSt1.usedGlobals = [] := rfl
    rw [h0] at hg; simp at hg
  promoted_sub gName g h := by
    have h0 : dtDynTrampSt1.promotedGlobals = [] := rfl
    rw [h0] at h; cases h
  funs_sub fnName fn h := by
    have h0 : dtDynTrampSt1.functions = SpecMap.mk [(⟨mkName 4⟩, dtDynTrampFn)] := rfl
    rw [h0] at h
    change SpecMap.get (SpecMap.mk [(⟨mkName 4⟩, dtDynTrampFn)]) fnName = some fn at h
    by_cases heq : (fnName == ⟨mkName 4⟩)
    · have hfn4 : fnName = ⟨mkName 4⟩ := beq_iff_eq.mp heq
      subst hfn4
      have h' : dtDynTrampFn = fn := Option.some.inj h
      subst h'
      rfl
    · have hne : ({ raw := mkName 4 } : FnName) ≠ fnName :=
        fun he => heq (beq_iff_eq.mpr he.symm)
      have hget : SpecMap.get (SpecMap.mk [(⟨mkName 4⟩, dtDynTrampFn)]) fnName = none := by
        simp [SpecMap.get, hne]
      rw [hget] at h; cases h
  vtables_sub vtName vt h := by
    have h0 : dtDynTrampSt1.vtables = SpecMap.empty := rfl
    rw [h0] at h; simp [SpecMap.get, SpecMap.empty] at h

/-- **Part 2 By-Value `dyn` Receiver Dispatch (`R12-M3`)**: constructs a concrete
    `TermInst.callDynByVal` derivation lowering a polymorphic trait-object call
    `PolyTerm.Call (.Trait 2 1 ...) [.InPlace (.Deref (.Load (.Local 1)) 5)] (.Local 0)`
    to the monomorphized trampoline `⟨mkName 4⟩` with raw wide-pointer receiver
    `&raw const *(*_1)`, and discharges the step via `CallWP.lcfg_termInst_call_dyn_byval_uninit`
    (which wraps `CallWP.lcfg_call_poly_dyn_byval_uninit`). -/
theorem dynDispatch_callDynByVal_demo {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (hbundle : pc.bundle = polyTraitBundle)
    (hprog : pc.env.prog = dtDynByValProg)
    (γt : LLBCThreadId) (γf : GName) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (tramp_spec : LFnSpec GF) (trampPtr : MrThinPtr)
    (d_ptr : MrPtr) (vtPtr : MrThinPtr) (vt : VTable)
    (id0 : AllocId) (p0_thin : MrThinPtr)
    (id1 : AllocId) (p1_thin : MrThinPtr)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer ⟨mkName 4⟩) (.Ptr .FnPtr)) .Rust
        [.ByValue (.AddrOf (.Deref (.Load (.Local ⟨mkName 1⟩)) (.TraitObject dtTraitName))
          (.Raw (.VTablePointer dtTraitName)))]
        (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none)
    (hfn_ptr : FnPtrDomValid pc.env ⟨mkName 4⟩ trampPtr)
    (hloc0 : caller_fr.func.locals.get ⟨mkName 0⟩ = some dtU32Ty)
    (hptr0 : caller_fr.locals.get ⟨mkName 0⟩ = some p0_thin)
    (hprov0 : p0_thin.provenance = some (id0, ()))
    (hloc1 : caller_fr.func.locals.get ⟨mkName 1⟩ = some (.Ptr (.Raw (.VTablePointer dtTraitName))))
    (hptr1 : caller_fr.locals.get ⟨mkName 1⟩ = some p1_thin)
    (hprov1 : p1_thin.provenance = some (id1, ()))
    (hd_meta : d_ptr.metadata = some (.VTablePointer vtPtr))
    (hd_inb : SpecInt.inBounds d_ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hvt_lk : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hvt_inb : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hd_al : vt.align.isAligned d_ptr.thin_pointer.addr = true)
    (hvt_trait : vt.trait_name = dtTraitName) :
    ▷ (lfn_spec pc TermPost dtDynTrampFn tramp_spec ∗
        alloc_info id0 .Stack p0_thin.addr dtSz4 dtAl4 ∗
        alloc_info id1 .Stack p1_thin.addr ⟨16⟩ (⟨3⟩ : Align) ∗
        live_place_pts_uninit X86_64 pc.env ⟨p0_thin.widen none, true⟩ (.own 1) dtU32Ty ∗
        live_place_pts X86_64 pc.env ⟨p1_thin.widen none, true⟩ (.own 1) (.Ptr d_ptr)
          (.Ptr (.Raw (.VTablePointer dtTraitName))) ∗
        tramp_spec.Pre γt [(.Ptr d_ptr, .Ptr (.Raw (.VTablePointer dtTraitName)))] ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock ⟨mkName 1⟩ = .ret caller_th'⌝ -∗
          tramp_spec.Post γt ret_val -∗
          live_place_pts X86_64 pc.env ⟨p0_thin.widen none, true⟩ (.own 1) ret_val dtU32Ty -∗
          LCfgWP (InstCtx.empty : InstCtx X86_64 GF pc SemCtx.empty) γt γf TermPost tid F exits caller_th')) ⊢@{IProp GF}
      LCfgWP (InstCtx.empty : InstCtx X86_64 GF pc SemCtx.empty) γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  let recvPlace : PlaceExpr := .Deref (.Load (.Local ⟨mkName 1⟩)) (.TraitObject dtTraitName)
  let rawRecvTy : PtrType := .Raw (.VTablePointer dtTraitName)
  let mTerm : Terminator :=
    .Call (.Constant (.FnPointer ⟨mkName 4⟩) (.Ptr .FnPtr)) .Rust
      [.ByValue (.AddrOf recvPlace rawRecvTy)] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
  have htr_prog : pc.env.prog.functions.get ⟨mkName 4⟩ = some dtDynTrampFn := by
    rw [hprog]; rfl
  have ht : TermInst X86_64 pc.bundle pc.env.prog dtDynByValTbl κ0.monoEnv
      (.Call (.Trait 2 1 [] [] []) .Rust [.InPlace (.Deref (.Load (.Local 1)) 5)] (.Local 0) (some 1) none)
      mTerm := by
    have hres_dyn : resolveCalleeFull? X86_64 polyTraitBundle κ0.monoEnv (.Trait 2 1 [] [] []) =
        .ok (.dynDispatch 0 [] [] 1 [] [] [] [] [] [] [] [] (some ([], []))) := by
      unfold resolveCalleeFull?
      dsimp only [bind, Except.bind, List.mapM, List.mapM.loop]
      rw [resolveTraitRef?_polyTraitBundle_step _ 2 62]
      unfold MiniRust.Poly.resolveTraitRef?
      rw [getTraitRefDef?_2]
      dsimp only [bind, Except.bind, Pure.pure, Except.pure, List.forIn_nil]
      rw [List.drop_nil]
      have hk0 : MiniRust.Poly.evalPolyTraitArgKey? X86_64 polyTraitBundle κ0.monoEnv [] [] 1 = some ([], []) := rfl
      rw [hk0]
      rfl
    rw [hbundle, hprog]
    refine TermInst.callDynByVal (.Trait 2 1 [] [] []) .Rust
      [.InPlace (.Deref (.Load (.Local 1)) 5)] (.Local 0) (some 1) none
      0 [] [] 1 [] [] [] [] [] [] [] [] (some ([], [])) ⟨mkName 4⟩ rawRecvTy dtDynTrampFn recvPlace [] (.Local ⟨mkName 0⟩)
      hres_dyn ⟨dtCallDynByValInitSt, dtDynTrampSt1, List.nodup_nil, dtDynTrampOut_ok, dtDynByVal_embedded⟩
      rfl
      (ListRel.cons
        (ArgInst.inPlace _ _
          (PlaceInst.deref (.Load (.Local 1)) 5 (.Load (.Local ⟨mkName 1⟩)) (.TraitObject dtTraitName)
            (ValueInst.load (.Local 1) (.Local ⟨mkName 1⟩) (PlaceInst.local 1)) rfl))
        ListRel.nil)
      (PlaceInst.local 0)
  refine lcfg_termInst_call_dyn_byval_uninit polyTrait_widePtrWf κ0 γt γf TermPost tid exits
    callers caller_fr up blk dtDynByValTbl (.Trait 2 1 [] [] []) .Rust
    (.Deref (.Load (.Local 1)) 5) [] (.Local 0) 1 none
    ⟨mkName 4⟩ .Rust recvPlace rawRecvTy [] (.Local ⟨mkName 0⟩) mTerm
    dtDynTrampFn tramp_spec trampPtr _
    hbb hlen ht rfl hterm htr_prog hfn_ptr ?_
  intro tn htn
  have htn_eq : dtTraitName = tn := by
    dsimp only [rawRecvTy] at htn; cases htn; rfl
  subst htn_eq
  dsimp only [PointerMetaKind.VTablePointer] at *
  let self : Thread (BasicMem X86_64) :=
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  have hwf_u32 : dtU32Ty.Wf X86_64 pc.env.prog := dtU32Ty_wf pc.env.prog
  have hwf_raw : (MiniRust.Ty.Ptr (.Raw (.VTablePointer dtTraitName))).Wf X86_64 pc.env.prog := by
    rw [hprog]; cbv
  have hno_raw : (MiniRust.Ty.Ptr (.Raw (.VTablePointer dtTraitName))).hasNoSafePtrs = true := by
    unfold MiniRust.Ty.hasNoSafePtrs PtrType.safePointee; rfl
  have hvt_lkp : pc.env.vtableLookup vtPtr = .ret vt :=
    vtableLookup_of_vtableFromPtr pc.env vtPtr vt hvt_lk
  have hal_eq : pc.env.computeAlign (.TraitObject dtTraitName) d_ptr.metadata = .ret vt.align := by
    unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
    rw [hd_meta]
    dsimp only [ExceptT.bind, bind]
    rw [hvt_lkp]
    rfl
  iintro ⟨#Hspec, #H0_info, #H1_info, H0_u, H1_p, Hpre, Hcont⟩
  isplitr; · iexact Hspec
  ihave #Hloc0 := mk_localPlace (frame := caller_fr) (x := 0) (id := id0) (ba := p0_thin.addr)
    (ty := dtU32Ty) (sz := dtSz4) (al := dtAl4) hloc0
    (by
      have hp0_eq : p0_thin = { addr := p0_thin.addr, provenance := some (id0, ()) } := by
        rcases p0_thin with ⟨_, _⟩; dsimp only at hprov0; rw [hprov0]
      rw [← hp0_eq]; exact hptr0) $$ H0_info
  ihave #Hloc1 := mk_localPlace (frame := caller_fr) (x := 1) (id := id1) (ba := p1_thin.addr)
    (ty := .Ptr (.Raw (.VTablePointer dtTraitName))) (sz := ⟨16⟩) (al := ⟨3⟩) hloc1
    (by
      have hp1_eq : p1_thin = { addr := p1_thin.addr, provenance := some (id1, ()) } := by
        rcases p1_thin with ⟨_, _⟩; dsimp only at hprov1; rw [hprov1]
      rw [← hp1_eq]; exact hptr1) $$ H1_info
  have hp0_eq : p0_thin = { addr := p0_thin.addr, provenance := some (id0, ()) } := by
    rcases p0_thin with ⟨_, _⟩; dsimp only at hprov0; rw [hprov0]
  have hp1_eq : p1_thin = { addr := p1_thin.addr, provenance := some (id1, ()) } := by
    rcases p1_thin with ⟨_, _⟩; dsimp only at hprov1; rw [hprov1]
  ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid self caller_fr 0 id0 p0_thin.addr
    dtU32Ty dtSz4 dtAl4 (Thread.curFrame_append_singleton callers caller_fr .Enabled up) $$ Hloc0
  iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [H0_u H1_p Hpre Hcont] Hpl0
  iintro %ret_p %ret_t ⟨%hret_p, %hret_t⟩
  rw [show stackPlace id0 p0_thin.addr = ⟨p0_thin.widen none, true⟩ from by rw [hp0_eq]; rfl] at hret_p
  subst hret_p hret_t
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [H0_u]; · iexact H0_u
  ihave Hpl1 := lplace_deref_raw κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) self
    (.Load (.Local ⟨mkName 1⟩)) (.TraitObject dtTraitName)
    (fun p _ => iprop(⌜p.ptr = d_ptr ∧ p.aligned = true⌝))
    iprop(live_place_pts X86_64 pc.env ⟨p1_thin.widen none, true⟩ (.own 1) (.Ptr d_ptr)
      (.Ptr (.Raw (.VTablePointer dtTraitName))) ∗
      localPlace X86_64 caller_fr 1 id1 p1_thin.addr (.Ptr (.Raw (.VTablePointer dtTraitName))) ⟨16⟩ ⟨3⟩) ?_ $$ [H1_p]
  · iintro ⟨H1_p, #Hloc1_i⟩
    irevert H1_p
    rw [show ({ ptr := p1_thin.widen none, aligned := true } : MrPlace) = stackPlace id1 p1_thin.addr from by
      rw [hp1_eq]; rfl]
    iintro H1_p
    ihave Hld1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
      (F := F) self caller_fr 1 id1 p1_thin.addr (.Ptr (.Raw (.VTablePointer dtTraitName)))
      ⟨16⟩ ⟨3⟩ (.own 1) (.Ptr d_ptr)
      (Thread.curFrame_append_singleton callers caller_fr .Enabled up) hwf_raw hno_raw $$ Hloc1_i H1_p
    iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hld1
    iintro %av %aty ⟨⟨%hav, %haty⟩, _⟩
    subst hav haty
    iexists d_ptr, (.Raw (.VTablePointer dtTraitName)), (.TraitObject dtTraitName), vt.align
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hal_eq⟩
    · ipureintro; exact ⟨rfl, hd_al⟩
  · isplitl [H1_p]; · iexact H1_p
    iexact Hloc1
  iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hpre Hcont] Hpl1
  iintro %rp %_ ⟨%hrp_ptr, %hrp_al⟩
  have hvalid_meta : validRawPtrMeta pc.env (.VTablePointer dtTraitName) rp.ptr.metadata := by
    rw [hrp_ptr, hd_meta]
    exact ⟨hvt_inb, vt, hvt_lk, hvt_trait⟩
  isplitr
  · ipureintro
    refine ⟨?_, hvalid_meta⟩
    rw [hrp_ptr]; exact hd_inb
  ihave Hnil := LArgListWP_nil κ0 γt γf (threadWP pc.env TermPost) tid (F := F) self $$ []
  · itrivial
  iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env TermPost) tid) $$ [Hpre Hcont] Hnil
  iintro %evalRest %heval
  subst heval
  iexists dtU32Ty
  isplitr
  · ipureintro
    refine ⟨hprog ▸ dtDynTrampFn_wf, dtDynTrampFn_validSize, rfl, ?_, dtCheckAbi_u32, rfl, ?_, hwf_raw⟩
    · rfl
    · intro loc cval cty hmem
      have hargs_eq : dtDynTrampFn.args = [⟨mkName 1⟩] := rfl
      rw [hargs_eq, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨.Ptr (.Raw (.VTablePointer dtTraitName)), rfl, by
        rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind]; rfl, hwf_raw⟩
  isplitr; · dsimp only [listSep]; itrivial
  isplitl [Hpre]
  · have harg_eq : rp.ptr = d_ptr := hrp_ptr
    rw [harg_eq]; iexact Hpre
  iexact Hcont

theorem dtDynByValProg_oracleValid :
    OracleValid X86_64 dtDynByValProg polyTraitBundle :=
  ⟨by simp [OracleNoConflicts, polyTraitBundle], fun _ h => by simp [polyTraitBundle] at h⟩

theorem dtDynByValProg_polyTysWf :
    BundlePolyTysWf X86_64 dtDynByValProg polyTraitBundle where
  target_wf := by decide
  int_wf it hit := by
    simp only [polyTraitBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hit
    rcases hit with h | h | h | h | h | h | h | h <;> cases h
    decide
  dyn_trait_wf tid assocs isFreeze isUnpin {assocTraitArgs} hdyn := by
    change PolyTyDef.DynTrait tid assocs isFreeze isUnpin assocTraitArgs ∈ [
      .TypeVar 0 0, .Int dtU32Int, .Ref .Immutable 0, .TraitType 0 0 [] [] [],
      .Ref .Immutable 1, .DynTrait 0 [] true true, .Ref .Immutable 5, .FnDef] at hdyn
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hdyn
    rcases hdyn with h | h | h | h | h | h | h | h <;> cases h
    have htr : dtDynByValProg.traits.containsKey ⟨mkName 0⟩ = true := by cbv
    exact htr
  vtable_ptr_wf tid hvt := by
    simp only [polyTraitBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hvt
    rcases hvt with h | h | h | h | h | h | h | h <;> cases h
  adt_vtable_wf adt _ hadt := by simp [polyTraitBundle] at hadt
  pattern_wf base pat hpat := by
    simp only [polyTraitBundle, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpat
    rcases hpat with h | h | h | h | h | h | h | h <;> cases h

theorem dtDynByValProg_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 dtDynByValProg polyTraitBundle declId :=
  fun _ => OracleDeclExactNonLegacy.of_no_adt (fun _ hadt => by simp [findAdt?, polyTraitBundle] at hadt)

/-- **Non-Vacuity Witness for `dynDispatch_callDynByVal_demo`**:
    `dtDynByValProg` passes `InitOk X86_64`, contains `dtDynByValVTable` (`trait_name = dtTraitName`,
    covering both methods `⟨mkName 0⟩` and `⟨mkName 1⟩` in `dtDynByValProg.functions`), and from
    `MachineNewPost` + `prog_init_resources` (`vtable_init_res_extract_all_dom` +
    `fn_init_res_extract_fnFromPtr`), the hypotheses `hbundle`, `hprog`, `hfn_ptr`, `hvt_lk`,
    `hvt_inb`, and `hvt_trait` of `dynDispatch_callDynByVal_demo` are jointly satisfiable. -/
theorem dtDynByValProg_nonvacuous_vtable {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {m₀ : Machine (BasicMem X86_64)} {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem X86_64)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost X86_64 dtDynByValProg .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    let pc : ProgCtx X86_64 :=
      mkProgCtx polyTraitBundle dtDynByValProg m₀.toGlobalEnv hpost.prog_eq
        dtDynByValProg_oracleValid dtDynByValProg_polyTysWf dtDynByValProg_oracleExact
        (fun _ h => by simp [polyTraitBundle] at h)
    dtDynByValProg.InitOk X86_64 = true ∧
    dtDynByValProg.vtables.get dtVt0Name = some dtDynByValVTable ∧
    dtDynByValVTable.trait_name = dtTraitName ∧
    (prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢@{IProp GF}
      ∃ (trampPtr vtPtr : MrThinPtr),
        ⌜pc.bundle = polyTraitBundle ∧
          pc.env.prog = dtDynByValProg ∧
          FnPtrDomValid pc.env ⟨mkName 4⟩ trampPtr ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok dtDynByValVTable) ∧
          SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
          dtDynByValVTable.trait_name = dtTraitName⌝ ∗
        prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId) := by
  intro pc
  refine ⟨dtDynByValProg_initOk, rfl, rfl, ?_⟩
  unfold prog_init_resources
  iintro ⟨Hret_info, Hret_alive, Hret_u, Hglobs, Hfns, Hvt⟩
  have hfn4_get : dtDynByValProg.functions.get ⟨mkName 4⟩ = some dtDynTrampFn := rfl
  irevert Hfns Hvt
  rw [show m₀.toGlobalEnv.prog = dtDynByValProg from hpost.prog_eq]
  iintro Hfns Hvt
  icases fn_init_res_extract_fnFromPtr hpost hfn4_get $$ Hfns with
    ⟨%trampPtr, ⟨%htr_ptr, %_, %htr_inj, %_⟩, Hfns⟩
  icases vtable_init_res_extract_all_dom hpost $$ Hvt with ⟨%hvt_all, Hvt⟩
  obtain ⟨vtPtr, hvt_dom⟩ := hvt_all dtVt0Name dtDynByValVTable rfl
  iexists trampPtr, vtPtr
  isplitr
  · ipureintro
    exact ⟨rfl, hpost.prog_eq, ⟨htr_ptr, htr_inj⟩,
      hvt_dom.2.2.2 dtDynByValVTable (by change m₀.prog.vtables.get _ = _; rw [hpost.prog_eq]; rfl),
      hvt_dom.2.2.1, rfl⟩
  · iframe Hret_info Hret_alive Hret_u Hglobs Hfns Hvt

end Part2DynTraitVTable

/-! ## Section 4 (Part 3): Closed End-to-End `SafeStepsIO` Adequacy Theorem -/

section Part3ClosedAdequacy

/-- Minimal empty `PolyBundle` used to package `dynDispatchProg` into a `ProgCtx X86_64`
    for closed whole-program adequacy. -/
def dtClosedBundle : PolyBundle where
  crateName := "dyn_dispatch_closed"
  targetTriple := "x86_64-unknown-linux-gnu"
  targetPtrBytes := 8
  cEnumMinBytes := 4
  polyTypes := #[]
  monoTypes := #[]
  traitRefs := #[]
  oracle := { entries := [] }
  adts := #[]
  traits := #[]
  traitImpls := #[]
  globals := #[]
  vtables := #[]
  functions := #[]
  startFn := none

theorem dtClosedBundle_oracleValid :
    OracleValid X86_64 dynDispatchProg dtClosedBundle :=
  ⟨by simp [OracleNoConflicts, dtClosedBundle], fun _ h => by simp [dtClosedBundle] at h⟩

theorem dtClosedBundle_polyTysWf :
    BundlePolyTysWf X86_64 dynDispatchProg dtClosedBundle where
  target_wf := by decide
  int_wf _ hit := by simp [dtClosedBundle] at hit
  dyn_trait_wf := fun _ _ _ _ {_} hdyn => by simp [dtClosedBundle] at hdyn
  vtable_ptr_wf _ hvt := by simp [dtClosedBundle] at hvt
  adt_vtable_wf _ _ hadt := by simp [dtClosedBundle] at hadt
  pattern_wf _ _ hpat := by simp [dtClosedBundle] at hpat

theorem dtClosedBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 dynDispatchProg dtClosedBundle declId :=
  fun _ => OracleDeclExactNonLegacy.of_no_adt (fun _ hadt => by simp [findAdt?, dtClosedBundle] at hadt)

/-- Final `TermPost` requiring normal termination (modulo zero-sized static leaks),
    `stdout = "42\n"`, and `stderr = ""`. -/
noncomputable def dtTermPost {hlc : HasLC} [InvGS_gen hlc LLBCGF] [OutputGS LLBCGF]
    [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF] (info : TerminationInfo) : IProp LLBCGF :=
  iprop(⌜info = .MachineStop ∨ info = .MemoryLeak⌝ ∗
    output_is .Stdout "42\n" ∗ output_is .Stderr "")

/-- Coinductive termination predicate for `dynDispatchProg_safe_io`:
    clean stop (or static fn/vtable allocation leak) with exact `"42\n"` on `Stdout`
    and empty `Stderr`. -/
def dtTermOk (info : TerminationInfo) (out err : String) : Prop :=
  (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "42\n" ∧ err = ""

private theorem dtTermPost_agree {hlc : HasLC} [InvGS_gen hlc LLBCGF] [OutputGS LLBCGF]
    [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ dtTermPost info) ⊢@{IProp LLBCGF} |={⊤}=> ⌜dtTermOk info out err⌝ := by
  unfold dtTermPost dtTermOk
  iintro ⟨Hinterp, %hinfo, Hout, Herr⟩
  ihave %h1 := output_agree .Stdout out err "42\n" $$ Hinterp Hout
  ihave %h2 := output_agree .Stderr out err "" $$ Hinterp Herr
  imodintro
  ipureintro
  exact ⟨hinfo, h1.symm, h2.symm⟩

private theorem dt_fn_init_res_extract_inBounds {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    {prog : Program} {m₀ : Machine (BasicMem T)} {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (_hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    {fnName : FnName} {func : Function}
    (hfn : prog.functions.get fnName = some func) :
    listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
      ∃ fnPtr : MrThinPtr,
        ⌜m₀.toGlobalEnv.fn_ptrs.get fnName = some fnPtr ∧
          SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries := by
  have hmem : (fnName, func) ∈ prog.functions.entries :=
    specMap_get_mem_entries prog.functions fnName func hfn
  iintro Hlist
  icases listSep_split_mem (fn_init_res T m₀.toGlobalEnv) hmem $$ Hlist with ⟨Hres, Hback⟩
  iunfold fn_init_res at Hres
  icases Hres with ⟨%fnPtr, %fnId, ⟨%hget, %hprov, %hpos, %hinb⟩, Hinfo, Hal⟩
  ihave Hlist' : listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries $$ [Hback Hinfo Hal]
  · iapply Hback
    iunfold fn_init_res
    iexists fnPtr, fnId
    isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hinb⟩
    iframe Hinfo Hal
  iexists fnPtr
  isplitr
  · ipureintro; exact ⟨hget, hinb⟩
  · iexact Hlist'

/-- Whole-program Iris `threadWP` proof for the hand-constructed `dynDispatchProg` under
    `BasicMem X86_64`, connecting `MachineNewPost` and `prog_init_resources` via
    `fn_init_res_extract_fnFromPtr` and `vtable_init_res_extract_all_dom`. -/
private theorem dynDispatchProg_hWP :
    ∀ [InvGS LLBCGF] [BasicMemGS X86_64 LLBCGF]
      [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
      (γt : LLBCThreadId) (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : MiniRust.Ty)
      (t₀ : Thread (BasicMem X86_64)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
    ⊢@{IProp LLBCGF} NaPool γt ⊤ -∗
      ⌜MachineNewPost X86_64 dynDispatchProg .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
      prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId -∗
      thread_count 1 -∗
      par_lock_count 0 -∗
      output_is .Stdout "" -∗
      output_is .Stderr "" -∗
      threadWP m₀.toGlobalEnv dtTermPost 0 t₀ := by
  intro Hinv Hmem Hout Hts Hlk γt m₀ start_fn ret_ty t₀ retPtr retId
  iintro Hpool %hpost Hres _Htc1 _Hpar Hout0 Herr0
  irevert Hres
  unfold prog_init_resources
  iintro ⟨Hret_info, Hret_alive, _Huninit_ret, _Hglobs, Hfns, Hvt⟩
  let pc : ProgCtx X86_64 := mkProgCtx dtClosedBundle dynDispatchProg m₀.toGlobalEnv hpost.prog_eq
    dtClosedBundle_oracleValid dtClosedBundle_polyTysWf dtClosedBundle_oracleExact
    (fun _ h => by simp [dtClosedBundle] at h)
  have hstart_get : dynDispatchProg.functions.get ⟨mkName 0⟩ = some (makeStartFunction ⟨mkName 3⟩) := rfl
  have hfn1_get : dynDispatchProg.functions.get ⟨mkName 1⟩ = some dtDynImplFn := rfl
  have hfn2_get : dynDispatchProg.functions.get ⟨mkName 2⟩ = some dtDynDispatchFn := rfl
  have hfn3_get : dynDispatchProg.functions.get ⟨mkName 3⟩ = some dtDynMainFn := rfl
  have hstart_eq : start_fn = makeStartFunction ⟨mkName 3⟩ :=
    Option.some.inj (hpost.start_fn_eq.symm.trans hstart_get)
  irevert Hfns Hvt
  rw [show m₀.toGlobalEnv.prog = dynDispatchProg from hpost.prog_eq]
  iintro Hfns Hvt
  icases fn_init_res_extract_fnFromPtr hpost hfn1_get $$ Hfns with
    ⟨%p1, ⟨%hfn1_ptr, %hpos1, %hfn1_inj, _⟩, Hfns⟩
  icases dt_fn_init_res_extract_inBounds hpost hfn1_get $$ Hfns with
    ⟨%p1', ⟨%hfn1_ptr', %hinb1'⟩, Hfns⟩
  have hp1_eq : p1' = p1 := Option.some.inj (hfn1_ptr'.symm.trans hfn1_ptr)
  have hinb1 : SpecInt.inBounds p1.addr .Unsigned (Target.ptrSize X86_64) = true := hp1_eq ▸ hinb1'
  icases fn_init_res_extract_fnFromPtr hpost hfn2_get $$ Hfns with
    ⟨%p2, ⟨%hfn2_ptr, _, %hfn2_inj, _⟩, Hfns⟩
  icases fn_init_res_extract_fnFromPtr hpost hfn3_get $$ Hfns with
    ⟨%p3, ⟨%hfn3_ptr, _, %hfn3_inj, %hfn3_from⟩, _Hfns⟩
  icases vtable_init_res_extract_all_dom hpost $$ Hvt with ⟨%hvt_all, _Hvt⟩
  obtain ⟨pvt, hpvt_dom⟩ := hvt_all dtVt0Name dtVTable0 rfl
  have hfn1_dom : FnPtrDomValid pc.env ⟨mkName 1⟩ p1 := ⟨hfn1_ptr, hfn1_inj⟩
  have hfn2_dom : FnPtrDomValid pc.env ⟨mkName 2⟩ p2 := ⟨hfn2_ptr, hfn2_inj⟩
  have hfn3_get' : pc.env.fn_ptrs.get ⟨mkName 3⟩ = some p3 := hfn3_ptr
  have hfn3_from' : (pc.env.fnFromPtr (.Ptr (p3.widen none))).run = .ret (.ok dtDynMainFn) := hfn3_from
  have hvt_from : (pc.env.vtableFromPtr pvt).run = .ret (.ok dtVTable0) :=
    hpvt_dom.2.2.2 dtVTable0 (by change m₀.prog.vtables.get _ = _; rw [hpost.prog_eq]; rfl)
  let fr0 : StackFrame (BasicMem X86_64) := {
    func := makeStartFunction ⟨mkName 3⟩
    locals := SpecMap.empty.insertOnly ⟨mkName 0⟩ retPtr
    stack_pop_action := .BottomOfStack
    next_block := ⟨mkName 0⟩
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
  iapply (threadWP_fupd m₀.toGlobalEnv dtTermPost 0 t₀)
  let κ0 : InstCtx X86_64 LLBCGF pc SemCtx.empty := InstCtx.empty
  imod (LLBCFrame.alloc_empty κ0 γt) with ⟨%γf, Hframe⟩
  imodintro
  have hpc_env : pc.env = m₀.toGlobalEnv := rfl
  have hstk_fr0 : ([fr0] : SpecList (StackFrame (BasicMem X86_64))) = [] ++ [fr0] := rfl
  rw [ht0_eq, hstk_fr0, ← hpc_env]
  iapply (LCfgWP_adequacy κ0 γt γf dtTermPost 0 (F := ⊤) (fun _ _ => iprop(False)))
  isplitr [Hframe Hpool]
  · ihave Hret_tok : stackSlotTok X86_64 retId .Stack retPtr.addr Size.ZERO Align.ONE $$ [Hret_info Hret_alive]
    · unfold stackSlotTok
      isplitl [Hret_info]; · iexact Hret_info
      rw [show Size.ZERO.bytesNat = 0 from rfl]
      simp only [↓reduceIte]
      iexact Hret_alive
    ihave Hret_uninit : live_place_pts_uninit X86_64 pc.env ⟨retPtr.widen none, true⟩ (.own 1) MiniRust.unitTy $$ [_Huninit_ret]
    · iapply (live_place_pts_uninit_zst pc.env _ (.own 1) MiniRust.unitTy Size.ZERO Align.ONE
        dtUnitTy_layout rfl).mpr
      iexact _Huninit_ret
    icases stackSlotTok_extract_info retId .Stack retPtr.addr Size.ZERO Align.ONE $$ Hret_tok with
      ⟨_Hret_tok, #Hret_info_ex⟩
    have hprov_ret : retPtr.provenance = some (retId, ()) := hpost.retPtr_prov
    have hret_ptr_eq : retPtr = { addr := retPtr.addr, provenance := some (retId, ()) } := by
      rcases retPtr with ⟨_, _⟩; dsimp only at hprov_ret; rw [hprov_ret]
    have hwf_unit : MiniRust.unitTy.Wf X86_64 pc.env.prog := dtUnitTy_wf pc.env.prog
    let blk0 : BasicBlock := {
      statements := []
      terminator := .Call (.Constant (.FnPointer ⟨mkName 3⟩) (.Ptr .FnPtr)) .Rust []
        (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    }
    let blk1 : BasicBlock := {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local ⟨mkName 0⟩) none
      kind := .Regular
    }
    have hbb0 : fr0.func.blocks.get fr0.next_block = some blk0 := rfl
    have hst0 : (fr0.next_stmt == blk0.statements.len) = true := rfl
    let specMap : FnName → Option (LFnSpec LLBCGF) := fun n =>
      if n == ⟨mkName 3⟩ then some (dtDynMainSpec pc) else none
    have hpc_out : pc.env.stdout = .Stdout := hpost.stdout_eq
    have hpc_err : pc.env.stderr = .Stderr := hpost.stderr_eq
    have hfn3_prog : pc.env.prog.functions.get ⟨mkName 3⟩ = some dtDynMainFn := by
      change m₀.prog.functions.get ⟨mkName 3⟩ = some dtDynMainFn
      rw [hpost.prog_eq]; rfl
    iapply (lcfg_call_uninit_spec polyTrait_widePtrWf κ0 γt γf dtTermPost 0 (F := ⊤)
      (fun _ _ => iprop(False)) [] fr0 [] blk0
      (.Constant (.FnPointer ⟨mkName 3⟩) (.Ptr .FnPtr)) .Rust [] (.Local ⟨mkName 0⟩) ⟨mkName 1⟩ none
      specMap ⟨mkName 3⟩ dtDynMainFn (dtDynMainSpec pc)
      iprop(alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
        live_place_pts_uninit X86_64 pc.env ⟨retPtr.widen none, true⟩ (.own 1) MiniRust.unitTy ∗
        output_is .Stdout "" ∗ output_is .Stderr "")
      hbb0 hst0 rfl hfn3_prog rfl)
    · iintro ⟨#Hri, Hru, Hout0_i, Herr0_i⟩
      let self0 : Thread (BasicMem X86_64) := { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] }
      isplitr
      · unfold LAllFnSpecs
        imodintro
        iintro %fnName %func %spec ⟨%hfn, %hsp⟩
        dsimp [specMap] at hsp
        split at hsp
        · rename_i heq3
          simp only [beq_iff_eq] at heq3
          subst heq3
          cases hsp
          have hfn3 : func = dtDynMainFn := by
            have h' : pc.env.prog.functions.get ⟨mkName 3⟩ = some func := hfn
            rw [show pc.env.prog = dynDispatchProg from hpost.prog_eq] at h'
            have h3 : dynDispatchProg.functions.get ⟨mkName 3⟩ = some dtDynMainFn := rfl
            rw [h3] at h'; cases h'; rfl
          subst hfn3
          unfold lfn_spec
          iapply (dynDispatchMain_spec pc dtTermPost hpost.prog_eq
            ⟨p1, hfn1_dom, hinb1, Int.ne_of_gt hpos1⟩ ⟨p2, hfn2_dom⟩ ⟨pvt, hpvt_dom.1, hpvt_dom.2.2.1, hvt_from⟩)
        · cases hsp
      ihave #Hloc0 := mk_localPlace (frame := fr0) (x := 0) (id := retId) (ba := retPtr.addr)
        (ty := MiniRust.unitTy) (sz := Size.ZERO) (al := Align.ONE) rfl
        (by rw [← hret_ptr_eq]; rfl) $$ Hri
      ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0 self0 fr0 0 retId retPtr.addr
        MiniRust.unitTy Size.ZERO Align.ONE (Thread.curFrame_append_singleton [] fr0 .Enabled []) $$ Hloc0
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0) $$ [Hru Hout0_i Herr0_i] Hpl0
      iintro %rp0 %rt0 ⟨%hrp0, %hrt0⟩
      rw [show stackPlace retId retPtr.addr = ⟨retPtr.widen none, true⟩ from by rw [hret_ptr_eq]; rfl] at hrp0
      subst hrp0 hrt0
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      isplitl [Hru]; · iexact Hru
      ihave Hfn_vl := lval_const_fnPointer κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0
        self0 ⟨mkName 3⟩ (.Ptr .FnPtr) p3 hfn3_get' $$ []
      · itrivial
      iapply (LValWP_wand κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0) $$ [Hout0_i Herr0_i] Hfn_vl
      iintro %cv %ct ⟨%hcv, %hct⟩
      subst hcv hct
      isplitr; · ipureintro; exact hfn3_from'
      ihave Hargs_nil := LArgListWP_nil κ0 γt γf (threadWP pc.env dtTermPost) 0 (F := ⊤) self0 $$ []
      · itrivial
      iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env dtTermPost) 0) $$ [Hout0_i Herr0_i] Hargs_nil
      iintro %evalArgs %heval
      subst heval
      iexists MiniRust.unitTy
      isplitr
      · ipureintro
        refine ⟨by rw [show pc.env.prog = dynDispatchProg from hpost.prog_eq]; exact dtDynMainFn_wf,
          dtDynMainFn_validSize, rfl, rfl, by cbv, rfl, ?_⟩
        intro _ _ _ hmem; simp [dtDynMainFn] at hmem
      isplitr; · dsimp only [listSep]; itrivial
      isplitl [Hout0_i]; · dsimp only [dtDynMainSpec]; rw [hpc_out]; iexact Hout0_i
      dsimp only [dtDynMainSpec]
      iintro %rv %cth1 %hjmp1 ⟨%hrv, Hout42⟩ Hret_live
      irevert Hout42; rw [hpc_out]; iintro Hout42
      have hcth1_eq : cth1 =
          { stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] } := by
        have hj := Thread.jumpToBlock_append_singleton [] fr0 .Enabled [] ⟨mkName 1⟩
        rw [hj] at hjmp1; cases hjmp1; rfl
      subst hcth1_eq
      let fr1 : StackFrame (BasicMem X86_64) := fr0.jumpToBlock ⟨mkName 1⟩
      have hbb1 : fr1.func.blocks.get fr1.next_block = some blk1 := rfl
      have hst1 : (fr1.next_stmt == blk1.statements.len) = true := rfl
      iapply (lcfg_intrinsic_exit κ0 γt γf dtTermPost 0 (F₁ := ⊤) (F₂ := ⊤) (F₃ := ⊤)
        (fun _ _ => iprop(False)) [] fr1 [] blk1 [] (.Local ⟨mkName 0⟩) none hbb1 hst1 rfl)
      inext
      let th1 : Thread (BasicMem X86_64) := { stack := [] ++ [fr1], state := .Enabled, unwind_payloads := [] }
      ihave #Hloc0_1 := mk_localPlace (frame := fr1) (x := 0) (id := retId) (ba := retPtr.addr)
        (ty := MiniRust.unitTy) (sz := Size.ZERO) (al := Align.ONE) rfl
        (by rw [← hret_ptr_eq]; rfl) $$ Hri
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0 (E := ⊤) (F := ⊤)
        th1 fr1 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE
        (Thread.curFrame_append_singleton [] fr1 .Enabled []) $$ Hloc0_1
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0) $$ [Hout42 Herr0_i] Hpl1
      iintro %_ %_ _
      ihave Hnil1 := LValTypedListWP_nil κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0 (F := ⊤) th1 $$ []
      · itrivial
      iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env dtTermPost) NoErrPost 0) $$ [Hout42 Herr0_i] Hnil1
      iintro %_ _
      unfold dtTermPost
      isplit
      · isplitr; · ipureintro; exact Or.inl rfl
        isplitl [Hout42]; · iexact Hout42
        iexact Herr0_i
      · isplitr; · ipureintro; exact Or.inr rfl
        isplitl [Hout42]; · iexact Hout42
        iexact Herr0_i
    · inext; iframe Hret_info_ex Hret_uninit Hout0 Herr0
  · isplitl [Hframe]; · iexact Hframe
    isplitl [Hpool]; · iexact Hpool
    iintro %_ %_ _ _ _ %hbot; exact False.elim hbot

/-- **Part 3 Closed I/O Adequacy**: parameter-free coinductive `SafeStepsIO` theorem (partial
    correctness under `BasicMem X86_64`) over the hand-constructed `dynDispatchProg`, routed
    through `LLBC.llbc_par_verify_io_step` and depending strictly on
    `[propext, Classical.choice, Quot.sound]`. -/
theorem dynDispatchProg_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) dtTermOk "" ""
      (Machine.new (BasicMem X86_64) dynDispatchProg () .Stdout .Stderr).run :=
  LLBC.llbc_par_verify_io_step dynDispatchProg dynDispatchProg_initOk
    (fun {_ _ _ _} => dtTermPost) dtTermOk
    (fun {_ _ _ _} info out err => dtTermPost_agree info out err) dynDispatchProg_hWP

/-- **Part 3 Closed Iris-Free Raw Trace Safety**: parameter-free `RawMachineTrace` adequacy
    theorem over `dynDispatchProg` via `LLBC.llbc_verified_program_no_ub_panic_abort_x86_64`
    (partial correctness under `BasicMem X86_64`): `dynDispatchProg` never hits `.Ub`, `.Abort`,
    `.IllFormed`, or Specr spec-panic, and any `.MachineStop` / `.MemoryLeak` termination prints
    `"42\n"` to stdout and `""` to stderr. -/
theorem dynDispatchProg_no_ub_panic_abort :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) dynDispatchProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          dtTermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              dtTermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine LLBC.llbc_verified_program_no_ub_panic_abort_x86_64
    dynDispatchProg dynDispatchProg_initOk
    (fun {_ _ _ _} => dtTermPost) dtTermOk
    (fun {Hinv Hout Hts Hlk} info out err => dtTermPost_agree info out err) ?_ dynDispatchProg_hWP
  intro info out err h
  cases info <;> simp [dtTermOk] at h ⊢

end Part3ClosedAdequacy

end LLBC.Showcases.DynTraitDispatch
