# MiniRust → Lean 4 Translation Plan

This document specifies the hand-crafted ("vibe-translated") Lean 4 encoding of MiniRust (`slop-2` specification) and `libspecr`, designed both as an executable semantics and as a clean target design to inform the automated Lean translator.

---

## 1. Repository Layout & Toolchain

- **Directory**: `/usr/local/google/home/jhostert/internship/minirust/minirust-lean/` (sibling to `minirust/` and `specr/`)
- **Toolchain**: `leanprover/lean4:v4.35.0`
- **External dependencies**: None (`Std` and `Lean.Data.Json` from Lean core only).
- **Lean options**: `autoImplicit = false`, `relaxedAutoImplicit = false`.

Module structure:
```text
minirust-lean/
├── Specr.lean / Specr/
│   ├── ITree.lean          -- EffectSig, ITree, ChoiceType, MiniRustSig, PanicSig, HasPanic, helpers, coinductive SafeSteps/SafeRun
│   ├── Primitives.lean     -- Signedness, Mutability, Endianness, Name, SpecInt ops (tdiv/tmod/bitwise), Size, Align
│   ├── Collections.lean    -- SpecList (abbrev List), SpecMap, SpecSet + indexAtM / subslice / mutateAtM helpers
│   └── Json.lean           -- FromJson / ToJson instances matching serde_json wire format (UInt8, UInt32, Size, Align, Name, SpecMap, SpecSet)
├── MiniRust.lean / MiniRust/
│   ├── Prelude/
│   │   ├── Main.lean       -- Offset, TerminationInfo, PanicM, OptionM, ResultM, ResultPanicM, NdResultM, throw*/ensure* helpers
│   │   └── Target.lean     -- class Target, X86_64
│   ├── Mem/
│   │   ├── Pointer.lean    -- Address, ThinPointer, PointerMeta, Pointer, TraitName, LayoutStrategy, PointerMetaKind, PtrType, AbstractByte, AllocationKind
│   │   ├── Interface.lean  -- class Memory, Memory.signedDereferenceable
│   │   ├── IntPtrCast.lean -- Exposed provenance tracking (`IntPtrCast.expose` / `int2ptr`)
│   │   ├── Basic.lean      -- BasicMemory / BasicMem (`allocate`, `deallocate`, `store`, `load`, `leakCheck`)
│   │   ├── Concurrent.lean -- ThreadId, Atomicity, Access, ConcurrentMemory (data race tracking)
│   │   └── TreeBorrows.lean -- TreeBorrowsMemory (Node borrow tree, PermissionProt/PermissionUnprot, ReborrowSettings, protectors, unsafe cells)
│   ├── Lang/
│   │   ├── Types.lean      -- IntType (align/align?, withOverflow/withOverflow?), PrimPattern, Discriminator, mutual Ty & Variant, Ty.layout, Ty.layout?, Ty.metaKind
│   │   ├── Values.lean     -- Value, Place, unitValue
│   │   ├── Syntax.lean     -- Program AST matching minimize/serde JSON (ValueExpr, PlaceExpr, Statement, Terminator, Function, Global, VTable, Program, LayoutStrategy.computeSizeAndAlign)
│   │   ├── Representation.lean -- Ty.encode / Ty.decode, decodeDiscriminant / encodeDiscriminant
│   │   ├── WellFormed.lean -- Pure, kernel-total structural WF checker in `WfM := Except String` (`Program.checkWf`, `Function.checkWf`, `Ty.checkWf`) + `Decidable` `Prop` predicates (`Program.Wf`, `Function.Wf`, `Ty.Wf`)
│   │   ├── MachineState.lean -- StackFrame, ThreadState, Thread, GlobalEnv, ThreadExec, SchedulerPool, ConcSig, Machine
│   │   ├── Step/
│   │   │   ├── Operators.lean   -- evalUnOp, evalBinOp, evalIntBinOp, evalCastOp, ptrOffset*
│   │   │   ├── Expressions.lean -- Total evalValue / evalValueList / evalPlace (on ThreadExec + Machine), evalConstant, placeLoad
│   │   │   ├── Statements.lean  -- evalStatement, placeStore, retagVal (on ThreadExec + Machine)
│   │   │   ├── Locks.lean       -- lockCreate, lockAcquire, lockRelease
│   │   │   ├── Intrinsics.lean  -- Total checkAbiCompatibility, createFrame, evalSharedIntrinsic, ThreadExec.evalIntrinsic, Machine.evalIntrinsic
│   │   │   └── Terminators.lean -- ThreadExec.evalTerminator, ThreadExec.step, Machine.evalTerminator, evalCall, terminateActiveThread
│   │   ├── Machine.lean    -- SchedulerPool.interpConcM, Machine.new, Machine.step, Machine.stepModular, TermOk, TermOkModLeak, SafeProgram, SafeProgramModular, SafeProgramModLeak
│   │   └── StepEquiv.lean  -- Zero-sorry equivalence & adequacy proofs (`stepModular_eq_step`, `safeProgramModular_iff_safeProgram`, `step_single_thread_eq`)
│   ├── Run.lean            -- Seeded ITree interpreter (`runProgramPure`, `runBasicProgramPure`, `runTreeBorrowsProgramPure`, `runBasicProgramIO`, `runTreeBorrowsProgramIO`, `samplePickInt`, `choosePredictOptProv`)
│   └── Tests.lean          -- Representation/Tree Borrows/WF `#guard` tests, state-machine invariants, `Decidable` WF proofs (`minimalExitProg_wf`, `printAndExitProg_wf`), zero-`sorry` coinductive safety proofs (`minimalExitProg_safe`, `minimalExitProg_safe_treeBorrows`, `printAndExitProg_safe_treeBorrows`)
├── ParseJsonTest.lean      -- JSON round-trip & WF test harness against `minimize --minimize-dump=json` outputs
└── MiniRun.lean            -- Executable `minirun-lean` CLI (`--seed`, `--runs`, `--max-steps`, `--minirust-tree-borrows`, `--minirust-tree-borrows-implicit-writes`) with upstream exit codes (`0`/`101`/`102`)
```

---

## 2. Core Concept Mapping (`specr` / Rust → Lean 4)

| Rust / `specr` Concept | Lean 4 Representation | Notes / Rationale |
|---|---|---|
| `Int` | Lean `Int` | Lean `/` and `%` are Euclidean (`ediv`/`emod`); Rust `/` and `%` truncate toward zero. Always use explicit `SpecInt.tdiv` / `SpecInt.tmod` for Rust division/remainder, `SpecInt.divEuclid` / `SpecInt.remEuclid` for Euclidean ops. Two's-complement bitwise ops (`bitAnd`, `bitOr`, `bitXor`, `bitNot`, `shl`, `shr`) match `num_bigint::BigInt`. |
| `Size` | `structure Size where raw : Nat` | Intrinsic invariant (`raw ≥ 0` holds structurally without proof fields). Exposes `Int`-based `libspecr` API (`fromBytes`, `fromBits`, `bytes`, `bits`, `alignTo`, `+`, `*`). |
| `Align` | `structure Align where log2 : Nat` | Intrinsic invariant (`bytes = 2 ^ log2` is always a power of two, no proof field). |
| `Signedness`, `Mutability`, `Endianness` | Simple inductives (`Signed \| Unsigned`, `Mutable \| Immutable`, `LittleEndian \| BigEndian`) | Derives `BEq, DecidableEq, Ord, Repr, FromJson, ToJson`. |
| `Name` | `structure Name where raw : UInt32` | Preserves `u32` range; serializes transparently as bare JSON integer. |
| `FnName`, `GlobalName`, `VTableName`, `TraitMethodName`, `LocalName`, `BbName`, `TraitName`, `AllocId` | Single-field wrappers over `Name` (or `Nat`/`Int`) | Transparent `FromJson`/`ToJson` instances so `{"Local": 3}` or `"start": 7` matches `serde_json`'s newtype-struct serialization. |
| `List<T>` | `abbrev SpecList (T : Type) := List T` | Must be an `abbrev` (not a wrapper `structure`) so Lean 4.35's kernel accepts `SpecList` inside nested inductives (`Ty`, `Value`, `ValueExpr`). |
| `Map<K, V>` | `structure SpecMap (K V : Type) where entries : List (K × V)` | Lean 4.35 kernel rejects `Std.TreeMap` (`WF` proof field) inside nested inductives (`Ty`, `Discriminator`). Canonical operations maintain key-sorted order via `[Ord K]`; `FromJson` parses `[[k, v], ...]` and rejects duplicate keys; `ToJson` emits `[[k, v], ...]`. |
| `Set<K>` | `structure SpecSet (K : Type) where elements : List K` | Canonical deduplicated/sorted `List K` via `[Ord K]`. `FromJson`/`ToJson` parses/emits `[k, ...]`. |
| `NdResult<T, TerminationInfo>` | `ExceptT TerminationInfo (ITree (MiniRustSig Prov)) T` | `TerminationInfo` stays in `ExceptT` (not an ITree event) so `.is_ok()` / `.unwrap()` inspection works directly in `check_ptr` and `typed_store`. |
| `Result<T, TerminationInfo>` (panicking) | `ExceptT TerminationInfo (ITree PanicSig) T` (or `ITree E` with `[HasPanic E]`) | Auto-lifts via `MonadLift (ITree PanicSig) (ITree E)` into `ITree (MiniRustSig Prov)` and `ExceptT` / `OptionT`. Static well-formedness (`WellFormed.lean`) is completely pure (`WfM := Except String`), exposing `Decidable` `Prop` predicates (`Program.Wf`, `Function.Wf`, `Ty.Wf`). |
| `Option<T>` (in `spec/`, fallible panic) | `OptionT (ITree E) T` (and `ExceptT TerminationInfo (ITree E) (Option T)` for `Result<Option<T>>`) | Pure data accessors (`Map.get`, `Size.fromBytes`, `AbstractByte.data`) return plain `Option T`. |
| Pure predicates / getters | Plain Lean `T` | Helpers used inside `pick`/`predict` predicates (`Allocation.overlaps`, `Align.isAligned`, `Int.inBounds`, etc.) remain pure `Bool` / `T`. All `spec/` functions that may panic return `ITree`. |
| `pick(distr, pred)` | `.vis (.pick dom distr pred) k` | `dom : ChoiceType Prov` (`\| int \| optProv`) keeps `MiniRustReq`/`ITree` inside `Type 0 → Type 0`, avoiding universe `Type 1` errors when binding functions or closures in `do`-blocks. |
| `predict(pred)` | `.vis (.predict dom pred) k` | Non-demonic oracle event over `ChoiceType Prov`, yielding `{ x : dom.Carrier // pred x = true }`. |
| `panic!`, `unreachable!`, `assert!`, `.unwrap()`, `a[b]` | `.vis (.panic msg) Empty.elim` (`specPanic`) | Contained via `HasPanic` / `PanicSig`; `Machine` and runtime treat this as a spec bug (`Empty` continuation). |
| `DynWrite`, `write!` | `inductive DynWrite \| Stdout \| Stderr` + `.vis (.write stream text)` | Avoids `IO` / trait-object state in `Machine`; `ITree` yields observable write events. |
| `&mut` parameters | Tuple return `(res, mut1', ...)` | Follows Aeneas style; Lean's `do`-notation `let mut` handles local rebinding cleanly. |
| `Target` & `Memory` traits | `class Target (T : Type)` & `class Memory (M : Type)` | `Memory` bundles `T`, `Provenance`, `FrameExtra`, `Params` with `[Target T]`, `[DecidableEq Provenance]`, `[Ord Provenance]`, `[Inhabited Params]`. |
| Serde identifiers | Preserve `specr` casing (`PascalCase` constructors, `snake_case` fields, French quotes `«end»` for keywords) | Matches `minimize`'s `serde_json` format directly with `deriving FromJson, ToJson` (`«end»` serializes as `"end"`). |

---

## 3. Universe-Safe Interaction Trees (`Type 0 → Type 0`)

Quantifying an ITree's `vis` constructor directly over `{X : Type 0} (e : E X) (k : X → ITree E R)` forces `ITree` into `Type 1` (`Type 0 → Type 1`), which breaks binding closures (`Nat → ITree E Nat`) in `do`-notation due to Lean's predicativity check.

Instead, we formalize effects via a small `EffectSig : Type 1` descriptor in `Type 0` responses:
```lean
structure EffectSig where
  Req : Type
  Resp : Req → Type

inductive ITree (E : EffectSig) (R : Type) : Type where
  | ret (r : R)
  | vis (q : E.Req) (k : E.Resp q → ITree E R)
```
Because every `E.Req : Type 0` and `E.Resp q : Type 0`, `ITree E` lives strictly in `Type 0 → Type 0`!
- `PanicSig` has `Req := PanicReq` (`panic (msg : String)` → `Empty`).
- `MiniRustSig Prov` has `Req := MiniRustReq Prov` (`panic`, `write`, `pick`, `predict`) indexed by `ChoiceType Prov` (`| int | optProv`).
- `MonadLift (ITree PanicSig) (ITree E)` (given `[HasPanic E]`) lifts any `PanicSig` helper transparently into `MiniRustSig Prov`, `ExceptT`, and `OptionT` inside `do`-blocks.

---

## 4. Handling Recursion & Whole-Program Semantics

1. **Finite `spec/` steps vs. infinite `Machine.run`**:
   An audit of `minirust/spec/` shows **0 unbounded `loop`s** (only 2 bounded `while let` local-cleanup loops on `Return` / `ResumeUnwind`). Every single `Machine.step` therefore terminates as a **finite inductive `ITree`**.
2. **Recursion & termination in `spec/`**:
   **All** operational semantics functions — including `Ty.layout`, `Ty.metaKind`, `LayoutStrategy.computeSizeAndAlign`, `Ty.checkWf`, `Discriminator.checkWf`, `ValueExpr.checkWf`, `PlaceExpr.checkWf`, `decodeDiscriminant`, `Ty.decode`, `Ty.encode`, `checkValue`, `retagVal`, `evalValue`, `evalPlace`, `checkAbiCompatibility`, and `TreeBorrowsMemory` (`Node.access`, `Node.accessNode`, `Node.releaseProtector`, `UnsafeCellStrategy.freezeMask`, etc.) — are **kernel-total** (`termination_by` / structural recursion) so whole-program proofs reduce cleanly in Lean's kernel without opaque axioms or operational `partial`s. Only the four private AST JSON serialization/deserialization helpers (`valueExprToJson`, `placeExprToJson`, `valueExprFromJson?`, `placeExprFromJson?`) in `MiniRust/Lang/Syntax.lean` use `partial`.
3. **Interpreting `ITree` (Execution vs. Proofs)**:
   - **Proving / Coinductive Whole-Program Semantics (`Machine.SafeExec` / `Machine.SafeProgram`)**: Defined in `Prop` via Lean 4.35 `coinductive` predicates over single-step `ITree` execution (`SafeSteps` and `SafeRun` in `Specr/ITree.lean`, where `SpecTree.ret (.error e)` requires `TermOk e`, `.write` preserves safety, demonic `.pick` quantifies universally, and angelic `.predict` quantifies existentially; proven in-kernel with zero `sorry`s for both `BasicMem X86_64` and `TreeBorrowsMemory X86_64`, including `printAndExitProg_safe_treeBorrows` with `SafeSteps.write`).
   - **Executable `minirun-lean`**: Approximates demonic `MiniRustReq.pick` using Lean's seeded `StdGen` PRNG (`IntDistribution.sample` + finite enumeration fallback for small domains + predicate rejection sampling), captures or streams `MiniRustReq.write` (`Stdout` / `Stderr`), resolves angelic `MiniRustReq.predict` over `Option Provenance` via `choosePredictOptProv` (trying exposed provenance candidates before `none`), and supports both `BasicMem X86_64` and `TreeBorrowsMemory X86_64` (`--minirust-tree-borrows`, `--minirust-tree-borrows-implicit-writes`).

---

## 5. Staged Milestones

- **Milestone 1 (Complete)**: Plan + `Specr` foundation + MiniRust AST / Types / Values / MemInterface / Layout (`Ty.layout`, `metaKind`, `computeSizeAndAlign`, `IntType` helpers) + `ParseJsonTest` verified round-trip parsing `minimize --minimize-dump=json` outputs.
- **Milestone 2 (Complete)**: `Mem/Basic` (`BasicMemory`), `ConcurrentMemory`, `IntPtrCast`, full operational semantics (`Machine`, expressions, places, representation relation, operators, statements, locks, terminators, intrinsics, total `checkWf`), executable `minirun-lean` CLI verified across 92 non-Tree-Borrows `minimize/tests/{pass,ub,panic}` variants, and zero-`sorry` coinductive safety proof `minimalExitProg_safe`.
- **Milestone 3 (Complete)**: Zero operational `partial` definitions across `spec/` semantics, full `TreeBorrowsMemory` implementation (`MiniRust/Mem/TreeBorrows.lean`) + CLI wiring (`--minirust-tree-borrows`, `--minirust-tree-borrows-implicit-writes`), all 144 `minimize/tests/{pass,ub,panic}` variants (including all 52 Tree Borrows variants) verified against `parse-json-test` and `minirun-lean`, and zero-`sorry` Tree Borrows state-machine theorems & coinductive `SafeProgram` proofs (`minimalExitProg_safe_treeBorrows`, `printAndExitProg_safe_treeBorrows`).
