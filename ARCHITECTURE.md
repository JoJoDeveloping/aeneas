# `minirust-lean` Architecture & Verification Guide

This document describes the architecture, module layering, runtime execution model, and four-tier testing/verification pipeline of the Lean 4 formalization of MiniRust and `libspecr` in [minirust-lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean).

---

## 1. High-Level Package & Build Structure

`minirust-lean` is split into **two Lake packages** (`leanprover/lean4:v4.35.0`, `autoImplicit = false`, `relaxedAutoImplicit = false`) to enforce a hard, compiler-checked TCB boundary:

1. **Standalone TCB package — [tcb/](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/tcb) (`minirust-tcb`, [tcb/lakefile.toml](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/tcb/lakefile.toml))**: Zero external dependencies (no `iris-lean`, `batteries`, or `Qq`; `cd tcb && lake build` compiles in 27 jobs).
   - `Specr` ([tcb/Specr.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/tcb/Specr.lean)): Lean encoding of `libspecr` (Interaction Trees, `SafeSteps`/`SafeStepsIO`, `SpecInt`/`Size`/`Align`, canonical collections, and `serde_json` codecs).
   - `MiniRustSpec` ([tcb/MiniRustSpec.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/tcb/MiniRustSpec.lean), `namespace MiniRust`): Complete MiniRust operational specification (`Prelude/*`, `Mem/*`, `Lang/{Types,Values,Syntax,Representation,EnumWfCheck,WellFormed,MachineState,StepHelpers,LangStep,Machine}.lean`).
2. **Proofs, Program Logic, & Tooling package — [minirust-lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean) ([lakefile.toml](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/lakefile.toml))**: Requires local `minirust-tcb` (`path = "tcb"`) + upstream [`iris-lean`](https://github.com/leanprover-community/iris-lean) (`v4.35.0`, mathlib-free: `Iris`, `batteries`, `Qq`).

| Package / Target | Kind | Root Module | Role |
|---|---|---|---|
| `tcb` / `Specr` | `lean_lib` (TCB) | [tcb/Specr.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/tcb/Specr.lean) | Lean encoding of `libspecr`: Interaction Trees, `SafeSteps`/`SafeStepsIO`, integer/layout primitives, canonical collections, and `serde_json` codecs |
| `tcb` / `MiniRustSpec` | `lean_lib` (TCB) | [tcb/MiniRustSpec.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/tcb/MiniRustSpec.lean) | Complete MiniRust operational spec: AST, byte representation, pure `WfM` + `EnumWfCheck`, `BasicMem`/`TreeBorrowsMemory`/`ConcurrentMemory`, and algebraic ITree `Machine.new`/`Machine.step` |
| `MiniRust` | `lean_lib` | [MiniRust.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust.lean) | Meta-theory proofs (`MiniRust/Meta/{RepresentationLemmas,EnumWf}.lean`), upstream `Iris-Lean` (`IProp GF`) program logic & showcases (`MiniRust/Iris/*`), pure/IO runners (`MiniRust/Run.lean`, `RunSoundness.lean`), and tests (`MiniRust/Tests.lean`) |
| `parse-json-test` | `lean_exe` | [ParseJsonTest.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/ParseJsonTest.lean) | Batch validator (`import MiniRustSpec`) checking JSON parsing, `ToJson`/`FromJson` AST round-trip equality, local layout computation, and `Program.checkWf` |
| `minirun-lean` | `lean_exe` | [MiniRun.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRun.lean) | Drop-in CLI interpreter (`import MiniRust.Run`) matching upstream `minirun` flags, stdout/stderr behavior, and exit codes (`0`, `101`, `102`) |

### Module Dependency DAG

Unlike Rust—where a single crate permits cyclic cross-module references—Lean 4 enforces a strict DAG across files:

```mermaid
flowchart TD
    subgraph Specr["Layer 1: Specr (libspecr Foundation)"]
        ITree["Specr/ITree.lean"] --> Prim["Specr/Primitives.lean"]
        Prim --> Coll["Specr/Collections.lean"]
        Coll --> SJson["Specr/Json.lean"]
    end

    subgraph PreludeMem["Layer 2: Prelude & Memory Models"]
        SJson --> PMain["Prelude/Main.lean"]
        PMain --> PTarget["Prelude/Target.lean"]
        PTarget --> Ptr["Mem/Pointer.lean"]
        Ptr --> IPC["Mem/IntPtrCast.lean"]
        Syntax --> MemIf["Mem/Interface.lean"]
        MemIf --> Basic["Mem/Basic.lean"]
        MemIf --> Conc["Mem/Concurrent.lean"]
        Basic --> TB["Mem/TreeBorrows.lean"]
    end

    subgraph Lang["Layer 3: Language & Small-Step Machine"]
        Ptr --> Types["Lang/Types.lean"]
        Types --> Values["Lang/Values.lean"]
        Values --> Syntax["Lang/Syntax.lean"]
        Conc --> Repr["Lang/Representation.lean"]
        Syntax --> WF["Lang/WellFormed.lean"]
        Repr --> WF
        IPC --> MState["Lang/MachineState.lean"]
        WF --> MState
        MState --> Ops["Step/Operators.lean"]
        Ops --> Expr["Step/Expressions.lean"]
        Expr --> Stmt["Step/Statements.lean"]
        MState --> Locks["Step/Locks.lean"]
        Stmt --> Intr["Step/Intrinsics.lean"]
        Locks --> Intr
        Intr --> Term["Step/Terminators.lean"]
        Term --> LStep["Lang/LangStep.lean"]
        LStep --> Mach["Lang/Machine.lean"]
    end

    subgraph Runners["Layer 4: Runners, CLI, & Verification"]
        Mach --> Run["MiniRust/Run.lean"]
        Basic --> Run
        TB --> Run
        Run --> Tests["MiniRust/Tests.lean"]
        Tests --> PJT["ParseJsonTest.lean"]
        Tests --> MRun["MiniRun.lean"]
    end
```

> [!IMPORTANT]
> **Total Operational Semantics**: Every operational definition across `Specr` and `MiniRust` is kernel-total (`0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` operational `partial`s, and `0` kernel-opaque derived `BEq` instances). Only the four private `ValueExpr`/`PlaceExpr` JSON helper functions in [Syntax.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Syntax.lean#L200-L299) use `partial`.

---

## 2. Layer 1: `Specr` (`libspecr` Runtime & Effect Foundation)

### 2.1 Universe-Safe Interaction Trees ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean))
- **`EffectSig` & `ITree`** ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L6-L58)): An effect signature packages `Req : Type` and `Resp : Req → Type` in `Type 0`. `ITree E R` is a finite inductive tree (`| ret (r : R) | vis (q : E.Req) (k : E.Resp q → ITree E R)`) of type `Type → Type` with a kernel-proved `LawfulMonad` instance (`bind_pure`, `pure_bind`, `bind_assoc`).
- **Effect Signatures** ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L75-L151)):
  - `PanicSig`: Single uninhabited-response event `.panic (msg : String)` (`Resp := Empty`) for spec bug assertions (`assert!`, `unwrap`, out-of-bounds indexing).
  - `MiniRustSig Prov` (`SpecTree Prov`): Parameterized by pointer provenance `Prov`, supporting four request constructors:
    1. `.panic (msg : String)` → `Empty`
    2. `.write (stream : DynWrite) (text : String)` → `Unit` (where `DynWrite` is `Stdout | Stderr`)
    3. `.pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)` → `{ x : dom.Carrier // pred x = true }`
    4. `.predict (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)` → `{ x : dom.Carrier // pred x = true }`
  - `ChoiceType Prov` (`| int | optProv`) keeps `MiniRustReq Prov` in `Type 0` while covering all nondeterministic choices in MiniRust (integer/address/thread-ID picks and `int2ptr` provenance prediction).
  - `HasPanic` + `ITree.liftPanic` provide `MonadLift` instances lifting `ITree PanicSig` (and `ExceptT`/`OptionT` over `PanicSig`) automatically into `SpecTree Prov`.
- **Coinductive Whole-Program Semantics** ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L217-L239)): Because every individual machine step terminates finitely while whole programs may run unboundedly or diverge, Lean 4.35's `coinductive SafeSteps` defines safety over repeated `step : S → SpecTree Prov (Except ERes S)` transitions:
  - `.ret (.error e)` requires `TermOk e` (`e = .MachineStop`);
  - `.ret (.ok s')` steps coinductively to `SafeSteps step TermOk (step s')`;
  - `.vis (.write st text) k` steps through `k ()`;
  - `.vis (.pick ...) k` quantifies **universally** (`∀ x : { x // pred x = true }, SafeSteps ... (k x)`);
  - `.vis (.predict ...) k` quantifies **existentially** (`∃ x : { x // pred x = true }, SafeSteps ... (k x)`);
  - `.vis (.panic msg) _` has **no constructor**, so safety proofs statically rule out spec panics as well as UB, deadlocks, aborts, and memory leaks.

### 2.2 Mathematical Primitives & Intrinsic Layout Invariants ([Primitives.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Primitives.lean))
- **`SpecInt`** ([Primitives.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Primitives.lean#L31-L156)): Explicit operations over unbounded `Int` matching Rust's `num_bigint::BigInt` and `libspecr::Int`:
  - Truncating-toward-zero division/remainder (`tdiv`, `tmod`, `checkedDiv`) alongside Euclidean (`divEuclid`, `remEuclid`) and ceiling (`divCeil`, `nextMultipleOfM`) operations.
  - Infinite-width two's-complement bitwise operations (`bitNot`, `bitAnd`, `bitOr`, `bitXor`) and shifts (`shlM`, `shrM` via `Int.fdiv`), plus `bringInBounds` and `inBounds`.
- **`Size` & `Align`** ([Primitives.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Primitives.lean#L159-L259)): Encoded with **intrinsic structural invariants** and zero proof fields:
  - `structure Size where raw : Nat` guarantees non-negativity structurally while exposing `Int`-typed `bytes`/`bits` APIs.
  - `structure Align where log2 : Nat` guarantees `bytes = 2 ^ log2` is always a positive power of two without carrying a proposition inside AST types.
- **`Endianness`** ([Primitives.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Primitives.lean#L286-L317)): Little- and big-endian two's-complement and unsigned byte encoding/decoding.

### 2.3 Proof-Free Canonical Collections ([Collections.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Collections.lean))
- **`SpecList T := List T`**: Defined as a transparent `abbrev` so Lean 4.35's kernel accepts `SpecList` inside nested inductives (`Ty`, `Value`, `ValueExpr`, `Node`). Provides `Int`-indexed `get?` (pure), `getM`, `indexAtM`, `mutateAtM`, `setM`, `subsliceWithLengthM`, `writeSubsliceAtIndexM`, `sortByKey`, and left-to-right stateful `mapStateM`.
- **`SpecMap K V` & `SpecSet K`**: Sorted association list (`entries : List (K × V)`) and sorted deduplicated list (`elements : List K`) maintained canonically via `[Ord K]`. Avoiding proof fields inside `SpecMap` allows `SpecMap Int Variant` and `SpecMap (Int × Int) Discriminator` to appear inside nested inductives.
- **Termination Lemmas** ([Collections.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Collections.lean#L185-L212)): `list_find?_sizeOf_lt`, `SpecMap.entries_sizeOf_lt`, and `SpecMap.get_sizeOf_lt` connect `SpecMap` lookups directly to Lean's `sizeOf` measure for well-founded recursion proofs.

### 2.4 Wire-Compatible JSON Codecs ([Json.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Json.lean))
Implements `FromJson` and `ToJson` matching `libspecr`'s `serde` serialization format:
- `UInt8` (`0..255`) and `UInt32` (`0..2^32-1`) range-checked integer codecs (missing from Lean 4.35 core).
- `Name` serialized transparently as a bare JSON number; `Size` and `Align` serialized as byte counts (validating non-negativity and power-of-two invariants on `fromJson?`).
- `SpecMap` serialized as `[[k, v], ...]`, sorting entries canonically on load and rejecting duplicate keys via `SpecMap.fromListChecked?`.

---

## 3. Layer 2: Monad Stack & Pluggable Memory Subsystem

### 3.1 Stratified Monad Stack ([Prelude/Main.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Prelude/Main.lean), [WellFormed.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/WellFormed.lean))
Every specification function is typed at the most precise effect level it requires:

| Type Alias | Definition | Semantics |
|---|---|---|
| Pure `α` | `α` | Total, panic-free helpers usable inside `pick`/`predict` predicates (including `IntType.align?`, `IntType.withOverflow?`, `Ty.layout?`) |
| `WfM α` | `Except String α` | Pure, panic-free static well-formedness checking (`Program.checkWf`, `Function.checkWf`, `Ty.checkWf`), inducing `Decidable` `Prop` predicates (`Program.Wf`, `Function.Wf`, `Ty.Wf`) |
| `PanicM α` | `ITree PanicSig α` | Deterministic computations that only panic on spec invariant violations |
| `OptionM E α` | `OptionT (ITree E) α` | Fallible decoding/lookup (`None` = invalid representation, distinct from spec panic) |
| `ResultPanicM α` | `ExceptT TerminationInfo (ITree PanicSig) α` | Deterministic machine transitions that may halt with `TerminationInfo` (`Ub`, `IllFormed`, `MemoryLeak`, etc.) |
| `NdResultM Prov α` | `ExceptT TerminationInfo (SpecTree Prov) α` | Full nondeterministic transitions supporting `pick`, `predict`, `write`, `panic`, and `TerminationInfo` |
| `ThreadStepM M α` | `ExceptT TerminationInfo (ITree (MiniRustSig inst.Provenance ⊕ₑ ConcSig M)) α` | Single-threaded `ThreadExec.step` transitions emitting algebraic `ConcSig M` events for `spawn`, `join`, `lockCreate`/`Acquire`/`Release`, and `finishBottomFrame` |

Because `TerminationInfo` lives in `ExceptT` rather than `ITree.vis`, spec functions like `Machine.checkPtr` and `Machine.typedStore` can inspect whether a subcomputation threw UB using `ResultPanicM.isOk` ([Main.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Prelude/Main.lean#L48-L59)).

### 3.2 `Memory` Interface & Concrete Memory Models
1. **`class Memory (M : Type)`** ([Interface.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/Interface.lean)): Abstracts over target `T`, `Provenance`, per-call-frame `FrameExtra`, initialization `Params`, `allocate`, `deallocate`, `store`, `load`, `dereferenceable`, `retag_ptr`, `new_call`, `end_call`, and `leak_check`. Associated typeclasses (`Target T`, `DecidableEq Provenance`, `Ord Provenance`, `Repr Provenance`, `Inhabited Params`) are marked `@[instance_reducible, instance]`.
2. **`IntPtrCast Prov`** ([IntPtrCast.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/IntPtrCast.lean)): Tracks the `SpecSet Prov` of provenances exposed by `PointerExposeProvenance` and resolves `PointerWithExposedProvenance` (`int2ptr`) via angelic `predictOptProv`.
3. **`BasicMemory T ProvExtra AllocExtra` & `BasicMem T`** ([Basic.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/Basic.lean)):
   - Stores a list of `Allocation`s (`data : List (AbstractByte (AllocId × ProvExtra))`, `addr`, `align`, `kind`, `live`, `extra : AllocExtra`).
   - `allocate` uses demonic `pickInt` over `[1, 2^ptrBits)` with step `align.bytes` to pick a strictly positive, aligned, in-bounds address disjoint from all live allocations (including same-address zero-sized overlap checks).
   - Parameterized `handle_extra` hooks in `deallocate`, `store`, and `load` allow aliasing models like Tree Borrows to reuse all base bounds, alignment, liveness, and `leakCheck` logic directly.
4. **`ConcurrentMemory M`** ([Concurrent.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/Concurrent.lean)): Wraps any `Memory M` with **split-step SC-DRF data race semantics** ($\lambda\text{Rust}$ / Simuliris style). Tracks currently in-flight non-atomic accesses in `active_accesses : SpecList (AccessId × Access)` with monotonic `next_access_id : AccessId`:
   - `beginNaStore` / `beginNaLoad` perform the underlying memory access first (so bounds/alignment/liveness errors take precedence and `alloc_id` is always well-defined), skip zero-sized accesses (`len.isZero`, avoiding upstream's `zst_race` false positive), check `Access.races` against all currently active accesses (throwing `UB: Data race` on any overlapping write/read or write/write conflict), and return an `AccessId` token removed by `endAccess` after a scheduler yield.
   - `atomicStore` / `atomicLoad` / `atomicRmw` execute in a single atomic step (no yield), checking against conflicting in-flight non-atomic accesses (e.g., failing CAS reads only, so it does not race with concurrent non-atomic reads, while succeeding CAS writes and races with active non-atomic reads/writes).
   - `deallocate` also rejects freeing an allocation that still has an in-flight non-atomic access (`UB: Data race`).
5. **`TreeBorrowsMemory T`** ([TreeBorrows.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/TreeBorrows.lean)):
   - Instantiates `BasicMemory T Path TreeBorrowsAllocationExtra` where `TreeBorrowsProvenance := AllocId × Path` (`Path := List ChildId`).
   - Implements both unprotected (`Cell`, `Reserved`, `ReservedIm`, `Unique`, `Frozen`, `Disabled`) and protected (`Cell`, `Reserved(had_local_read, had_foreign_read)`, `Unique`, `Frozen(had_local_read)`, `Disabled`) per-byte state machines ([TreeBorrows.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/TreeBorrows.lean#L35-L191)).
   - Models each allocation's borrow tree via `inductive Node | mk (children : List Node) (permissions : List Permission) («protected» : Protected)` with structural mutual traversals for `Node.access`, `Node.accessNode`, `Node.addNode`, `Node.releaseProtector`, and `Node.containsStrongProtectorPreventingDeallocation`.
   - Implements `UnsafeCellStrategy.freezeMask` and `ReborrowSettings.new` (handling `&T`, `&mut T`, `Box<T>` weak protectors vs. function-entry strong protectors, `!Unpin` mutable-ref/Box bypass, `UnsafeCell` interior mutability, and `--minirust-tree-borrows-implicit-writes`).

---

## 4. Layer 3: AST, Representation, Well-Formedness, & Small-Step Machine

- **Types, Values, & Syntax** ([Types.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Types.lean), [Values.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Values.lean), [Syntax.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Syntax.lean)):
  - Full MiniRust type system (`Int`, `Bool`, `Ptr`, `PatternedPrim` niches/non-null pointers, `Tuple` with optional unsized tail and packed alignment, `Array`, `Slice`, `Union`, `Enum` with `Variant` taggers and `Discriminator` decision trees, `TraitObject`), with both `PanicM` layout helpers (`IntType.align`, `IntType.withOverflow`, `Ty.layout`) for machine execution and pure `Option`-returning counterparts (`IntType.align?`, `IntType.withOverflow?`, `Ty.layout?`) for static validation.
  - Kernel-transparent structural `BEq` instances (`Discriminator.beq`, `Ty.beq`, `Value.beq`, `ValueExpr.beq`, `PlaceExpr.beq`) so equality checks inside operational semantics (`ret_ty != unitTy`, WF type equality) reduce cleanly in kernel proofs.
- **Byte Representation Relation** ([Representation.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Representation.lean)):
  - Total mutual `Ty.encode` and `Ty.decode` converting between mathematical `Value Prov` and `List (AbstractByte Prov)`, preserving per-byte pointer `ProvenanceFrag` positions (`0..7` on `X86_64`), niche validity on `PatternedPrim`, union byte chunks, and enum taggers/discriminators.
- **Pure Static Well-Formedness Checker & `Decidable` Predicates** ([WellFormed.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/WellFormed.lean)):
  - Completely pure (`WfM := Except String`, zero `ITree`/`PanicM` and structural recursion across `Ty.checkWf`), validating target size limits, alignment multiples, non-overlapping tuple/union layouts, enum variant sizes and non-overlapping `Discriminator` branch intervals, trait/vtable method tables, local declarations, expression/statement typing (including checking inner types prior to `Ty.layout?` and checking operator type payloads on `CastOp.IntToInt`, `CastOp.Transmute`, and `BinOp.ConstructWidePointer`), and basic-block CFG/unwind rules (`Regular`, `Cleanup`, `Catch`, `Terminate`).
  - Exposes `Prop` predicates `Ty.Wf`, `Function.Wf`, and `Program.Wf` ([WellFormed.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/WellFormed.lean#L694-L712)) with `Decidable` instances that evaluate directly via kernel `decide` (no `native_decide`).
- **Abstract Machine & Split-Step ITree Semantics** ([MachineState.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/MachineState.lean), `Lang/Step/*`, [LangStep.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/LangStep.lean), [Machine.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Machine.lean)):
  - `Machine.new` matches on pure `prog.checkWf inst.T` (turning `.error msg` into `throwIllFormed msg`), allocates globals (resolving cross-global relocations), zero-sized function and vtable allocations, and spawns thread `0` on `prog.start` with `pending := [none]`.
  - `Machine.step` executes directly over the 3-layer algebraic ITree semantics (`GlobalEnv M`, `SharedMem M`, `SchedulerPool M`):
    - `Thread.stepLang` emits `LangSig M` (`MiniRustSig ⊕ₑ MemCastSig ⊕ₑ ConcSig`), including combined `MemReq.atomicRmw` for `AtomicCompareExchange` and `AtomicFetchAndOp`.
    - `expandNonAtomic` translates every non-atomic `.store`/`.storeUnwrap`/`.load` into `beginNa* → .yield → endAccess` in `RaceLangSig M`, leaving `.Atomic` accesses and `.atomicRmw` unsplit.
    - `stepUntilYield` runs the active thread's `PendingStep M` (resuming `pending[active]` if mid-access, or starting `expandNonAtomic (thread.stepLang env).run`) until either `.yield` (suspending the continuation in `pending[active]`) or normal step completion (committing `thread'` and clearing `pending[active]`).

---

## 5. Layer 4: Seeded Interpreter (`Run.lean`) & `minirun-lean` CLI (`MiniRun.lean`)

In [Run.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Run.lean), `interpSpecTree` (pure) and `interpSpecTreeIO` (streaming IO) execute `SpecTree Prov` step-by-step using Lean's pure `StdGen` PRNG:
- **Demonic `pick .int distrOpt pred` (`samplePickInt`)**:
  1. Draws up to `64` uniform samples from `IntDistribution.sample` (respecting `start`, `end`, and alignment `divisor`), checking `pred` via dependent `checkCandidate` (`Option { x // pred x = true }`).
  2. If all `64` miss and the distribution domain has `≤ 1024` strides (e.g., thread scheduling or small bounded ranges), enumerates all valid candidates and picks uniformly among them (failing immediately if none satisfy `pred`).
  3. Otherwise tries `192` more random draws (for sparse `[1, 2^64)` address spaces).
- **Angelic `predict .optProv pred` (`choosePredictOptProv`)**: Scans `m.intptrcast.exposed.elements` first (`some p`) and falls back to `none`, matching `int2ptr` semantics on exposed provenances.
- **`minirun-lean`** ([MiniRun.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRun.lean)): Supports `--seed=<N>`, `--runs=<N>` (running seeds `seed .. seed + runs - 1`, suppressing duplicate stdout on runs `> 0` and printing `(seed k)` on failure), `--max-steps=<N>`, `--minirust-tree-borrows` (alias `--tree-borrows`), and `--minirust-tree-borrows-implicit-writes`, returning exit `0` on `MachineStop`, `101` on `Ub`/`Abort`/`Deadlock`/`MemoryLeak`/`IllFormed`/CLI fatal error, and `102` on internal spec panic, stuck pick, or fuel exhaustion.

---

## 6. Four-Tier Testing & Verification Architecture

### Tier 1: Compile-Time `#guard` Unit Tests
Evaluated by the Lean compiler during every `lake build`:
- **Primitives & Collections**: Euclidean vs. truncating division/remainder, `nextMultipleOf`, negative two's-complement bitwise ops (`bitAnd`, `bitOr`, `bitXor`, `shrNat`), `Size.alignTo`, `Align.fromBytes`, little/big-endian signed & unsigned integer encoding/decoding ([Primitives.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Primitives.lean#L319-L375)), `ITree` `runPanic` assertions ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L240-L250)), and `SpecMap` canonical key ordering + duplicate-key rejection ([Collections.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Collections.lean#L255-L260)).
- **Type Layout & Value Round-Trips**: `Ty.layout` and `Ty.layout?` on `()`, `i32`, `[i32; 3]`, and ill-formed/unsized/negative-count types ([Types.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Types.lean#L264-L280)), plus `Ty.encode` → `Ty.decode` round-trip guards for `Bool`, negative `i32`, raw `Pointer` with per-byte `ProvenanceFrag` reconstruction, and heterogeneous `(i32, bool)` tuples ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L7-L27)).
- **Tree Borrows, Pure Runner, & Malformed-WF Regression Guards**: Unprotected/protected permission transitions (`ReservedIm.foreignWrite`, `Unique.foreignRead`, `Frozen.localWrite` UB, protected `Frozen`/`Unique` `foreignWrite` UB), `cellsToFreezeMask` on interior `UnsafeCell`, end-to-end borrow tree `addNode` → `access` → `containsStrongProtectorPreventingDeallocation` → `unprotect` → `releaseProtector` lifecycle, `runBasicProgramPure` / `runTreeBorrowsProgramPure` execution, and malformed-program `checkWf` / `decide (prog.Wf X86_64)` regression tests covering size-`3` `IntType` locals, `CastOp.IntToInt`, `CastOp.Transmute`, unknown-trait `BinOp.ConstructWidePointer`, and negative-field `ValueExpr.Union` without panicking ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L58-L59), [Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L163-L203), [Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L378-L381), [Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L774-L853)).

### Tier 2: JSON Deserialization, Round-Trip, Layout, & WF Harness (`parse-json-test`)
Implemented in [ParseJsonTest.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/ParseJsonTest.lean), `parse-json-test` runs a five-stage validation pipeline on every JSON program dumped by Rust's `minimize --minimize-dump=json`:

```mermaid
flowchart LR
    A["minimize JSON text"] --> B["1. Lean.Json.parse"]
    B --> C["2. fromJson? Program"]
    C --> D["3. toJson prog -> fromJson? prog2 & prog == prog2"]
    D --> E["4. checkLayouts (layout == layout? on X86_64)"]
    E --> F["5. prog.checkWf X86_64 == .ok ()"]
```

1. **Raw JSON Parsing (`Json.parse`)**: Parses arbitrary JSON emitted by `serde_json` from `minimize`.
2. **Typed Deserialization (`fromJson? (α := Program)`)**: Validates every invariant encoded in `Specr/Json.lean` and `Syntax.lean`: `UInt8`/`UInt32` integer bounds, non-negative `Size`, power-of-two `Align`, duplicate-free `SpecMap` entries sorted into canonical key order, and custom tagged-enum decoding for mutual `ValueExpr`/`PlaceExpr` nodes.
3. **AST Round-Trip Equality (`toJson prog` → `fromJson?` → `prog == prog2`)**: Serializes `prog` back to `Lean.Json`, deserializes it a second time into `prog2 : Program`, and checks `prog == prog2` using the total structural `BEq` instances across `Program`, `Function`, `BasicBlock`, `Statement`, `Terminator`, `ValueExpr`, `PlaceExpr`, `Ty`, `Variant`, and `Discriminator`. Checking `prog == prog2` (rather than raw string equality against `minimize`'s output) properly accounts for `serde_json` emitting Rust `Map`/`BTreeMap` or `Int` formatting differences while guaranteeing that Lean's `ToJson` and `FromJson` form an exact lossless retraction on canonical `Program` ASTs.
4. **Local Layout Sweep (`checkLayouts`)**: Computes both `ty.layout X86_64` (via `runPanic`) and pure `ty.layout? X86_64` on every local variable across every function in `prog`, verifying zero layout panics and exact agreement (`lay == lay?`).
5. **Pure Static Well-Formedness (`prog.checkWf X86_64`)**: Evaluates the pure `Program.checkWf : Except String Unit` checker directly and verifies `.ok ()`.

### Tier 3: Differential Execution Across All `144` `minimize` Suite Variants
Tested against the entire upstream `minirust/tooling/minimize/tests/{pass,ub,panic}` suite (recursively expanding `//@ revisions:` and forwarding `//@ compile-flags:` such as `--minirust-tree-borrows` and `--minirust-tree-borrows-implicit-writes`):
- **`144 / 144` JSON Round-Trip & WF**: Every variant passes `parse-json-test` (`wf=ok`, `layout == layout?`, & `prog == prog2`).
- **`144 / 144` `minirun-lean` Golden Execution**:
  - **`81 / 81` `pass` tests**: Exit `0` with exact `.stdout`/`.stderr` match.
  - **`57 / 57` `ub` tests**: Exit `101` with exact fatal UB diagnostic match (`fatal error: UB: ...`, `program leaked memory`, `program dead-locked`, etc.).
  - **`6 / 6` `panic` tests**: Exit `101` exercising unwinding (`StartUnwind`, `StopUnwind`, `ResumeUnwind`, `GetUnwindPayload`) and abort paths.
  - **`52 / 52` Tree Borrows variants**: Including 2-phase borrows, interior mutability (`UnsafeCell`), `Box`/reference strong & weak protectors, `!Unpin`, and `--minirust-tree-borrows-implicit-writes` revisions (`with` / `without`).
- **Multi-Seed & CLI Edge Cases**: Verified `--runs=5` across concurrent (`spawn`, `atomic`, `locks`, `casts`) and Tree Borrows (`tree_borrows`, `spurious_read`) pass suites, seeds `0..4` on protector spurious-write UB revisions, and exit-`101` fatal errors on invalid CLI flag combinations.

### Tier 4: Kernel-Checked Theorems & Coinductive `SafeProgram` Proofs ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean))
Verified in Lean's kernel using only standard axioms (`[propext, Classical.choice, Quot.sound]`):
- **Decidable Whole-Program Well-Formedness Theorems**:
  - `minimalExitProg_wf` ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L70-L71)) & `printAndExitProg_wf` ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L386-L387)): Kernel-checked `minimalExitProg.Wf X86_64` and `printAndExitProg.Wf X86_64` discharged directly via `decide` (zero `native_decide`).
- **Tree Borrows State-Machine Theorems** ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L204-L253)):
  - `PermissionProt.preventsDeallocation_iff_foreignWrite_ub` & `PermissionUnprot.preventsDeallocation_iff_foreignWrite_ub`: Exact equivalence between `preventsDeallocation = true` and `foreignWrite` throwing UB.
  - `PermissionProt.unprotect_matches_no` & `PermissionProt.unprotect_access_some_iff`: Structural invariants of protector release (`unprotect` always yields an `.Unprot` state matching `Protected.No`, and emits an implicit protector-end access iff `preventsDeallocation = true`).
- **Whole-Program Coinductive Safety Theorems**:
  - `minimalExitProg_safe` ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L319-L334)): Proves `Machine.SafeProgram (BasicMem X86_64) minimalExitProg ()` across **all** demonic `pickInt` choices of function-pointer address, return-slot stack address, and thread scheduler index (plus `minimalExitProg_safe_modLeak` at [Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L861-L872)).
  - `minimalExitProg_safe_treeBorrows` ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L486-L501)): Proves the same universal safety guarantee over `TreeBorrowsMemory X86_64` for arbitrary `params : TreeBorrowsParams`.
  - `printAndExitProg_safe_treeBorrows` ([Tests.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Tests.lean#L770-L785)): Proves universal safety of a multi-block `Program` on `TreeBorrowsMemory X86_64` under split-step `Machine.step`.
- **Upstream `Iris-Lean` (`v4.35.0`, `IProp GF`) Program Logic, Split-Step SC-DRF Soundness, Multi-Threaded Concurrency, Output Tokens, & Runner Soundness** (`MiniRust/Iris/*` + `MiniRust/RunSoundness.lean`, `36,661` lines, `1,167` proved theorems, `0` `sorry`s):
  - [ITreeWP.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ITreeWP.lean): `OutputPreG` / `OutputGS` (2-key `GhostMapG` over `DynWrite` giving per-stream `output_is st s` and authoritative `output_interp out err`), `iHandler E GF`, `base_iHandler` (with atomic `|={⊤,∅}=> ∃ s, output_is st s ∗ (output_is st (s ++ text) ={∅,⊤}=∗ Φ ())` on `.write`), `iwp_itree` with `|={⊤}=>` `fupd`, guarded `iwp_steps` via `Iris.bi_greatest_fixpoint` with `|={⊤,∅}=> ▷ |={∅,⊤}=>`, finite-branching König pigeonhole bridge (`safeStepsIO_of_safeStepsION`), and step-indexed I/O adequacy (`iwp_steps_io_adequacy`, `iwp_steps_io_adequacy_inv`, `iwp_run_io_adequacy`, plus `SafeSteps` corollaries).
  - [ConcLogic.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ConcLogic.lean): `SeqLockPreG` / `SeqLockGS` over `Iris.GhostMapG` + `TokenG`, impredicative lock invariants `is_lock N γ lid R := inv N (lock_inv γ lid R)`, generalized `TermPost` across `seqNoLockConc_handler_sound`, `seqConc_handler_sound`, `iwp_thread_steps`, `iwp_thread_steps_fold`, `TermOkModLeakAndDeadlock{Pred,Post}`, and split-step `seq{NoLock,}{Conc}_step_iwp_bridge` (handling pending continuations across yields).
  - [BasicMemHeap.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/BasicMemHeap.lean) & [BasicMemLogic.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/BasicMemLogic.lean): `BasicMemPreG` / `BasicMemGS` over `Iris.GhostMapG` with fractional `DFrac` `byte_pts` / `alloc_slice_pts`, persistent `alloc_info` & `is_exposed`, fractional liveness `alloc_alive id kind size dq`, and in-flight non-atomic access ticket ghost state (`access_ticket tok e`, parking `alloc_slice_pts` inside `basicMemInterp` across `beginNa* → yield → endAccess` so `byte_pts` exclusivity rules out all data races while preventing invariants from being opened around non-atomic accesses). Proves `basicMem_handler_sound` (13 `MemCastSig` ops including invariant-opening `.Atomic` load/store and `.atomicRmw`), `raceMem_handler_sound` (`beginNaStore`/`Unwrap`, `beginNaLoad`, `endAccess`), and `iwp_expandNonAtomic` (lifting any `lang_iHandler` WP to `raceLang_iHandler` over `expandNonAtomic t`, keeping all `LangWP`/`ConcLangWP` rules unchanged).
  - [StepLemmas.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/StepLemmas.lean), [LangWP.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/LangWP.lean), & [ConcLangWP.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ConcLangWP.lean): Unconditional `Machine.{new,step}_basicMem_finitelyBranching`, pure `val_valid_checkValue`, point-in-time `iwp_checkPtrDerefLang_alive` / `iwp_checkValueDerefLang_of_noSafePtrs`, framed `alloc_alive` dereferenceability side conditions, `output_is`-tracking `iwp_evalIntrinsic_print{Stdout,Stderr}`, full statement/terminator/intrinsic WP rules, and concurrency-generic intrinsic/return WP rules (`iwp_evalIntrinsic_{lockCreate,lockAcquire,lockRelease,join,spawn}`, `iwp_createFrameLang_spawn`, `iwp_teardownLocalsLang_two`, and `iwp_evalTerminator_return_bottom_unit`).
  - [MachineInit.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/MachineInit.lean), [Adequacy.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/Adequacy.lean), & [ProgramLogic.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ProgramLogic.lean): Concurrency-agnostic `iwp_machine_new` (decidable `Program.InitOk`, `MachineNewPost`, and `prog_init_resources`), unified `MiniRustFullGF` (slots 0–11 including `ticketsG`), closed user-facing sequential adequacy wrappers (`minirust_iris_verify_{,locks_}{,io_}step`), and verified showcases (`heapAndStackShowcaseProg_iris_safe_{modLeak,step}` and `langWpShowcaseProg_iris_safe_{modLeak,step}`).
  - [ParConcGhost.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ParConcGhost.lean), [ParConc.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ParConc.lean), & [ParAdequacy.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ParAdequacy.lean): Full multi-threaded Iris concurrency layer supporting mid-step suspended `pending[tid]` continuations (`par_pending_wp` / `par_thread_steps`), `ThreadStatusPreG`/`GS`, `ParLockPreG`/`GS`, `parConc_iHandler`, `parConc_handler_sound`, `parConc_step_iwp_bridge`, `join_inv`/`join_handle`/`finish_oblig`, unified `MiniRustParGF` (slots 0–17 including `ticketsG`), and closed user-facing `minirust_iris_par_verify_{,io_}step`.
  - [RunSoundness.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/RunSoundness.lean), [HelloWorld.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/HelloWorld.lean), [HelloWorldExec.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/HelloWorldExec.lean), [ParShowcase.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/ParShowcase.lean), & [RaceShowcase.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Iris/RaceShowcase.lean): Partial-correctness I/O execution soundness across all PRNG `seed`s and `maxSteps` (`PendingListNoInt2Ptr`, `stepUntilYield_noPredExcept`, `noPredExcept_machine_step`), generic atomic intrinsic WP rules (`iwp_evalIntrinsic_{atomicStore,atomicLoad,atomicCompareExchange}` opening an Iris invariant once across `MemReq.atomicRmw`), 9 runtime data-race & benign concurrency `#guard` tests (catching `UB: Data race` on NA-Write/NA-Write, NA-Write/NA-Read, NA-Write/Atomic-Read, NA-Read/Atomic-Write, and NA-Read/Deallocate while passing ZST writes, concurrent NA/Atomic reads, and failing CAS vs NA-Read), and verified end-to-end showcases `helloWorldProg`, `parShowcaseProg`, and `casMpProg` (worker non-atomic payload write + `AtomicStore` release, main Löb-inductive `AtomicCompareExchange` spin-loop extracting non-atomic `place_pts`, printing `"42\n"`, proving `casMpProg_wf`, `casMpProg_itree_safe_io`, and `casMpProg_exec_prints_42`).
