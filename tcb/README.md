# `minirust-tcb`: Trusted Computing Base (MiniRust Spec + PolyMiniRust + Charon LLBC Importer)

This standalone Lake package contains the **Trusted Computing Base (TCB)** of `minirust-lean`—everything a human auditor must review to trust that a Charon `.llbc` crate faithfully lowers to a well-formed MiniRust `Program` under MiniRust's operational semantics—with **zero dependency on `iris-lean`** (or any proof/program-logic libraries).

```bash
cd tcb && lake build
```

## Libraries

1. **`Specr`** (`Specr.lean`, `Specr/*.lean`) — verbatim Lean 4 encoding of `libspecr`:
   - `Specr/ITree.lean` — universe-safe `EffectSig`, `ITree`, `PanicSig`, `MiniRustSig`/`SpecTree`, `IntDistribution`, and the coinductive safety predicates `SafeSteps`, `SafeStepsIO`, `SafeRun`.
   - `Specr/Primitives.lean` — unbounded `SpecInt`, `Size`, `Align`, `Endianness`.
   - `Specr/Collections.lean` — proof-free `SpecList`, canonical `SpecMap`/`SpecSet`, `Name`.
   - `Specr/Json.lean` — `libspecr`-compatible `FromJson`/`ToJson` codecs.

2. **`MiniRustSpec`** (`MiniRustSpec.lean`, `MiniRustSpec/**/*.lean`, exporting `namespace MiniRust`) — verbatim Lean 4 transcription of upstream MiniRust operational semantics:
   - `MiniRustSpec/Prelude/{Main,Target}.lean` — stratified monad stack (`PanicM`, `ResultPanicM`, `NdResultM`, `ThreadStepM`) and target layout (`X86_64`).
   - `MiniRustSpec/Mem/{Pointer,IntPtrCast,Interface,Basic,Concurrent,TreeBorrows}.lean` — pointer/provenance model, `IntPtrCast`, `Memory` interface, `BasicMemory`/`BasicMem`, split-step SC-DRF `ConcurrentMemory`, and `TreeBorrowsMemory`.
   - `MiniRustSpec/Lang/{Types,Values,Syntax,Representation,EnumWfCheck,WellFormed,MachineState,StepHelpers,LangStep,Machine}.lean` — AST, byte encoding/decoding, pure static well-formedness (`WfM` + `EnumWfCheck`), pure step helpers, algebraic `Thread.stepLang` + `expandNonAtomic` + `stepUntilYield`, `Machine.new`, `Machine.step`, and `Machine.SafeProgram` / `Machine.TermOk*`.

3. **`PolyMiniRust`** (`PolyMiniRust.lean`, `PolyMiniRust/*.lean`, exporting `namespace MiniRust.Poly`) — layout-polymorphic MiniRust IR and monomorphizer (zero non-upstream theorems):
   - `PolyMiniRust/Syntax.lean` — polymorphic IR (`PolyBundle`, `PolyTyDef`, `PolyFunction`, `ReprOptions`, `LayoutOracle`, `OracleEntry`).
   - `PolyMiniRust/HasRepr.lean` — relational Rust representation specifications (`AdtHasRepr` covering `#[repr(Rust)]`, `#[repr(C)]`, `#[repr(transparent)]`, `#[repr(Int)]`, and `#[repr(simd)]` structs approximated as `#[repr(Rust)]` per `TCB_ASSUMPTIONS.md` §2.13, plus `OracleNoConflicts`, `OracleValid`, `LayoutCompatible`, `MType.HasRepr`) and computable checkers (`checkBundleOracle`, `verifyFixedOracle`; soundness proofs live outside `tcb/` in `Proofs/PolyMiniRust/Proofs.lean`).
   - `PolyMiniRust/Monomorphize.lean` — target-dependent monomorphizer (`monomorphize?`, `monomorphizeWithWarnings?`, `monomorphizeWithOracle?`) lowering a `PolyBundle` + `LayoutOracle` into a `MiniRust.Program` *(audited in the TCB until end-to-end `Proofs/LLBC/Poly/MonoBundleSound` closes)*.

4. **`LLBC`** (`LLBC.lean`, `LLBC/Syntax.lean`, `LLBC/Import/*.lean`, exporting `namespace MiniRust.LLBC` & `LLBC.ImportMeta`) — Charon LLBC AST and importer:
   - `LLBC/Syntax.lean` — pure Lean 4 representation of Charon's polymorphic structured LLBC AST (**zero** `MiniRustSpec` or `PolyMiniRust` imports).
   - `LLBC/Import/Json.lean` — direct `.llbc` JSON deserializer handling Charon's `SerDedup` interning (depends **only** on `Lean.Data.Json` and `LLBC.Syntax`).
   - `LLBC/Import/Destructure.lean` — structured LLBC (`Loop`, `Switch`, `Break`, `Continue`) → flat polymorphic CFG (`CfgBody`).
   - `LLBC/Import/Oracle.lean` — extracts a concrete `rustc` `LayoutOracle` (layouts, niches, `UnsafeCell` intervals, RFC 3467 `Freeze`/`Unpin`/`UnsafeUnpin` marker traits) from Charon's `TypeDecl` layouts.
   - `LLBC/Import/Lower.lean` — lowers `LLBC.Crate` into a `PolyBundle` (`lowerCrateToPoly`, `importLlbcStrict?`; Tree Borrows retags, intrinsics, ABI/attribute/target-feature checks, statics, vtables, drops).
   - `LLBC/Import/Meta.lean` — elaboration-time `import_llbc "<path>.llbc" as <prefix>` macro (with optional `(allowHarnessIntrinsics := true)` defaulting strictly to `false` and logged via `Lean.logInfo`, `(compile := true/false)` defaulting to `effBundle.functions.size <= 500`, and `(quietWarnings := true/false)` defaulting to `false` while `atomic:*` notes log via `Lean.logInfo` and remaining `importWarnings`/`MonoState.warnings` log via `Lean.logWarning`) bridging an `.llbc` artifact on disk into Lean kernel definitions (`Crate`, `PolyBundle`, `Program`) using strictly TCB `rustc`-layout verification (zero fallback layout synthesis).

## TCB Documentation & Audit Trail

- `TCB_ASSUMPTIONS.md` — exact trust boundaries, explicit modeling assumptions outside upstream `specr` MiniRust, known unmodified upstream `MiniRustSpec/` limitations, and fail-closed out-of-scope rejections.
- `TCB_REVIEW_LOG.md` — multi-round adversarial review log and verification record.

## What Lives Outside the TCB (`..`)

Everything outside `tcb/` in the outer `minirust-lean` package consists of untrusted, kernel-checked proofs, certified fallback layout tooling, corpus-audit helpers, verified runtime helpers, and CLI drivers:
- **`Tools/`** — non-TCB certified tooling: `Tools/LayoutCompute.lean` (3-tier fallback layout solver `completeOracleEntries?`, `completeBundleOracle?`, `monomorphize3Tier?`, `importLlbc?`, `monomorphizeLlbc?`, whose every synthesized oracle entry is checked by `tcb/PolyMiniRust/HasRepr.lean`) and `Tools/CorpusAudit.lean` (`--stats` corpus-audit helpers `buildConcreteOracleAudit`, `auditMonoRoots`, `auditLlbcCrate`).
- **`Proofs/PolyMiniRust/Proofs.lean`** — kernel-checked soundness theorems for `PolyMiniRust` (`checkAdtHasRepr_sound`, `checkNoConflictingOracleEntries_sound`, `OracleNoConflicts.lookup_eq_of_mem`, `checkBundleOracle_sound`, `verifyFixedOracle_sound`, `reprCFields_length`, `monomorphize?_sound`).
- **`Proofs/MiniRust/`** — MiniRust meta-theory proofs (`Meta/*`), Iris-Lean MiniRust program logic, adequacy, and showcases (`Iris/*`), fast/executable interpreter & soundness proof (`FastMem.lean`, `Run.lean`, `RunSoundness.lean`), and unit tests (`Tests.lean`).
- **`Proofs/LLBC/`** — instantiation-parametric LLBC Iris program logic, monomorphization soundness (`Poly/*`), structured CFG bridge (`StructLowering.lean`, `StructBridge.lean`), adequacy (`Adequacy.lean`), and verified Rust showcases (`Showcases/*`, `Tests/*`).
- **Top-level CLI drivers** — `LlbcJsonTest.lean` (`llbc-json-test`), `MiniRun.lean` (`minirun-lean`), and `ParseJsonTest.lean` (`parse-json-test`).
