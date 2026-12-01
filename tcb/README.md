# `minirust-tcb`: Trusted Computing Base (Specr + MiniRust Operational Specification)

This standalone Lake package contains **strictly the trusted specification (TCB)** of `minirust-lean`, with **zero dependency on `iris-lean`** (or any proof/program-logic libraries).

```bash
cd tcb && lake build
```

## Libraries

1. **`Specr`** (`Specr.lean`, `Specr/*.lean`) — Lean 4 encoding of `libspecr`:
   - `Specr/ITree.lean` — universe-safe `EffectSig`, `ITree`, `PanicSig`, `MiniRustSig`/`SpecTree`, and the coinductive safety predicates `SafeSteps`, `SafeStepsIO`, `SafeRun`.
   - `Specr/Primitives.lean` — unbounded `SpecInt`, `Size`, `Align`, `Endianness`, `IntDistribution`.
   - `Specr/Collections.lean` — proof-free `SpecList`, canonical `SpecMap`/`SpecSet`, `Name`.
   - `Specr/Json.lean` — `libspecr`-compatible `FromJson`/`ToJson` codecs.

2. **`MiniRustSpec`** (`MiniRustSpec.lean`, `MiniRustSpec/**/*.lean`, exporting `namespace MiniRust`) — translated MiniRust operational specification plus formalization refinements:
   - `MiniRustSpec/Prelude/{Main,Target}.lean` — stratified monad stack (`PanicM`, `ResultPanicM`, `NdResultM`, `ThreadStepM`) and target layouts (`X86_64`).
   - `MiniRustSpec/Mem/{Pointer,IntPtrCast,Interface,Basic,Concurrent,TreeBorrows}.lean` — pointer/provenance model, `IntPtrCast`, `Memory` interface, `BasicMemory`/`BasicMem`, split-step SC-DRF `ConcurrentMemory`, and `TreeBorrowsMemory`.
   - `MiniRustSpec/Lang/{Types,Values,Syntax,Representation,EnumWfCheck,WellFormed,MachineState,LangStep,Machine}.lean` and `MiniRustSpec/Lang/Step/{Operators,Expressions,Statements,Locks,Intrinsics,Terminators}.lean` — AST, byte encoding/decoding, pure static well-formedness (`WfM` + `EnumWfCheck`), algebraic `Thread.stepLang` + `expandNonAtomic` + `stepUntilYield`, `Machine.new`, `Machine.step`, and `Machine.SafeProgram` / `Machine.TermOk*`.

## What Lives Outside the TCB (`..`)

Everything building on top of this specification lives in the outer `minirust-lean` package:
- Meta-theory proofs (`MiniRust/Meta/RepresentationLemmas.lean`, `MiniRust/Meta/EnumWf.lean`)
- Iris-Lean program logic, adequacy, and verified showcases (`MiniRust/Iris/*.lean`)
- Seeded executable interpreter & execution soundness (`MiniRust/Run.lean`, `MiniRust/RunSoundness.lean`)
- Unit tests, manual safety proofs, and CLI validators (`MiniRust/Tests.lean`, `MiniRun.lean`, `ParseJsonTest.lean`)
