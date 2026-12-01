# Translating MiniRust to Interaction Trees in Lean 4: Design Choices, Heuristics, Deviations, & Pain Points

This document records the design decisions, generalizable translation heuristics, forced deviations, and practical pain points uncovered while building `minirust-lean`, specifically aimed at informing the automated MiniRust → Lean 4 translator.

---

## 1. Core Design Choices in the ITree Encoding

### 1.1 Finite Inductive `ITree` + Coinductive `SafeSteps` (Not Coinductive `ITree` with `Tau`)
In classical Coq/Rocq ITree libraries, `itree E R` is a **coinductive** type with `Ret r`, `Tau t`, and `Vis e k` so potentially non-terminating loops can be written directly inside the monad.

**Choice made**: `ITree E R` in [ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L13-L15) is a **finite inductive** datatype (`| ret | vis`, with no `tau`), while potentially infinite whole-program executions are modeled at the top level by a Lean 4.35 `coinductive SafeSteps` predicate ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L217-L239)).

**Why**:
- Auditing all of `minirust/spec/` showed **zero unbounded loops inside `Machine::new` or `Machine::step`** (even local cleanup on `Return`/`ResumeUnwind` iterates over a finite map of locals). Every single small step of MiniRust terminates finitely!
- Making `ITree` inductive gives structural `ITree.bind`, 5-line `LawfulMonad` proofs (`pure_bind` holds definitionally by `rfl`!), standard `do`-notation (`for`, `let mut`, `OptionT`, `ExceptT`, `StateT`) with zero productivity/guardedness obligations, and direct pattern-matching in the executable runner.
- Non-termination only exists in the outer `loop { machine.step()?; }` driver, which `coinductive SafeSteps` captures directly in `Prop` without polluting every helper function with `Tau` nodes.

### 1.2 Universe-Safe `EffectSig` (`Type 0 → Type 0`) & Closed `ChoiceType Prov`
A textbook dependent `vis` constructor:
```lean
-- Trap: forces ITree E into Type 0 → Type 1!
| vis : {X : Type} → E X → (X → ITree E R) → ITree E R
```
quantifies over `X : Type 0`, pushing `ITree E R` into `Type 1`. In Lean 4, a monad `M : Type 0 → Type 1` breaks or requires `ULift` plumbing whenever a `do`-block binds closures (`Offset → PanicM _`), tuples with polymorphic containers, or standard monad transformers expecting `Type u → Type u`.

**Choice made**: Define `structure EffectSig where Req : Type; Resp : Req → Type` ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L6-L15)), keeping both `Req` and `Resp q` in `Type 0` so `ITree E : Type → Type`. Because MiniRust only ever calls `pick` / `predict` on two carrier types (`Int` and `Option Provenance`), reifying those two domains as `inductive ChoiceType (Prov : Type) | int | optProv` ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L75-L88)) keeps the entire semantics strictly in `Type 0`.

> [!TIP]
> **For the automatic translator**: Generating a closed `ChoiceType` enum collecting all concrete types `T` at which `pick<T>` / `predict<T>` is instantiated across the crate is mechanical and completely avoids universe-polymorphism headaches in Lean 4.

### 1.3 Separating `TerminationInfo` (`ExceptT`) from ITree Events (`vis`)
At first glance, it is tempting to put `Ub`, `MachineStop`, `Abort`, `Deadlock`, and `MemoryLeak` into `MiniRustReq` alongside `panic`, `pick`, `predict`, and `write` (with `Empty` response).

**Why that fails in MiniRust**: MiniRust's own specification **catches and inspects** `Result<T, TerminationInfo>`!
- `Machine::check_ptr` calls `self.mem.dereferenceable(ptr.thin_pointer, size).is_ok()` ([MachineState.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/MachineState.lean#L218-L219))—swallowing `TerminationInfo::Ub` from `dereferenceable` to return a `Bool` and throw a *different* UB message (`"Value::Ptr: non-dereferenceable safe pointer"`).
- `Machine::typed_store` calls `self.check_value(val, ty).is_ok()` ([MachineState.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/MachineState.lean#L294-L295)) and asserts `ok` (converting UB into a **spec panic** if a caller passed an unvalidated value!).
- `Machine::new` and `Operators` call `.unwrap()` on `Result<T, TerminationInfo>` ([Machine.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Machine.lean#L38), [Operators.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Step/Operators.lean#L52)).

**Choice made**:
- **True ITree events (`vis`)**: `panic` (`Empty` response—uncatchable spec bug), `write` (`Unit` response—observable stdout/stderr output), `pick` (demonic choice), and `predict` (angelic choice).
- **Monad transformers over `ITree`**: `ExceptT TerminationInfo` for `Result` / `NdResult`, and `OptionT` for fallible `Option` computations (`Ty.decode`).
- Consequence: `ResultM.isOk` ([Main.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Prelude/Main.lean#L48-L51)) and `ResultM.unwrapM` ([Main.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Prelude/Main.lean#L42-L45)) are tiny, compositional monadic combinators that preserve any underlying ITree events while inspecting `Except TerminationInfo α`.

### 1.4 Stratified Effect Signatures: Pure `WfM` ↪ `PanicSig` ↪ `MiniRustSig Prov`
Most runtime helper functions (`IntType.align`, `Ty.layout`, `Ty.encode`, `Ty.decode`, `TreeBorrowsMemory.store`) are deterministic and often independent of `Memory.Provenance`, yet can `panic!` via `unwrap()` / `assert!` / `a[b]`, while static well-formedness checking (`Program.checkWf`, `Function.checkWf`, `Ty.checkWf`) is intended to reject arbitrary malformed ASTs without ever panicking.

**Choice made**:
- **Pure `WfM := Except String` for static well-formedness** ([WellFormed.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/WellFormed.lean#L9-L16), [Types.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Types.lean#L124-L253)): Pairing pure `Option`-returning layout/overflow helpers (`IntType.align?`, `IntType.withOverflow?`, `Ty.layout?`) with structural recursion in `WfM` eliminates `ITree` and `PanicSig` completely from `WellFormed.lean`. As a direct payoff, `Ty.Wf`, `Function.Wf`, and `Program.Wf` ([WellFormed.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/WellFormed.lean#L694-L712)) have kernel `Decidable` instances (`minimalExitProg_wf` and `printAndExitProg_wf` discharge by `decide`, and `checkWf` reduces by `rfl` inside `Machine.new` proofs!).
- **`PanicSig` + `MonadLift` for deterministic runtime helpers**: Isolate runtime spec-bug panics in `PanicSig` (`PanicM`, `OptionM PanicSig`, `ResultPanicM`), and equip `ITree` with `[HasPanic E]` + `MonadLift` instances ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L120-L151)) into `MiniRustSig Prov`. Deterministic runtime subcomputations like `placeStore` reduce to `pure x` in proofs without exposing `MiniRustSig` choice constructors.

### 1.5 Refinement Subtypes in `pick` / `predict` Continuations
`MiniRustResp` defines the response to `.pick dom distr pred` and `.predict dom pred` as the subtype `{ x : dom.Carrier // pred x = true }` ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L107-L111)).
- **In proofs**: Applying `SafeSteps.pick` introduces `⟨x, hx⟩` with `hx : pred x = true` already in context (e.g., proving `tid = 0` in single-thread steps directly from `htid`).
- **In the executable runner**: `samplePickInt` and `choosePredictOptProv` ([Run.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Run.lean#L39-L111)) cannot accidentally feed an invalid candidate to `k` because Lean requires a proof `h : pred v = true`.

---

## 2. General Heuristics vs. Necessary Deviations

### 2.1 General Heuristics (What an Automated Translator Can Apply Mechanically)
1. **Six-level return-type stratification**:
   - Used inside a `pick` / `predict` closure → **Pure `T`** (panic-free).
   - Static AST well-formedness (`check_wf`) → **`WfM T := Except String T`** (pure, panic-free, `Decidable`).
   - Pure Rust signature `-> T` in `spec/` (which may implicitly panic on `assert!`, `unwrap()`, `a[b]`, `0`-division) → **`PanicM T`**.
   - Rust `-> Option<T>` in `spec/` (which may also panic, e.g. `Ty::decode`) → **`OptionM PanicSig T`**, *except* pure collection/primitive/layout getters (`Map::get`, `Size::from_bytes`, `AbstractByte::data`, `Ty.layout?`) which stay pure `Option T`.
   - Rust `-> Result<T, TerminationInfo>` → **`ResultPanicM T`**.
   - Rust `-> NdResult<T, TerminationInfo>` (or functions writing to `stdout`/`stderr`) → **`NdResultM Prov T`**.
2. **Mutable references (`&mut`)**: Desugar `fn foo(&mut self, x: &mut A, y: B) -> M<R>` into `def foo (self : Self) (x : A) (y : B) : M (R × Self × A)` (simplifying `Unit × Self` to `Self`), bound with `let mut` in caller `do`-blocks.
3. **Loops**: Bounded `for x in xs` and `for i in 0..n` translate 1-to-1 to Lean `do`-notation `for` loops over `List` / `[0:n]` threading `let mut` state!
4. **Operators**: Map Rust `/` and `%` on `Int` to `SpecInt.tdiv` and `SpecInt.tmod`; map `&`, `|`, `^`, `!`, `<<`, `>>` on `Int` to `SpecInt.bitAnd`, `bitOr`, `bitXor`, `bitNot`, `shlM`, `shrM`.

### 2.2 Where Deviations from Mechanical Translation Were Required

| Location | Upstream MiniRust / `specr` Idiom | Why Naive Translation Failed | Lean 4 Deviation |
|---|---|---|---|
| `pick` / `predict` predicates ([Basic.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/Basic.lean#L76-L81), [Machine.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Machine.lean#L87-L90)) | Closures passed to `pick` call `align.is_aligned(addr)`, `Int::in_bounds(...)`, `self.threads[id].state == Enabled` | If every `spec/` method returns `PanicM Bool`, the closure has type `Int → PanicM Bool`, which cannot be a pure `Int → Bool` predicate inside `MiniRustReq.pick` | Kept predicate-eligible helpers (`isAligned`, `overlaps`, `SpecInt.inBounds`, `SpecList.get?`, `SpecSet.contains`) pure `Bool` / `Option T` |
| Pure `checkWf` & upstream WF ordering ([WellFormed.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/WellFormed.lean), [Types.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Types.lean#L210-L253)) | `well-formed.md` calls panicking `ty.layout()` *before* `ty.check_wf()` in `Array`, `Slice`, `Function`, and `Cast::Transmute`, omits `check_wf` on `Cast::IntToInt` / `ConstructWidePointer`, and indexes `fields[field]` on negative `Int` | Malformed ASTs (e.g., `IntType` of size `3` or `Union` `field = -1`) trigger spec panics instead of `IllFormed`, and `ResultPanicM` prevents `Decidable` `Program.Wf` | Added pure `Ty.layout?`/`IntType.align?`/`withOverflow?`, typed `WellFormed` in pure `WfM := Except String`, checked `checkWf` before `layout?` and on operator payloads, and exposed `Decidable (Program.Wf T prog)` |
| `Ty::Ptr` in `encode` / `decode` ([Representation.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Representation.lean#L133-L173)) | Constructs `let Some(wide_ty) = ptr_type.as_wide_pair()` (a fresh `Type::Tuple`) and calls `wide_ty.encode(...)` / `wide_ty.decode(...)` | `sizeOf wide_ty > sizeOf (.Ptr ptr_type)`, so well-founded recursion on `sizeOf self` fails! | Extracted non-recursive `encodeWidePtr` / `decodeWidePtr` helpers doing the 2-field tuple encoding/decoding directly |
| `Ty::Tuple::check_wf` ([WellFormed.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/WellFormed.lean#L137-L214)) | Sorts `sized_fields` by offset first (`fields.sort_by_key(...)`), then loops calling `ty.check_wf()` | Sorting erases Lean's syntactic subterm link `ty ∈ sized_fields`, blocking structural recursion | Pre-attached recursive actions before sorting via `attachTupleFieldsWf : List (Offset × Ty) → List (Offset × Ty × WfM Unit)`, then sorted by offset and ran `wfAction` |
| `decode_discriminant` / `encode_discriminant` ([Representation.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Representation.lean#L107-L182)) | Takes `impl FnMut(Offset, Size) -> Result<List<AbstractByte>>`, used both on a pure byte slice (`Ty::decode`) and mutating `&mut Machine` via memory loads (`GetDiscriminant`) | Two call sites live in different monads (`PanicM` vs. `StateT (Machine M) ResultPanicM`) | Made both functions monad-polymorphic (`{m : Type → Type} [Monad m] [MonadLiftT PanicM m]`) and ran `StateT.run` at stateful call sites |
| `LayoutStrategy::compute_size_and_align` & `retag_ptr` ([Syntax.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Lang/Syntax.lean#L386-L402), [Interface.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/MiniRust/Mem/Interface.lean#L24-L28)) | Passes `&Machine` or closure looking up vtables | `Pointer.lean` / `Interface.lean` are imported *before* `MachineState.lean` (no cyclic imports in Lean) | Passed a first-class lookup oracle `ThinPointer Prov → PanicM VTable` (`self.vtableLookup`) |
| `Machine::stdout` / `stderr` ([ITree.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/ITree.lean#L62-L65)) | `Box<dyn std::io::Write>` stored inside `Machine` | Trait objects with interior `IO` cannot live inside a pure mathematical state struct `Machine M` | Replaced handles with `inductive DynWrite | Stdout | Stderr` and emitted `.vis (.write stream text)` events |

---

## 3. Did It Go Smoothly, or Was Significant "Agent Creativity" Needed?

**Short answer**: Once the foundational architecture was right, ~80–85% of the line-by-line operational semantics translated remarkably smoothly and passed all **144** `minimize` test variants cleanly—**but** getting the foundation, kernel totality, and proof ergonomics right required substantial Lean 4-specific engineering ("agent creativity") in five places:

1. **Dodging Lean 4.35 Kernel Restrictions on Nested Inductives**:
   - Lean's kernel compiles nested inductives (`inductive Ty` containing `List (Offset × Ty)` and `SpecMap Int Variant`) by reducing them to mutual inductives.
   - If `SpecMap` were `Std.TreeMap` (which bundles a `WF` proof field mentioning `K` and `V`), or even if `SpecList` were a 1-field `structure SpecList (T : Type)` instead of `abbrev SpecList := List`, Lean 4.35's kernel **rejects the inductive declaration outright**. Designing `SpecList` as an `abbrev` and `SpecMap` as a proof-field-free canonical `List (K × V)` unlocked the entire AST cleanly.
2. **Discovering the Silent `opaque` Trap in `deriving BEq`**:
   - On recursive/mutual inductives (`Discriminator`, `Ty`/`Variant`, `Value`, `ValueExpr`/`PlaceExpr`), Lean 4.35's `deriving BEq` succeeds without warning—but generates `partial` (`opaque` in the kernel!) equality functions!
   - Everything *runs* fine in `minirun-lean` and `parse-json-test` (compiled code evaluates `partial` definitions), right up until a kernel proof (`printAndExitProg_safe_treeBorrows`) hits `if ret_ty != unitTy then throwUb ...` in `evalIntrinsic` and discovers `(unitTy != unitTy) = false` is **unprovable** because `MiniRust.instBEqTy.beq_1` is kernel-opaque! Replacing derived `BEq` on those four recursive AST families with explicit mutual structural `BEq` functions solved this cleanly.
3. **Working Around Lean 4.35's Mutual `deriving FromJson, ToJson` Bug**:
   - While `deriving instance FromJson, ToJson for Ty, Variant` worked, Lean 4.35's deriving handler has an internal field-indexing bug on multi-constructor mutual inductives (`ValueExpr` and `PlaceExpr`). Writing custom private `valueExprToJson`/`placeExprToJson` and `valueExprFromJson?`/`placeExprFromJson?` codecs matched `serde_json`'s externally-tagged wire format on the first run.
4. **Implicit-Instance Transparency in ITree Proofs**:
   - In Lean 4, running bare `dsimp only` across `Machine.step` unfolded `@[instance_reducible]` projections like `Memory.Provenance` inside `MiniRustSig.Req`, producing goals whose `ITree.vis` request types printed identically (`MiniRustReq TreeBorrowsProvenance` vs. `(MiniRustSig TreeBorrowsProvenance).Req`) yet differed in implicit transparency, breaking `rw` and `apply SafeSteps.pick`. Factoring reusable structural step lemmas (`safeSteps_step_single_thread_term` using explicit `change`) made whole-program coinductive proofs clean and modular.
5. **Bridging Demonic `pick` and Angelic `predict` in `minirun-lean`**:
   - Pure random rejection sampling fails on sparse `int2ptr` provenance prediction (`predictOptProv`), while naive enumeration fails on 64-bit address spaces (`[1, 2^64)`). Combining bounded rejection sampling (`64` + `192` trials), exact finite enumeration when the strided range has `≤ 1024` points, and an exposed-provenance candidate oracle (`m.intptrcast.exposed.elements`) handled all `144` single- and multi-seed tests cleanly without heuristics leaking into the formal semantics.

---

## 4. Most Annoying MiniRust Features to Translate (Ranked)

For anyone building or extending the automated Rust/`specr` → Lean 4 translator, these were the hardest pain points in descending order of friction:

### 1. Nested & Mutual Inductives + Total Recursion (`Ty`/`Variant`, `Discriminator`, `Node`)
- **Why it hurt**: MiniRust embeds `Map<Int, Variant>` inside `Ty::Enum`, `Map<(Int, Int), Discriminator>` inside `Discriminator::Branch`, `List<(Offset, Ty)>` inside `Ty::Tuple`/`Union`, and `List<Node>` inside `TreeBorrows::Node`. Every recursive traversal (`Ty.layout`, `Ty.checkWf`, `Ty.encode`, `Ty.decode`, `checkValue`, `retagVal`, `checkAbiCompatibility`, `Node.access`) needed explicit mutual list/entry helper functions and `sizeOf` lemmas (`SpecMap.get_sizeOf_lt`, `list_find?_sizeOf_lt`, lexicographic `termination_by (sizeOf ty, ...)`), plus special handling for synthesized recursion (`asWidePair`) and pre-recursion sorting (`Ty::Tuple::check_wf`).

### 2. Split Mutable Borrows Across Nested Machine State (`&mut Frame` + `&mut Memory`)
- **Why it hurt**: Rust's borrow checker allows mutating `self.threads[self.active_thread].stack.last_mut()` and `&mut self.mem` simultaneously—for example in `retag_val` (`mem.retag_ptr(&mut frame.extra, ...)`), `StorageLive` / `StorageDead`, and `terminate_active_thread` (mutating thread states in a loop while updating `self.synchronized_threads`). A naive functional update clobbers one half of the state unless routed through explicit state-threading lenses (`Machine.mutateCurFrame`, `Machine.mutateCurStack`, `SpecList.mutateAtM`, `SpecList.mapStateM`, `Node.accessNode`).
- **Translator takeaway**: An automated Aeneas/specr-style pass needs clean lens generation for indexed slice/vec element mutation (`a[i].field = ...`) combined with sibling struct-field borrows.

### 3. Overloaded `?` / `.unwrap()` / `.is_ok()` Across Four Different Effect Combinations
- **Why it hurt**: In Rust/`specr`, `Option`, `Result<_, TerminationInfo>`, `NdResult<_, TerminationInfo>`, and host `panic!` look syntactically uniform. In Lean, lifting `PanicM` into `OptionM PanicSig`, `ResultPanicM`, `NdResultM Prov`, or `StateT (Machine M) ResultPanicM` requires knowing the exact source and target monad (`liftM`, `liftOpt`, `OptionT.run`, `ResultPanicM.unwrapM`, `ResultPanicM.isOk`), and ensuring closures inside `pick`/`predict` stay strictly pure.

### 4. Infinite Two's-Complement `BigInt` Bitwise & Truncating Math (`libspecr::Int`)
- **Why it hurt**: Lean's `Int` uses Euclidean `/` and `%` (`-7 % 4 = 1`), whereas Rust/MiniRust `/` and `%` truncate toward zero (`-7 % 4 = -3`), and `libspecr::Int` exposes infinite-width two's-complement `&`, `|`, `^`, `!`, `<<`, `>>` (`-5 & 3 = 3`, `-5 & -3 = -7`, `-3 >> 1 = -2`), none of which exist directly on Lean's `Int` (`Nat.land` only works on non-negative `Nat`). Implementing two's-complement modular windowing in `SpecInt` ([Primitives.lean](file:///usr/local/google/home/jhostert/internship/minirust/minirust-lean/Specr/Primitives.lean#L108-L149)) was essential to avoid silent sign bugs.

### 5. Exact `serde_json` Wire Compatibility with `minimize`
- **Why it hurt**: Even tiny mismatches reject `minimize --minimize-dump=json` outputs:
  - Transparent newtype wrappers (`Name`, `FnName`, `LocalName`, `GlobalName`, `BbName`, `TraitName`, `VTableName`) must serialize as bare integers, not `{"raw": 0}`.
  - `Size` and `Align` serialize as byte integers (`Align` = `1, 2, 4, 8`, whereas our internal representation stores `log2 = 0, 1, 2, 3`).
  - `SpecMap` serializes as `[[k, v], ...]` rather than JSON objects (since keys can be `(Int, Int)` tuples or `Int`s).
  - `ValueExpr` mixes tuple-payload variants (`"Constant": [c, ty]`, `"Tuple": [exprs, ty]`) with named-field struct variants (`"Union": {"field": ..., "expr": ..., "union_ty": ...}`).
  - Rust field names like `end` and `protected` collide with Lean keywords (`«end»`, `«protected»`—fortunately Lean's `deriving FromJson, ToJson` strips French quotes `«...»` automatically!).

### 6. Acyclic File Ordering vs. Crate-Wide Mutual Visibility
- **Why it hurt**: In `minirust/spec/`, `LayoutStrategy` (in `mem/pointer`) calls methods referencing `VTable` (in `lang/syntax`) and `Machine` (in `lang/machine`), while `Syntax` imports `Types` which imports `Pointer`. Splitting types from cross-cutting methods (e.g., defining `LayoutStrategy` in `Mem/Pointer.lean` and `LayoutStrategy.computeSizeAndAlign` in `Lang/Syntax.lean`) was required to break import cycles cleanly.
