# Architectural & Implementation Plan: Porting Aeneas `LeanDev` (`LLBC#` Logical Relation + `ITree` Functional Translation) onto Real Charon `0.1.340` LLBC & `minirust-lean`

> **Status:** Final Converged Plan v5.1 (Updated 2026-12-11: Incorporates Latest Settled `aeneas-unsafe` Commits `673ce6a..da092e6` + Round 69 `minirust-lean` TCB Lifetimes + 84-Module / 54-Agent OneQuota Hydrogen-High Orchestration Master Plan; `'static` Region Abstractions Explicitly Deferred Out-of-Scope While Toy Theory Settles)  
> **In-Repo Canonical Path:** `/usr/local/google/home/jhostert/internship/minirust/minirust-lean/AENEAS_LLBC_PORT_PLAN.md` (mirrored in artifact `aeneas_llbc_port_plan.md`)  
> **Target Repository:** `/usr/local/google/home/jhostert/internship/minirust/minirust-lean/` (bridged with `/usr/local/google/home/jhostert/internship/aeneas/aeneas/backends/lean/Aeneas/`, both on `leanprover/lean4:v4.36.0`)  
> **Source Prototype:** `/usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/` (`HEAD @ da092e6`, `143+` closed adequacy theorems; uncommitted `'static` `Basic/*` WIP excluded)  
> **Kernel Axiom Policy:** Strict `[propext, Classical.choice, Quot.sound]` only on all `Proofs/` theorems (`by decide` / `by cbv` for kernel certificate discharge; zero `sorry`, `native_decide`, or `bv_decide` in finished modules).

---

## 1. Executive Architecture & End-to-End Pipeline

### 1.1 Architectural Thesis & Vertical Value Representation Stack

`LeanDev/` proved that an Aeneas-style functional `ITree` translation and symbolic borrow checker (`LLBC#`, supporting Stage 1a flat borrows, Stage 1b nested mutable borrows, Stage 2b general DAG/outlives borrows, generic functions, and interior-mutable/heap containers) can be proved sound via an Iris logical relation (`OwnVal`, `OwnState`, `InterpAbs`, `StmtSound`, `FnSound`) and linked with hand-verified `unsafe` implementations (`Vec`, `Cell`, `RefCell`, `Rc`, `Arc`, `Mutex`, `MutexGuard`, `spawn`/`scope`) for closed end-to-end adequacy.

However, `LeanDev/` operated over a toy pair/sum `LLBC` AST compiled via `PL.Compilation` to a word-sized cell machine `PL`, and forced all high-level values through a pure, resource-free first-order codec (`DataTy` / `DataVal` / `OwnPlainValLLBC : LLBC.Val → DataVal → Prop`).

Meanwhile, `minirust-lean/` already provides the complete real-Rust lower half:
1. **Charon `0.1.340` Frontend (`tcb/LLBC/*`)**: Parses real `rustc`/Charon `.llbc` artifacts into `MiniRust.LLBC.Crate`, lowers them to `MiniRust.Poly.PolyBundle`, completes layout oracles, and monomorphizes to `MiniRust.Program` via `import_llbc`.
2. **Byte-Exact MiniRust Program Logic (`Proofs/MiniRust/*`, `Proofs/LLBC/*`)**: Full byte-level `AbstractByte` representation, proportional `alloc_alive` algebra (`LivePlaceAlgebra`), DST slice/dyn views (`ValOwnDst`), VerusBelt byte-level `PCell` (`UnsafeCell`), thread-pinned `NaCInv` (`NaPool`), lazy static/promoted caches (`PromotedCacheInv`), structural semantic type interpretations (`InstCtx`, `SemTyInterp`, `ValOwn`, `ValShare`), 0-step reorganization rules (`ReorgMut`, `Reorg`), polymorphic & unsafe linking (`CallWP`), and Iris-free `RawMachineTrace` adequacy (`ImportedAdequacy`).
3. **Structured LLBC AST Program Logic (`AstLower*`, `AstMonoInst`, `AstWP*`, `AstTactics` — Now Built & Verified on Real Charon `0.1.340` Crates!)**: Kernel-decidable translation validators (`checkAstFunLowers`, `checkAstFunInst`) + AST-level weakest precondition (`LAstWP`) directly over `List MiniRust.LLBC.Statement` with **zero raw CFG block IDs or `PL.Compilation` mismatches** (already proven end-to-end on `Showcases/Gcd.lean`!).

> [!IMPORTANT]
> **Clarifying the 3 Value Representation Layers (`Layer 1`, `Layer 2`, `Layer 3`) vs Implementation Phases (`Phase 0..5`)**
> Earlier drafts referred to "Tiers 1–3", which looked like a chronological rollout. They are **NOT** a gradual rollout plan (the chronological implementation schedule is **Phase 0..5** in §7!). Instead, **`Layer 1`, `Layer 2`, and `Layer 3` are the three vertical semantic layers that coexist simultaneously at verification time for every Rust value**, with exact repository locations:
> - **Layer 1 — High-Level Lean Types (`α : Type 0`)**: Pure mathematical/functional Lean carriers manipulated by extracted `ITree` programs and user theorems (`U8..U128`, `Usize`, `I8..I128`, `Isize` from/bridged with Aeneas's Lean standard library, `List α` for `Vec<T>`, generated Lean `structure`/`inductive` ADTs, and arbitrary generic type parameters `α : Type`).
>   - *Where it lives*: `/usr/local/google/home/jhostert/internship/aeneas/aeneas/backends/lean/Aeneas/Std/` + `minirust-lean/Proofs/Aeneas/Std/` + per-crate generated `<Crate>Types.lean` (`Elab/Aeneas/GenTypes.lean`).
> - **Layer 2 — High-Level ↔ `LLBCVal` Resourceful Iris Refinement (`HiTyRel`)**: **Non-persistent linear `ownRel`** (`LLBCThreadId → α → LLBCVal → IProp GF`), typed `MrValue` carrier **`hiOwnVal`** (`LLBCThreadId → α → MrValue → IProp GF` for MiniRust `decode`+`encode` moves), and **witness-indexed fractional `shrRel`** (`LLBCThreadId → Qp → α → ShrWit → LLBCVal → IProp GF`), directly owning all high-level heap backing allocations (e.g. `Vec<T>`'s heap buffer and elements via `(ptr, cap, len)` in `v`, `Arc<T>`'s refcounted payload) and logical interior-mutability invariants (`Cell<T>`, `#![no_std]` `SpinMutex<T>`).
>   - *Where it lives*: `minirust-lean/Proofs/Aeneas/HiRel/{HiTyRel,StructuralAdts,ValSubstByVal,DeinitRaw}.lean` + `minirust-lean/Proofs/Aeneas/Stdlib/*`.
> - **Layer 3 — Pure Structural `LLBCVal` ↔ MiniRust `AbstractBytes` (`ValOwn` at `SemCtx.empty` + `ValOwnDst`)**: `SemTyInterp` (`ownValPlace`, `shrValPlace` over `SemCtx.empty`, plus `ValOwnDst.ownSlicePlace`/`shrSlicePlace` for `[T]`) handling byte-level `AdtHasRepr` layout/Galois encoding, struct/enum offsets, taggers, padding, built-in `Box`, and raw byte-level `UnsafeCell` `PCell` swap tokens—with **zero knowledge of `Vec`, `List α`, `Arc`, or `SpinMutex`, and zero modifications to existing `Proofs/LLBC/*.lean` files**!
>   - *Where it lives*: **Already built** in `minirust-lean/Proofs/LLBC/{LLBCVal,InstCtx,ValOwn,ValOwnFix,ValOwnDst,ValShare,LivePlaceAlgebra}.lean`.

### 1.2 Mandatory Charon `0.1.340` CLI Invocation & First-Class Lifetimes in `MiniRust.LLBC.Crate` (`P0-A`, `P0-3`, `P1-5`)

To ensure 100% compatibility with `minirust-lean`'s `tcb/LLBC/Import/Lower.lean`—including extracting `core`/`alloc` stdlib bodies (`Box::drop_glue`, `Vec::*`, `Cell::*`, `Arc::*`) rather than `"body": "Opaque"` (`Lower.lean:3412` rejects bodyless functions!) while preserving precise drops and wrap/abort lowering (`Lower.lean:1269, 4465`)—Rust crates are extracted with `minirust-lean`'s canonical Charon `0.1.340` invocation:
```bash
charon rustc --extract-opaque-bodies --precise-drops --collect-instantiated-layouts \
  --extract-foreign-types --no-code-duplication -- -C panic=abort
```
(Note: for mutex concurrency showcases under `import_llbc`, we use a pure-Rust `#![no_std]` `SpinMutex<T>` / `SpinMutexGuard<'a, T>` built over `core::sync::atomic::AtomicU32` + `UnsafeCell<T>` rather than Linux `std::sync::Mutex`, because `std::sync::Mutex` invokes `libc::syscall(SYS_futex, ...)` which `import_llbc` rejects fail-closed!)

**First-Class Lifetimes in `MiniRust.LLBC.Crate` (`tcb/LLBC/Syntax.lean` + `Json.lean` — ALREADY LANDED IN ROUND 69 TCB!):**
In `minirust-lean`'s Round 66–69 TCB sync (`tcb/LLBC/Syntax.lean:189–387`, `tcb/LLBC/Import/Json.lean:417–435, 1296–1362`), lifetimes are **already stored directly inside `MiniRust.LLBC.Crate`** (requiring **zero additional `tcb/` edits** to start this port!):
- All **7 Charon `0.1.341` `Region` constructors** live inside the `Syntax.lean:189` `mutual` block alongside `Ty` and `GenericArgs`:
  ```lean
  inductive Region where
    | Static
    | Var          (v : DbVar)          -- unshifted ONLY across 0-region `RegionBinder`s (`Json.lean:430`, `R3-P2-1`)!
    | Body         (id : Nat)           -- local borrow region variables inside `StructuredBody`
    | Lub          (ty : Ty)            -- legacy Charon `0.1.336` upper-bound region
    | Llo          (ty : Ty)            -- Charon `0.1.340+` type-outlives `T: 'a` (`'llo<T>: 'a`)!
    | Intersection (r₁ r₂ : Region)
    | Erased
  ```
- `GenericArgs` carries `regions : List Region := []`, `Ty.Ref` (`Syntax.lean:234`) carries `(pointee : Ty) (kind : RefKind) (region : Region := .Erased)` (with full input/output/bound-region metadata on `Ty.FnPtr`), `GenericParams` (`Syntax.lean:377`) carries `regionsOutlive : List (Region × Region) := []`, `typesOutlive : List (Ty × Region) := []`, and `traitClauseRegionBinders`, and `Json.lean:1332` implements `parseRegionBinderUnshifted` with `withBinderUnshift (numRegs > 0)`.
- In addition, `Proofs/LLBC/{AstLower*, AstMonoInst, AstWP*, AstTactics, ImportedAdequacy}.lean`, `Proofs/LLBC/IrisExt/PromotedCacheWP.lean`, and all 9 `Proofs/LLBC/Showcases/Std*WP.lean` libraries (including the 4-entry `PromotedCache` pattern `[LAYOUT, ZST, isize::MAX, usize::MAX]` required by Charon `0.1.341` `"ub_checks": true` in `Box::new`/`Box::drop`/`Vec::*`) are **already built and locked** (`0` edits needed in `tcb/` or `Proofs/LLBC/`!).

### 1.3 End-to-End Pipeline Diagram

```mermaid
flowchart TD
    Rust["Rust Crate (safe generics + unsafe stdlib / #![no_std] SpinMutex)"]
    Charon["Charon 0.1.340<br/>charon rustc --extract-opaque-bodies --precise-drops<br/>--collect-instantiated-layouts --extract-foreign-types<br/>--no-code-duplication -- -C panic=abort"]
    Import["import_llbc Elaborator (tcb/LLBC/Import/Meta.lean)<br/>Emits lifetime-preserving fooCrate : Crate,<br/>fooBundle : PolyBundle, fooMonoProg : MiniRust.Program"]

    subgraph Frontend ["Aeneas-Lean Elaboration & Certificate Synthesis (Elab/Aeneas/*)"]
        GenTy["Layer-1 Type & Trait Generator (GenTypes.lean)<br/>• Struct/Enum TypeDecl -> Lean structure / inductive<br/>• TraitDecl / TraitImpl -> Lean Dictionary structures<br/>• Structural Layer-2 HiTyRel & DropGlue instances"]
        Trans["Symbolic Borrow Checker & ITree Synthesizer (TranslateITree.lean)<br/>• Executes LLBC# directly over fooCrate<br/>• Emits pure/effectful Lean ITree definitions (foo_itree)<br/>• Emits compact BorrowChecksCharonCert (joins, loop invs, reorgs)"]
    end

    subgraph VerticalStack ["Vertical Value Representation Stack (Coexisting Simultaneously)"]
        L1["Layer 1: High-Level Lean Types (α : Type 0)<br/>Aeneas/Std scalars, List β, generated ADTs, open type params α"]
        L2["Layer 2: HiTyRel Iris Refinement (Proofs/Aeneas/HiRel/* & Stdlib/*)<br/>Linear ownRel + hiOwnVal + ShrWit-indexed Fractional shrRel q<br/>Owns Vec heap buffer/elements, Arc payload, Cell/SpinMutex state!"]
        L3["Layer 3: Pure Structural ValOwn at SemCtx.empty + ValOwnDst (Proofs/LLBC/*)<br/>LLBCVal <-> AbstractBytes, struct/enum offsets, Box, raw PCell bytes<br/>Zero edits to Proofs/LLBC/! Unconditional ShareStepsZero!"]
        L1 <--> L2 <--> L3
    end

    subgraph Soundness ["Kernel-Checked Soundness & Linking (Proofs/Aeneas/*)"]
        BC["Decidable Borrow Validator (decide +kernel)<br/>• checkBorrowChecksCharon -> BorrowChecksCharonGen"]
        LR["Logical Relation (Proofs/Aeneas/IrisWP/* -> LAstWP)<br/>BorrowChecksCharonGen ==> LAstWP ==> existing unmasked lfn_spec<br/>(NaPool γt ↑unsyncN absorbed directly into Pre/Post!)"]
        AstCert["AST -> Poly -> MiniRust Validators (decide +kernel)<br/>checkBundleOracle, checkAstFunLowers, checkStandardFunInst"]
        StdSpecs["Verified Unsafe, Stdlib & DropGlue Specs (Proofs/Aeneas/Stdlib/*)<br/>Vec, Box, Slice, pure Arc, Cell, SpinMutex, Destruct::drop_glue"]
        Link["Whole-Crate Safe + Unsafe + Lazy/Literal Global Linking (LinkedCrate.lean)<br/>StaticGlobalEnv + PromotedCacheInv + Mutual Löb -> LAllFnSpecs"]
    end

    subgraph UserProof ["User Functional / Safety Verification & Machine Adequacy"]
        ITreeProof["User Proof in Lean 4 (unified TermPost : TerminationInfo -> IProp GF over termE)<br/>⊢ wpWith (MSpecs γt) ⊤ TermPost (main_itree ()) Φ"]
        Adeq["Top-Level Adequacy (AeneasAdequacy.lean -> ImportedAdequacy.lean)<br/>makeStartFunction mainName -> mainFn -> RawMachineTrace<br/>==> No UB & SC-DRF (panics/aborts safe when TermPost .Abort = True!) + ExpectedIO!"]
    end

    Rust --> Charon --> Import
    Import --> GenTy & Trans & AstCert & BC
    GenTy --> L1
    Trans --> BC & ITreeProof
    VerticalStack --> LR & StdSpecs
    BC --> LR
    AstCert --> LR
    LR & StdSpecs --> Link
    Link & ITreeProof --> Adeq
```

---

## 2. Gap-by-Gap Comparison (`LeanDev` Toy LLBC/PL vs `minirust-lean` Charon LLBC/MiniRust)

| Dimension | `LeanDev` (`LeanDev/LLBC*`, `PL/*`) | `minirust-lean` (`tcb/LLBC`, `Proofs/LLBC/*`) | Porting Strategy & Architectural Action (Draft v4) |
| :--- | :--- | :--- | :--- |
| **1. Crate, Globals & Lifetimes** | Flat `Prog := List FunDecl`; explicit `RegionVar`; no globals. | `MiniRust.LLBC.Crate` currently drops `Region`s (`Json.lean:550`). Globals have literal `g.bytes = some bs` OR lazy `g.initFun? = some fid` (`Lower.lean:3115`). | Store all 7 Charon `Region` variants + `RegionBinder` (when `numRegions > 0`, `R3-P2-1`), `GenericArgs.regions`, `GenericParams.regionsOutlive`/`typesOutlive`, and `Ty.Ref.region` **directly inside `MiniRust.LLBC.Crate`** (`tcb/LLBC/Syntax.lean` + `Json.lean`). `StaticGlobalEnv` splits `[HiSync H_glob]` into persistent `#Hspine` + `Timeless` `Hcore q` fractional vault `inv (staticN .@ gid)` (+ `PromotedCacheInv` for stdlib lazy globals, `R3-P1-3`, `R3-P1-4`). |
| **2. Type System & DSTs** | `bool`, `int`, `unit`, `pair`, `sum`, `ref`, `refMut`, `rawPtr`, `unsafeCell`, `adt`. | `Scalar`, `Adt` (structs, enums, unions, aliases, opaque), `Array`, `Slice` (`ValOwnFix` = `False`; `ValOwnDst` = `ownSlicePlace`/`shrSlicePlace`), `Ref`, `RawPtr`, `FnDef`, `FnPtr`, `DynTrait`, `Pattern`, `Never`, `TypeVar`, `TraitType`. | Generate Layer-1 Lean types for transparent `Struct`/`Enum`; unfold `Alias`; support `[T]` via `ValOwnDst` (storing active `&mut [T]` in Layer-3 `LLBCFrame` as `.borrowRes ℓ` + Layer-2 `ownHiPlace`, `P1-4`); recursive `SymTraitRef` `TraitType` (`P1-12`). Reject `Union` in safe Layer 1. |
| **3. Locals & Typed Value Moves** | String `Var`; word-cell moves preserve exact cell lists. | `LocalId : Nat` (`0..argCount` skipped `StorageLive`/`Dead`). MiniRust `.Load`/`.Assign`/`Call`/`Return` run `ty.decode`+`ty.encode` + `checkValueDerefLang` (even through `#[repr(transparent)]` `UnsafeCell<T>`!). | `HiTyRel` includes `hiOwnVal` + `Timeless` `hiDerefTok` + `hi_load_val`/`hi_check_deref`/`hi_store_val` (`P0-2`, `R3-P1-1`) handling `decode`+`encode` padding resets and `checkValueDerefLang` even for `SpinMutex<Box<Arc<u64>>>`! `StorageDead` evacuates `!v.isPlainOrBot` to `Ω.anons[u]` and deinits stack bytes via `DeinitRaw` (`ShareablePoly`, `P1-7`, `P2-1`). |
| **4. Places, `Box` Deref & Slices** | `.var x τ`, `.deref p`, `.proj p f`. | `Box` deref `*b` in real Charon `.llbc` (`containers.llbc`) lowers to `tmp := Cast("BoxDerefTransmute")(Copy(b.0)); Projection(tmp, Deref)`, plus `r := &mut b; Box::drop(Move(r))` on `Box(.bot)`! | Add `SymVal.boxDerefPtr boxPlace innerTy` routing `Projection tmp .Deref` to `b`'s `.box` hole + dedicated `shallowBoxDropFnSpec` matching the 2-statement `Ref(b, .Mut); Call(Box::drop)` pattern on `SymVal.box (.bot T)` (`P1-3`, `R3-P1-2`). Support symbolic slice `Index` via `RegionAbs` lens (`P2`). |
| **5. Arithmetic & `OverflowMode`** | Unbounded `Int` ops. | `BinOp` with `OverflowMode` (`Wrap`, `Panic`, `UB`), `*Checked`, bitwise/shifts, `Cast`. | Bridge with `Aeneas.Std` (`UScalar`/`IScalar`). `Div .Wrap` and `Rem .Wrap` emit **`ITree.ub`** on `rhs == 0` or signed `MIN / -1` (`P1-8`). |
| **6. Control Flow & Enum `Switch`** | `seq`, `ite`, `matchSum`, `loop`, `brk`, `cont`, `ret`, `panic`, `call`. | `Json.lean:2638` parses `"Discriminant": p` directly as `SwitchData.scrutinee = Operand.Copy p`! | Check `isEnumPlaceTy krate p.ty` directly on `data.scrutinee` without requiring `Copy` (`P1-6`); $N$-variant `expandSymEnum`; `.tau`-emitting `ITree.loop` (`P2`). |
| **7. Borrow Kinds** | `mutBorrow`, `sharedBorrow`, `reservedBorrow`. | `Shared`, `Mut`, `TwoPhaseMut`, `Shallow`, `UniqueImmutable`, `Fake`. | `Shared` ↦ `borrowShr`; `Mut`/`UniqueImmutable` ↦ `borrowMut`/`borrowRes`; `TwoPhaseMut` ↦ `borrowRes`; `Shallow`/`Fake` ↦ `SymVal.borrowFake` (`P1-11`, `P2`). |
| **8. `Statement.Drop` & `Destruct`** | No compiler drop glue. | `Statement.Drop` uses raw-pointer `*mut T` ABI (`CallCoreWP.lean:1988`) and leaves `*place` uninitialized (`.bot`). Generic `T` takes `dropCalleeNeedsDrop? = false` OR `true` (`AstMonoInst.lean:2044`). | Deref-prefix init check; `.Conditional` on `.bot` = 0-op; dedicated **`DropGlueSpec`** + **`FinalSymDropGlue`**, tying generic `DestructDict` to `H_T.dropItree` across both `dropCalleeNeedsDrop?` branches (`P0-E`, `P1-6`). |
| **9. Generics & Associated Types** | `GFunDecl` with `SizeEq` + `synthGenFnSem*Expand`. | `GenericParams`, `TraitDecl`, `TraitImpl`; per-value `ownValPlace_subst_of_val` for `Box`-recursive ADTs (`P1-5`). | Single `BorrowChecksCharonGen` certificate: **Mode 1** (`hasNoRegions = true`) instantiates `{α : Type}` via `HiInstCtx` (threading `dicts` into `ParamTuple`/`ReturnAndBackTuple` for `I::Item`!, `P1-6`); **Mode 2** expands borrow-bearing `T = &'a mut U` (`P0-C`, `D4`). |
| **10. `ITree` Monad, `termE` & `Arc::clone`** | Custom `LeanDev.ITree` + `BaseE` (`panic`/`ub`) + `Φ_panic`. | `Coinductive.ITree` + `MiniRust.Iris.termE` (`I := TerminationInfo`, `ITreeBase.lean:85`). Real `Arc::clone` calls `abort_immediate()` if refcount `> isize::MAX`. | Locked-in `D1` & `D6` (Option 2): **No `BaseE` or `Φ_panic`!** Reuse `termE` + `wpWith MSpecs M TermPost t Φ` (`TermPost : TerminationInfo → IProp GF`). With `TermPost .Abort := True` (panics/aborts are **safe** and avoid UB!), `Arc<T>` erases **100% purely** to `H_T.HiTy` (`Arc::clone(&x) = pure x`, zero `ArcE` credits!). |
| **11. Heap & Container Sharing** | `SemAdtEntry` in Layer 3. | `Vec<T>` in Charon `0.1.340` **is** `(ptr, cap, len)` at Layer 3 `SemCtx.empty`. | **Layer-2 `HiTyRel` with `ShrWit : Type` (`P0-1`)**: Linear `ownRel` + genuinely `Fractional` `shrRel γt q a w u` (`w : ShrWit` carries `γ_na` for `Cell` and `List (LLBCVal × H_T.ShrWit)` for `Vec<T>`!). Zero `Proofs/LLBC/` edits! |
| **12. `NaPool` & `makeStartFunction`** | `NaPool` inside `LLBCThread`. | `prog.start` is `makeStartFunction mainName` (`.C` ABI) calling `mainFn` (`.Rust` ABI). | **Absorb `NaPool γt (↑unsyncN)` directly into `aeneasPolyFnSpec.Pre`/`Post`, `dropGlueFnSpec`, & `shallowBoxDropFnSpec` (`P1-1`)**, closing `makeStartFunction` at `F := ⊤ \ ↑unsyncN` via `threadWP_makeStartFunction_of_lfn_spec_sub` (`R3-P1-4`)! |
| **13. Residual Borrow Slots & Multi-Hop DAG Outlives (`[AU-1]`, Dec 11)** | `Translation/InferRemSlots.lean` (`26f431c..da092e6`): deleted manual `remSlotTys`/`remEdgeSlotTys`; BFS 2-hop relay + `.unnamed` harvest + `pipeIdsDag` sink routing. | Charon `FunDecl.signature` & `GenericParams.regionsOutlive` carry transitively closed outlives edges `[('0:'1), ('1:'2), ('0:'2)]`. | **Zero manual residual-slot annotations**: infer `remSlotTys` (`whole-slot-first + tuple leaf fallback`) and `remEdgeSlotTys` (**Kahn in-degree-0 peeling** over `outlivesChildrenFor` + reflexive `outlReachableBfs` + `immediateActiveShorts`) purely from `FunDecl`'s signature; port `Ω.anons` harvesting, multi-hop relay reborrowing, and `pipeIdsDag` nested-inner sink protection! |
| **14. Heterogeneous Enum-Borrow Loops (`[AU-2]`, Dec 11)** | `SumBorrowLoops.lean` (`38785ce..cc5c934`): 4-pass verified `synthesizeLoopInvariant?` (`loopContRefines`), atomic multi-kind cancellation, `inferLoanRegion?` BFS, `Break 0`/`Return` `.symB` teardown. | Real Rust cursor/list/tree loops use $N$-variant Charon `Enum`s (`Option<&'a mut T>`, `Option<&'a T>`, `Result<&'a mut A, &'b mut B>`). | Generalize `SumBorrowLoops` directly to **$N$-variant flat borrow-bearing Charon `Enum`s** (`expandSymEnum` + `inferJoinSymBTy` via `O(|Ω|)` `inferLoanRegion?` BFS + atomic multi-proj/mut/shr cancellation + hole-targeted `endShrBorHole` + `pickBrkPostReorgStep?` + `Return` `expandSymEnumFallback`)! |
| **15. Mode-2 Generics Matrix (`[AU-3]`, Dec 10–11; `'static` Region Abstractions Deferred)** | `Subst*Fanout*`, `SubstTopExpandFanoutMerge`, `SubstTopExpandCall`, `SubstNestedTvar*`, `&'a U` lift, `WellFormedDag` externs (`673ce6a..442334a`). *(In-flight `'static` region-abstraction WIP in `Basic/*` deferred out-of-scope until settled in `aeneas-unsafe`.)* | Multi/repeated lifetimes in type args, `&'a mut (&'b mut U)`, and borrow-generalized `mem::swap`. | Port the full settled Mode-2 generic matrix (`9` companion files in `Proofs/Aeneas/Sym/Gen/*`: repeated lifetimes inside `T`, grouped expand-fanout merge, expand `.callSymbolic`, 2-tier nested `&mut &mut` in `T`, `&'a U` linear `.borrowShr` conservation, `ExternFunCharon.WellFormedDag`); keep `'static` region abstractions (`staticRegion` / `Box::leak` `'static`) out-of-scope for now! |

---

## 3. Formal Design of the 3-Layer Vertical Value Representation Architecture

### 3.1 Architecture Overview & Exact Division of Responsibilities

Every Rust value simultaneously has representations across three vertical layers:

| Vertical Layer | Domain & Repository Location | Exact Responsibility | Iris Resource Nature |
| :--- | :--- | :--- | :--- |
| **Layer 1 (High-Level Lean)** | `α : Type 0` (`⟦τ⟧_hi`)<br/>`Aeneas/Std/*`, `Proofs/Aeneas/Std/*`, generated `<Crate>Types.lean` | Pure mathematical/functional Lean types manipulated by extracted `ITree` code and user theorems (`U8..U128`, `Usize`, `I8..I128`, `Isize`, `Bool`, `Char`, generated `structure`/`inductive` ADTs, `List α`, `Finset α`, open type variables `{α : Type}` for region-free `'static` types). | **Pure Lean `Type 0` values** (no `IProp`). |
| **Layer 2 (`HiTyRel` Bridge)** | `ownRel : LLBCThreadId → α → LLBCVal → IProp GF`<br/>`hiOwnVal : LLBCThreadId → α → MrValue → IProp GF`<br/>`shrRel : LLBCThreadId → Qp → α → ShrWit → LLBCVal → IProp GF`<br/>`Proofs/Aeneas/HiRel/*` & `Stdlib/*` | Connects high-level `a : α` to its structural `LLBCVal` `v` (e.g. `Vec<T>`'s `(ptr, cap, len)` tuple) and decoded `MrValue`, **owning all high-level heap points-tos** (`Vec` backing buffer + elements, `Arc` refcounted payload) and **logical interior-mutability invariants** (`Cell` `NaCInv` + `pcellFrag`, `SpinMutex` lock invariant). | **`ownRel` & `hiOwnVal` are LINEAR** (`Persistent` + `Timeless` for `[HiCopy H]`); **`shrRel` is genuinely FRACTIONAL in `q : Qp`** via explicit `w : ShrWit`; **all place-independent** of outer `p : MrPlace`! |
| **Layer 3 (Structural Byte Layout)** | `SemTyInterp` (`ownValPlace`, `shrValPlace` at **`SemCtx.empty`**, + `ValOwnDst` for `[T]`)<br/>`Proofs/LLBC/{LLBCVal,InstCtx,ValOwn*,ValShare*}` | Pure structural byte-level layout & Galois representation (`LLBCVal ↔ MrValue ↔ AbstractBytes`): struct/enum field offsets, tagger/niche bytes, alignment (`NonPackedTy`), built-in `Box`, `[T]` slices, and raw byte-level `UnsafeCell` `PCell` swap tokens. Knows **nothing** about `Vec`, `List α`, `Arc`, or `SpinMutex`! | **Linear (`ownPlace`) & fractional (`shrPlace q`) stack/inline byte ownership**; **100% untouched `Proofs/LLBC/` (`SemCtx.empty`)**! |

---

### 3.2 Contrast with `LeanDev`: Why Heap Ownership Belongs in Layer 2 (`HiTyRel`), Leaving Layer 3 at `SemCtx.empty`!

In `LeanDev`, toy `LLBC` had no real struct definition for `Vec<T>`, and its Layer 1↔2 relation (`OwnPlainValLLBC : LLBC.Val → DataVal → Prop`) was a **pure `Prop` with zero Iris `IProp GF` resources**, forcing `LeanDev` to push `vecHeap` into Layer 3 (`SemAdtEntry`).

In real Charon `0.1.340` LLBC + `minirust-lean` (with `--extract-opaque-bodies`), `alloc::vec::Vec<T, Global>` **is a real 24-byte Rust struct**, so its Layer-3 `LLBCVal` under `SemCtx.empty` **genuinely is** the structural tuple containing `(.rawPtr ptr, .int cap, .int len)`. Putting heap and logical invariant ownership in **Layer 2 (`HiTyRel`)** resolves every subtle interaction cleanly:

1. **Typed `decode`+`encode` Value Moves (`hiOwnVal`) AND Raw-Byte Relocation (`ownValPlace_memcpy`) (`P0-2`)**:
   - In MiniRust (`LangStep.lean:319–346, 1028`), `.Load`, `.Assign`, `ByValue Call`, and `Return` run `ty.decode` followed by `ty.encode` (resetting padding bytes to `.Uninit`, so `bs_new ≠ bs_old`!). Meanwhile, `Proofs/LLBC/`'s `ownPlace_iff_ownVal` requires `v.hasNoOuterUnsafeCell = true`, which holds for `Vec<T>` and `Box<T>` (even `Vec<Cell<u32>>`!), and only fails on types with an *inline* `UnsafeCell` (`Cell<T>`, `SpinMutex<T>`, or structs containing them).
   - `HiTyRel` handles **both** uniformly via `hiOwnVal γt a mv` (`R4-P2-1`):
     - For `hasNoSafePtrs` leaf/raw-ptr-heap types (scalars, raw ptrs, `fn()`, `Vec<T>`, `Arc<T>`), `hiOwnVal γt a mv := ∃ v, semInterp.concretizes v mv ∗ semInterp.ownNoAddr γt v ∗ ownRel γt a v` (`hiDerefTok mv := val_valid T pc.env mv rty.ty`), so `hi_load_val` and `hi_store_val` hold in **0 steps** from `ownPlace_iff_ownVal`, framing `ownRel` untouched!
     - For `Box<T>`, `boxHiTyRel.hiOwnVal` applies `H_T.hi_load_val` to the heap slot `p_box` (`stackSlotTok ∗ live_place_pts p_box inner_mv ∗ H_T.hiOwnVal γt a inner_mv`), providing reversible `ptr_inbounds_alive` even for `Box<Cell<u32>>`, `Box<SpinMutex<u32>>`, and open generic `Box<T>` (and closing back via `H_T.hi_store_val`), while `Struct`/`Tuple`/`Enum`/`[T; N]` define `hiOwnVal` structurally per field/variant (`ShareablePoly`).
     - For `Cell<T>` and `SpinMutex<T>` (inline `UnsafeCell`), `hi_load_val` decodes `bs_old` while holding `pcellAuth cid (some bs_old) ∗ pcellFrag cid (some bs_old)` inside `hiOwnVal`, and `hi_store_val` (`|={E}=>`) runs `pcellAuth_frag_update (some bs_new)` (`GhostState.lean:443`) to re-establish `ownRel γt a v_new ∗ semInterp.ownPlace γt p' v_new` at the newly encoded bytes `bs_new`!
     - And for raw-byte `ptr::copy_nonoverlapping` (`Vec::push` reallocation and `mem::swap<U>`), `DeinitRaw.ownValPlace_memcpy` (under `ShareablePoly` / `NonPackedTy`, `P2-1`) preserves exact bytes `bs` across base-address shifts for **all** `U` (including `Cell<u32>`)!
2. **Genuinely `Fractional` Shared Borrows via Explicit `ShrWit : Type` (`P0-1`, `R4-P1-2`)**:
   Why did `shrRel` need an explicit witness parameter `w : ShrWit`?
   - When `Cell<T>` (`u = .tuple [.unsafeCellShr cid γ_sh]`) is shared, Layer 2 allocates a fresh `NaCInv` name `γ_na : GName` (not present in `a = cid` or `u`!). If `γ_na` were existentially quantified inside `shrRel`, `shrRel (q₁ + q₂)` could not recombine `shrRel q₁ ∗ shrRel q₂` because `γ_na₁ = γ_na₂` would be unprovable!
   - Likewise, for `Vec<T>`, `u` is just `(ptr, cap, len)` — the shared element values `u_i : LLBCVal` (e.g. `.unsafeCellShr cid_i γ_sh_i` in `Vec<Cell<u32>>`) are not inside `u`; and for `Arc<T>`, two clones can hold distinct refcount fractions `q_arc : Qp` (`R4-P1-2`)!
   - By indexing `shrRel : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF` by `w : ShrWit` (`Unit` for scalars/`SpinMutex`, `GName` for `Cell<T>`, `GName × Qp × H_T.ShrWit × LLBCVal` for `Arc<T>` scaling by `q * q_arc`, `List (LLBCVal × H_T.ShrWit)` for `Vec<T>`, and `NodeShrWit` for recursive `Node`), **`shrRel` contains ZERO existentials over ghost names, fractions, or shared element values and is 100% `Fractional`!** `hi_share` existentially produces `(w, u)`, and `ShrCtx` / `hiLoanShrTok` pins `(w, u)` at loan creation!
3. **0-Step `Cell<T>.hi_unshare` (`Timeless` on `HiCopy`) & Non-Cancelling `SpinMutex<T>` Invariant (`P0-5`)**:
   - In Rust, `Cell::get` requires `T : Copy` (`[HiCopy H_T]`). Adding `ownRel_timeless` and `hiOwnVal_timeless` to `HiCopy` allows `Cell<T>.hi_unshare` to cancel `NaCInv` and strip `▷` in **0 steps** (`cell_unshare_timeless`, `CellAndArc.lean:280`)!
   - By contrast, `SpinMutex<T>` supports **arbitrary non-`Timeless` `T : Send`** (e.g. `SpinMutex<Box<Arc<u64>>>`)! Therefore `SpinMutex<T>` allocates its `CancelableInvariant` (`libSyncN .@ γ_mtx`) **at `SpinMutex::new`** inside `mutexOwnRel` (holding `CancelableInvariant.own γ_mtx 1`), and `hi_share` / `hi_unshare` simply transfer `CancelableInvariant.own γ_mtx 1` between `mutexOwnRel` and `mutexShrRel` in **0 steps** without ever cancelling `γ_mtx` during `hi_unshare`! Moreover, because `UnsafeCell<T>` is `#[repr(transparent)]` (`MiniRust.Ty.Tuple [(0, fty)]`, `Oracle.lean:2605`) so moving `SpinMutex<T>` by value executes `checkValueDerefLang` through `UnsafeCell<T>` into `T` (`LangStep.lean:267`), `HiTyRel` separates a **`Timeless` dereferenceability token `hiDerefTok mv`** (`ptr_inbounds_alive` / `alloc_alive`, `Timeless` for every Rust type!) out of `hiOwnVal` (`R3-P1-1`): `SpinMutex<T>.hi_unshare` strips `▷` from `H_T.hiDerefTok mv_dt` in 0 steps and holds `H_T.hiDerefTok mv_dt` outside `γ_mtx` (keeping `H_T.hiDerefTok mv_dt -∗ H_T.hiOwnVal ...` inside `γ_mtx`, including in any `LeakedLocked` guard-forget state), discharging `SpinMutex<T>.hi_check_deref` without ever opening `γ_mtx`!
4. **Recursive `struct Node { val: i32, children: Vec<Node> }` & Unconditional `SemCtx.empty` Laws (`P2-2`)**:
   - Layer 3 (`SemCtx.empty`) sees `Node` as a non-recursive 32-byte struct `(i32, (NonNull<u8>, usize, usize))`, satisfying `InstCtx.ShareStepsZero` and `ValSendSync.evalTyAppPreds_send` / `_sync` (`SemCtxSendSyncWf.empty`, `ValSendSync.lean:528–531`) unconditionally with **zero edits to `Proofs/LLBC/`**!
   - Layer 1 defines `inductive Node | mk (val : I32) (children : List Node)` and `inductive NodeShrWit | mk (cs : List (LLBCVal × NodeShrWit))`, and Layer 2 defines `nodeOwnRel` / `nodeShrRel` by plain structural recursion on `Node` — zero Banach fixpoints or `▷` laters!

---

### 3.3 Exact Lean 4 Type Signatures for Layers 1, 2, and 3

#### 3.3.1 Layer 1: Bridging `Aeneas.Std` (`leanprover/lean4:v4.36.0`, `D2`)
Both `minirust-lean/lean-toolchain` and `/usr/local/google/home/jhostert/internship/aeneas/aeneas/backends/lean/lean-toolchain` target **`leanprover/lean4:v4.36.0`**.
1. In `minirust-lean/Proofs/Aeneas/Std/Scalar.lean` (`mathlib`-free), we provide target-parametric `UScalar (ptrBits : Nat) (ty : UScalarTy)` / `IScalar (ptrBits : Nat) (ty : IScalarTy)` specialized at `ptrBits := 64` for `X86_64` (whose fixed-width `BitVec 8..128` carriers are definitionally identical to `Aeneas.Std`).
2. Via `aeneas-minirust` (or optional `[[require]] name = "aeneas"` on `v4.36.0`), we provide zero-cost transport to `Aeneas.Std.Usize`/`Isize` under `(h64 : System.Platform.numBits = 64)` plus `liftAeneasResult : Aeneas.Std.Result α → _root_.ITree.ITree (termE ⊕ₑ Eff) α` (`Error.undef ↦ TermE.term (.Ub "Aeneas undef")`, panicking `Error`s ↦ `TermE.term .Abort`), enabling `scalar_tac`, `agrind`, and `@[step]` directly!

#### 3.3.2 Layer 2: `HiTyRel` (With `ShrWit` & `hiOwnVal`) and Marker Typeclasses (`P0-1`, `P0-2`, `P0-5`)

```lean
namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.BI _root_.IrisITree _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC

/-- Layer-2 Resourceful Refinement Interpretation linking `HiTy : Type 0` to `LLBCVal` & `MrValue`
    on top of Layer-3 structural `ValOwn` (`SemCtx.empty`, plus `ValOwnDst` for `[T]`). -/
structure HiTyRel (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) where
  HiTy   : Type
  ShrWit : Type := Unit
  inh    : Inhabited HiTy
  semInterp : SemTyInterp T GF pc
  zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0
  /-- Linear, place-independent Layer-2 owned refinement (`γt → α → LLBCVal → IProp GF`). -/
  ownRel   : LLBCThreadId → HiTy → LLBCVal → IProp GF
  /-- Linear, place-independent decoded `MrValue` ownership for `Move`/`Assign`/`Call`/`Return` (`P0-2`). -/
  hiOwnVal : LLBCThreadId → HiTy → MrValue → IProp GF
  /-- Fractional, place-independent Layer-2 shared refinement indexed by `w : ShrWit` (`P0-1`). -/
  shrRel   : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF
  ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
    ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧ v.hasNoOuterAdt = true⌝
  shrRel_wf : ∀ γt q a w u, shrRel γt q a w u ⊢@{IProp GF}
    ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝
  /-- Genuine fractionality of `shrRel` at fixed `(a, w, u)` (`P0-1`). -/
  shrRel_fractional : ∀ γt a w u, Fractional (PROP := IProp GF) (fun q => shrRel γt q a w u)
  hiUnshareMask : HiTy → ShrWit → LLBCVal → CoPset
  hiUnshareMask_sub : ∀ a w u, hiUnshareMask a w u ⊆ ↑syncN
  /-- 0-step combined Layer 2+3 sharing (`&T` creation; `↑syncN ⊆ E` allows `SpinMutex<T>.hi_share`
      to open `libSyncN .@ γ_mtx` and check `hiDerefTok` + `pcellFrag` back in, `R4-P1-1`): -/
  hi_share : ∀ γt p a v E F,
    ↑syncN ⊆ E →
    ownRel γt a v ∗ semInterp.ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (w : ShrWit) (u : LLBCVal), ⌜ShareRel v u⌝ ∗
        shrRel γt 1 a w u ∗ semInterp.shrPlace γt 1 p u ∗ NaPool γt F
  /-- 0-step combined Layer 2+3 unsharing (`&T` expiration, restoring the *exact* `a : HiTy`): -/
  hi_unshare : ∀ γt p a w u E F,
    hiUnshareMask a w u ⊆ E →
    shrRel γt 1 a w u ∗ semInterp.shrPlace γt 1 p u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        ownRel γt a v' ∗ semInterp.ownPlace γt p v' ∗ NaPool γt F
  /-- Typed `decode` extraction from `p` for `Move` / `ByValue` arg / `Return` (`P0-2`): -/
  hi_load_val : ∀ γt p a v,
    semInterp.resolvedTy.pointee.layout.isSized = true →
    ownRel γt a v ∗ semInterp.ownPlace γt p v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv semInterp.resolvedTy.ty ∗
        hiOwnVal γt a mv
  /-- `Timeless` pointer-dereferenceability token (`alloc_alive` / `ptr_inbounds_alive`) carved out of
      `hiOwnVal`, so non-cancelling `SpinMutex<T>` can hold `H_T.hiDerefTok mv_dt` outside `γ_mtx` and
      discharge `checkValueDerefLang` at arbitrary mask `Ms` for every `T : Send` (`R3-P1-1`): -/
  hiDerefTok          : MrValue → IProp GF
  hiDerefTok_timeless : ∀ mv, Timeless (hiDerefTok mv)
  hiOwnVal_acc_deref  : ∀ γt a mv,
    hiOwnVal γt a mv ⊢@{IProp GF} hiDerefTok mv ∗ (hiDerefTok mv -∗ hiOwnVal γt a mv)
  hi_check_deref      : ∀ [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    SpawnOblig (Ms : CoPset) tid mv,
    hiDerefTok mv ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv semInterp.resolvedTy.ty).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => hiDerefTok mv }}
  /-- Typed `encode` materialization at `p'` (resets padding to `.Uninit`, updates `pcellAuth`/`Frag`
      on `Cell`/`SpinMutex`, 0-step `ownPlace_iff_ownVal` on `hasNoOuterUnsafeCell = true`, `P0-2`): -/
  hi_store_val : ∀ γt p' a mv E,
    semInterp.resolvedTy.pointee.layout.isSized = true →
    ↑syncN ⊆ E →
    live_place_pts T pc.env p' (.own 1) mv semInterp.resolvedTy.ty ∗
      hiOwnVal γt a mv ⊢@{IProp GF}
      |={E}=> ∃ v', ownRel γt a v' ∗ semInterp.ownPlace γt p' v'
  /-- High-level destructor model executed by `<Ty as Destruct>::drop_glue`. -/
  dropItree : HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := fun _ => pure ()

attribute [instance] HiTyRel.inh HiTyRel.hiDerefTok_timeless

def HiTyRel.ownHiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal) : IProp GF :=
  iprop(H.ownRel γt a v ∗ H.semInterp.ownPlace γt p v)

def HiTyRel.shrHiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) : IProp GF :=
  iprop(H.shrRel γt q a w u ∗ H.semInterp.shrPlace γt q p u)

/-- Region-free (`'static`) `Copy` types ONLY (`u32`, `bool`, `char`, `()`, `*const T`, `fn()`, and
    tuples/ADTs/arrays thereof — `&'a T` is a borrow-bearing type copied via fractional `hiLoanShrTok`
    splitting, `R3-P3-2`): includes `Timeless` so `Cell<T>.hi_unshare` (`[HiCopy H_T]`) strips
    `NaCInv.cancel`'s `▷` in 0 steps (`P0-5`)! -/
class HiCopy (H : HiTyRel T GF Eff pc) : Prop where
  ownRel_persistent   : ∀ γt a v, Persistent (H.ownRel γt a v)
  ownRel_timeless     : ∀ γt a v, Timeless (H.ownRel γt a v)
  hiOwnVal_persistent : ∀ γt a mv, Persistent (H.hiOwnVal γt a mv)
  hiOwnVal_timeless   : ∀ γt a mv, Timeless (H.hiOwnVal γt a mv)
  ownRel_deepFreeze   : ∀ γt a v, H.ownRel γt a v ⊢ ⌜v.isDeepFreezeVal = true⌝

class HiPureDrop (H : HiTyRel T GF Eff pc) : Prop where
  dropItree_eq : ∀ a, H.dropItree a = pure ()

class HiSend (H : HiTyRel T GF Eff pc) : Prop where
  sem_send      : IsSemSend H.semInterp
  ownRel_send   : ∀ γt₁ γt₂ a v, H.ownRel γt₁ a v ⊢ H.ownRel γt₂ a v
  hiOwnVal_send : ∀ γt₁ γt₂ a mv, H.hiOwnVal γt₁ a mv ⊢ H.hiOwnVal γt₂ a mv

/-- Layer-2 `Sync` (`&T : Send`): includes persistent-spine + `Timeless`-fractional-core splitting
    separately on `shrRel` and `shrPlace` (deriving `shrHiPlace_split_timeless` as a 4-line corollary
    and closing `vecHiTyRel`'s ZST `elemSz == 0` branch as well as `'static` globals like
    `static LOCK: SpinMutex<u32>`, `R3-P1-3`, `R4-P1-2`)! -/
class HiSync (H : HiTyRel T GF Eff pc) : Prop where
  sem_sync    : IsSemSync H.semInterp
  shrRel_sync : ∀ γt₁ γt₂ q a w u, H.shrRel γt₁ q a w u ⊢ H.shrRel γt₂ q a w u
  shrRel_split_timeless : ∀ a w u,
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent Spine ∧ Fractional Core ∧ (∀ q, Timeless (Core q)) ∧
      (∀ γt q, H.shrRel γt q a w u ⊣⊢ Spine ∗ Core q)
  shrPlace_split_timeless : ∀ p u,
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent Spine ∧ Fractional Core ∧ (∀ q, Timeless (Core q)) ∧
      (∀ γt q, H.semInterp.shrPlace γt q p u ⊣⊢ Spine ∗ Core q)

class HiAgree (H : HiTyRel T GF Eff pc) : Prop where
  ownRel_agree : ∀ γt a₁ a₂ v, H.ownRel γt a₁ v -∗ H.ownRel γt a₂ v -∗ ⌜a₁ = a₂⌝
  shrRel_agree : ∀ γt q₁ q₂ a₁ a₂ w₁ w₂ u, H.shrRel γt q₁ a₁ w₁ u -∗ H.shrRel γt q₂ a₂ w₂ u -∗ ⌜a₁ = a₂⌝

end Aeneas.HiRel
```

#### 3.3.3 Stack Deinit & Raw-Byte `memcpy` Over `SemCtx.empty` (`Proofs/Aeneas/HiRel/DeinitRaw.lean`, `P2-1`)
Under **`ShareablePoly κ pty`** (`NonPackedTy`, explicitly available for all locals and generic type args in `ValidHiInst`, `P2-1`) and `v.hasOuterLoan = false` over `SemCtx.empty`:
- **`ownValPlace_memcpy`**: Decomposes `ownValPlace κ γt p pty v ⊣⊢ ∃ bs, live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗ ownRawBytes κ γt pty v bs` (address-independent of `p`), justifying raw-byte `ptr::copy_nonoverlapping` in `Vec<T>::push` reallocation and `mem::swap<U>` (even for `U = Cell<u32>`).
- **`lupd_deinit_stack_slot`**: Deinitializes partially-moved structural values `v` (containing `.bot` leaves) at `StorageDead` after moving any remaining non-outer loans into `Ω.anons[u]`.

---

### 3.4 Complete Worked Flagship Specification: `Vec<T, Global> ↔ List α` (`P0-1`, `P0-4`, `P0-G`, `P1-1..2`, `D3`, `D6`)

#### 3.4.1 Layer 3 (`SemCtx.empty`) Representation (`2` Type Args `[T, Global]`, `P1-1`)
`alloc::vec::Vec<T, Global>` monomorphizes under `SemCtx.empty` to a 24-byte `Ty.Tuple`. `extractVecFields? (v : LLBCVal) : Option (MrPtr × Int × Int)` extracts `(.rawPtr ptr, .int cap, .int len)` (`ShareRel v u` forces `u = v`, and `v.hasNoOuterUnsafeCell = true` holds for **every** `T`, so `Vec<T>`'s `hi_load_val`/`hi_store_val` are 0-step from `ownPlace_iff_ownVal`!).

#### 3.4.2 Layer 2: `vecOwnRel`, `ShrWit`-Indexed `vecShrRel`, and `vecHiTyRel` (`P0-1`, `P0-4`, `P0-G`, `P1-2`)
Notice **two critical fixes** in `vecOwnRel` and `vecShrRel`:
1. **`ShrWit := List (LLBCVal × H_T.ShrWit)` (`P0-1`)**: `vecShrRel` takes `ws : List (LLBCVal × H_T.ShrWit)` (`ws.length = xs.length`), eliminating `∃ u_i` and `∃ γ_sh_vec` completely so `vecShrRel` is **definitionally `Fractional`** even for `Vec<Cell<u32>>` and ZST `Vec<()>`!
2. **ZST `cap == 0` vs `len > 0` (`P0-4`)**: In real `RawVecInner`, `cap` stays `0` for ZSTs (`Vec<()>`) while `len` increments (`1, 2, ...`, Rust exposes `Vec::capacity() == usize::MAX` via a method check on `T::IS_ZST`). Thus `(IntType.usizeTy T).canRepresent len = true` holds at the top level while `len ≤ cap` is asserted **only** in the `elemSz.bytesNat != 0` branch!

```lean
def elemPlace (ptr : MrPtr) (elemSz : Size) (i : Nat) : MrPlace :=
  { ptr := { addr := ptr.thin_pointer.addr + Int.ofNat i * elemSz.bytes
             provenance := ptr.thin_pointer.provenance }.widen none
    aligned := true }

def vecOwnRel (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) : IProp GF :=
  match extractVecFields? v with
  | some (ptr, cap, len) =>
    iprop(
      ⌜len = Int.ofNat xs.length ∧ 0 ≤ cap ∧
        (IntType.usizeTy T).canRepresent len = true ∧
        (IntType.usizeTy T).canRepresent cap = true ∧
        0 < ptr.thin_pointer.addr ∧ ptr.metadata = none ∧
        IsValidStdAlign elemAl.bytes ∧
        elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
      if elemSz.bytesNat == 0 then
        -- ZST elements (`Vec<()>`): `cap` stays `0` in `RawVecInner` while `len = xs.length` grows!
        ⌜cap = 0⌝ ∗
        ([∗list] x_i ∈ xs, ∃ v_i mv_i,
          H_T.semInterp.concretizes v_i mv_i ∗
          H_T.semInterp.ownNoAddr γt v_i ∗
          H_T.ownRel γt x_i v_i)
      else
        ⌜len ≤ cap⌝ ∗
        if cap == 0 then
          ⌜xs = []⌝
        else
          ∃ (id : AllocId) (allocSz : Size),
            ⌜ptr.thin_pointer.provenance = some (id, ()) ∧
              allocSz.bytesNat = cap.toNat * elemSz.bytesNat ∧
              allocSz.bytes ≤ stdIsizeMax - (elemAl.bytes - 1) ∧
              SpecInt.inBounds (ptr.thin_pointer.addr + allocSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            live_slice_pts_uninit (T := T) id
              (Offset.ofBytes (Int.ofNat (xs.length * elemSz.bytesNat))) (.own 1)
              ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
            ([∗list] i ↦ x_i ∈ xs, ∃ v_i : LLBCVal,
              H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i))
  | none => iprop(⌜False⌝)

def vecShrRel (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : IProp GF :=
  match extractVecFields? u with
  | some (ptr, cap, len) =>
    iprop(
      ⌜len = Int.ofNat xs.length ∧ ws.length = xs.length ∧ 0 ≤ cap ∧
        (IntType.usizeTy T).canRepresent len = true ∧
        (IntType.usizeTy T).canRepresent cap = true ∧
        0 < ptr.thin_pointer.addr ∧ ptr.metadata = none ∧
        IsValidStdAlign elemAl.bytes ∧
        elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
      if elemSz.bytesNat == 0 then
        ⌜cap = 0⌝ ∗
        ([∗list] pair ∈ xs.zip ws,
          (∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
          H_T.shrRel γt q pair.1 pair.2.2 pair.2.1)
      else
        ⌜len ≤ cap⌝ ∗
        if cap == 0 then
          ⌜xs = [] ∧ ws = []⌝
        else
          ∃ (id : AllocId) (allocSz : Size),
            ⌜ptr.thin_pointer.provenance = some (id, ()) ∧
              allocSz.bytesNat = cap.toNat * elemSz.bytesNat ∧
              allocSz.bytes ≤ stdIsizeMax - (elemAl.bytes - 1) ∧
              SpecInt.inBounds (ptr.thin_pointer.addr + allocSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            live_slice_pts_uninit (T := T) id
              (Offset.ofBytes (Int.ofNat (xs.length * elemSz.bytesNat))) (.own q)
              ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
            ([∗list] i ↦ pair ∈ xs.zip ws,
              H_T.shrHiPlace γt q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1))
  | none => iprop(⌜False⌝)
```

- **Fractionality**: In `vecShrRel`, `id` and `allocSz` are uniquely pinned by pure equalities `ptr.thin_pointer.provenance = some (id, ())` and `allocSz.bytesNat = cap.toNat * elemSz.bytesNat`, `(∃ mv_i, H_T.semInterp.concretizes ...)` is `Persistent`, and `live_slice_pts_uninit` + `H_T.shrHiPlace` are `Fractional` at fixed `(pair.2.2, pair.2.1)` — so `Fractional (fun q => vecShrRel ... q xs ws u)` holds with **zero ghost-map overhead**!

#### 3.4.3 Exact `RawVec::grow_amortized` Spec for `Vec::push` (`P0-G`, `P0-4`, `D3`, `D6`)

```lean
structure RustLayout where
  size  : Nat
  align : Nat
  deriving DecidableEq, Repr

def minNonZeroCap (elemSz : Nat) : Nat :=
  if elemSz == 1 then 8 else if elemSz ≤ 1024 then 4 else 1

def vecPushSafeBound (lay : RustLayout) (curLen : Nat) : Bool :=
  if lay.size == 0 then
    decide (curLen < 2^64 - 1)
  else
    decide (Nat.max (minNonZeroCap lay.size) (2 * curLen) * lay.size ≤ (2^63 - 1) - (lay.align - 1))

def vec_push_itree {E α} [termE -< E] (lay_T : RustLayout) (xs : List α) (x : α) :
    _root_.ITree.ITree E (Unit × List α) :=
  if vecPushSafeBound lay_T xs.length then
    pure ((), xs ++ [x])
  else
    TermE.term .Abort
```
When a caller proves functional panic-freedom (`TermPost .Abort := False` / `NoErrPost`), `vecPushSafeBound lay_T xs.length = true` guarantees `RawVecInner::grow_amortized` never overflows `isize::MAX - (align - 1)` when `len == cap` (and under panic-allowing library safety `TermPost .Abort := True`, the `> isize::MAX` branch cleanly aborts with `.Abort` instead of UB!). *(Note on ZST dangling-pointer place projections under untouched `Proofs/LLBC/`, `R4-P1-3`: `Vec<()>::{new,push,pop,len,drop_glue}` and empty non-ZST `Vec<u64>::new().as_slice()` work unconditionally, while heap-place-creating `box_new_itree lay_T` and `vec_{deref,index,index_mut}_itree lay_T` guard `if lay_T.size == 0 then TermE.term .Abort ...` so `ExternFunCharon.hSound` holds for all `ValidHiInst` `T : Sized` without modifying `ValOwnFix.lean:609` or `BasicMemHeap.lean:3218`'s `provenance = some (id, ())` check.)*

---

### 3.5 Taxonomy of Injectivity, Agreement, Quotient Types, and Backward Functions (`give_back`)

| Property | Formal Statement | Holds for `Vec<T> ↔ List α`? | Holds for Quotient `HashSet<T> ↔ Finset α`? | Role in Logical Relation |
| :--- | :--- | :--- | :--- | :--- |
| **1. Right-Uniqueness** (Injective in `v`) | `ownRel γt a v₁ ∗ ownRel γt a v₂ ⊢ ⌜v₁ = v₂⌝` | **NO** (`cap = 2` at `0x1000` vs `cap = 8` at `0x2000` both represent `[10, 20]`). | **NO** (`[1, 2]` and `[2, 1]` both represent `{1, 2}`). | **NEVER imposed.** Representation abstraction requires many `LLBCVal`s per high-level value `a`. |
| **2. Place-Independence & 0-Step `hi_share`/`hi_unshare`** | `ownRel`/`shrRel` independent of `p_stack`; `hi_unshare` restores the *exact* `a` | **YES** (built into `HiTyRel`). | **YES** (built into `HiTyRel`). | **ALWAYS required** (for generic `Move`/`swap<U>`, fractional `&T` copying, and restoring `ownRel γt a v'` when `&T` ends without a backward function). |
| **3. Left-Uniqueness / Agreement** (Injective in `a`) | `ownRel γt a₁ v -∗ ownRel γt a₂ v -∗ ⌜a₁ = a₂⌝` (`HiAgree`) | **YES** (whenever `[HiAgree H_T]`). | **YES!** (`[2, 1]` represents `{1, 2}` and *only* `{1, 2}`: `elems.toFinset` is a function!). | **Not needed** for generic `Move`/`Copy`/`&T`/`&mut T`/`swap<T>`/`give_back` (because `ShrCtx` pins `ℓ ↦ (u, w, a)` and `give_back` witnesses `a'` existentially); **REQUIRED** only when physical bytes `v` drive `Switch` or value-equality traits (`PartialEq`/`Ord`). |
| **4. Constructive Extraction** | Total pure `extract : LLBCVal → Option α` | Never (elements live on the heap, not in `v`!). | Never (elements live on the heap!). | **NEVER required.** Eliminated completely by existential witnessing `(∃ a' v', H.ownHiPlace γt p a' v' ∗ Ψ a')` in `CharonStateInterp` and `InterpAbsDag`. |

### 3.6 Uniform Plug-In Table Across All Types (All Over Layer-3 `SemCtx.empty` + `ValOwnDst`!)

| Rust Type | Layer-1 `HiTy` | `ShrWit` (`P0-1`) | Layer-3 `LLBCVal` (`SemCtx.empty`) | Layer-2 `ownRel` / `shrRel q` & Thread Rules | `[HiCopy]`? |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`u8..u128`, `i8..i128`, `usize`, `isize`** | `U8..Isize` | `Unit` | `.int a.val` | `⌜v = .int a.val⌝` (`HiSend`, `HiSync`) | **Yes** |
| **`bool`, `char`, `()`** | `Bool`, `Char`, `Unit` | `Unit` | `.bool a` / `.char a.val` / `.tuple []` | `⌜v = ...⌝` (`HiSend`, `HiSync`) | **Yes** |
| **User `struct S<T1..Tk>`** | `structure S α1..αk` | `W1 × ... × Wn` | `.tuple [v1..vn]` | Pointwise `∗` of fields | Iff all `HiCopy` |
| **User / Std `enum E<T1..Tk>`** | `inductive E α1..αk` | `Sum` of variant `Wi`s | `.variant disc_c [v1..vn]` | Variant-matched pointwise `∗` | Iff all `HiCopy` |
| **Recursive `struct Node { children: Vec<Node> }`** | `inductive Node` | `inductive NodeShrWit` | `.tuple [v_vec]` (24-byte!) | Structural recursion on `(n : Node)` | No |
| **`Box<T>`** | `H_T.HiTy` (`α`) | `H_T.ShrWit` | `.box p_heap v_in` | `H_T.ownRel γt a v_in` / `H_T.shrRel γt q a w u_in` | No |
| **`[T]` (DST Slice, `P1-4`)** | `List H_T.HiTy` | `List H_T.ShrWit` | `.slice [v1..vn]` (`ValOwnDst`) | Pointwise `[∗list] H_T.ownRel` / `H_T.shrRel q` | No |
| **`Vec<T, Global>`** | `List H_T.HiTy` | `List (LLBCVal × H_T.ShrWit)` | `.tuple [.rawPtr ptr, .int cap, .int len, ...]` | `vecOwnRel` / `vecShrRel` (`HiSend`/`HiSync` iff `H_T`) | No |
| **`Arc<T>` (`[HiPureDrop H_T]`, Option 2, `R4-P1-2`)** | `H_T.HiTy` (`α` — **100% pure erasure!**) | `GName × Qp × H_T.ShrWit × LLBCVal` | `.tuple [.rawPtr ptr, ...]` | `arcHandle` (`q * q_arc` fractional scaling!) & `((HiSend H_T ∧ HiSync H_T) ∨ γt = γt_orig)`; `Arc::clone(&x) = pure x` (cold `old_size > isize::MAX` `abort_immediate()` closes via `TermPost .Abort = True`!) | No (`Clone` is pure!) |
| **`Cell<T>` (`[HiCopy H_T]`, `P0-5`)** | `CellId` (in `CellE`) | `GName` (`γ_na`) | `.tuple [.unsafeCell cid bs]` / `[.unsafeCellShr cid γ_sh]` | `ownRel`: `pcellFrag cid (some bs) ∗ ...`; `shrRel q`: `NaCInv.own γ_na q` (`!HiSync`; 0-step `hi_unshare` via `HiCopy.Timeless`) | No |
| **`#![no_std]` `SpinMutex<T>` (`P0-3`, `P0-5`)** | `MutexId` (in `MutexE`) | `Unit` (`γ_mtx` in `a`) | `.tuple [.unsafeCell cid_lk _, .unsafeCell cid_dt _]` | `CancelableInvariant` (`libSyncN`) allocated at `new`, `own γ_mtx 1` in `ownRel`, `own γ_mtx q` in `shrRel` (never cancelled in `hi_unshare`!) | No |

---

## 4. Porting the Symbolic Borrow Checker & Functional `ITree` Translator (`LLBC#` + `Elab/TranslateITree*`) to Real Charon LLBC

### 4.1 `ITree` Monad Unification (`Coinductive.ITree` + Native `termE` / `TermPost` `wpWith` + `.tau`-Guarded `ITree.loop`, `D1`, `P2`)

We unify on `minirust-lean`'s existing upstream **`_root_.ITree.ITree (termE ⊕ₑ Eff) R`** (`Coinductive.ITree` + `MiniRust.Iris.termE` from `Proofs/MiniRust/Iris/ITreeBase.lean:85`, where `termE.I := TerminationInfo` and `termE.O _ := PEmpty`)—creating **zero duplicate `ITree` data type** and **eliminating `LeanDev`'s ad-hoc `BaseE` and `Φ_panic` completely**! Panics/aborts emit `TermE.term .Abort`, UB emits `TermE.term (.Ub msg)`, and early process exit emits `TermE.term .MachineStop`.

In `Proofs/Aeneas/ITree/WeakestPre.lean` (~520 lines), we port `LeanDev`'s `MagicSpecs`, `HoareMagicSpec`, and **greatest-fixpoint `wpWith MSpecs M (TermPost : TerminationInfo → IProp GF) t Φ`** (`bi_greatest_fixpoint`) onto `_root_.ITree.ITree (termE ⊕ₑ Eff) R`, mapping `ITreeF.vis (.inl info) _` directly to `|={M}=> TermPost info` (the **exact same `TermPost`** used by `LAstWP`, `LCfgWP`, `lfn_wp`, and `ImportedAdequacy`!) and `ITreeF.tau t'` to `|={M}=> ▷ X t'` (with `abbrev wp MSpecs M t Φ := wpWith MSpecs M NoErrPost t Φ` lifting into any `TermPost` via `wpWith_mono_termPost`):
- **Custom `.tau`-Guarded `ITree.loop` (`P2`)**: Upstream `Coinductive.ITree.iter` does *not* insert an `ITreeF.tau` step when `body a` returns `pure (.inl a')` directly. To guarantee productive coinduction and an exact 1-to-1 lockstep match with `LAstWP` (`Goto headerBb` consumes **1 physical `▷`** per iteration), we define our explicit `.tau`-guarded `ITree.loop` via `CoInd.cofix`:
  ```lean
  def loopStep {E : _root_.ITree.Effect.{0}} {A B : Type} (body : A → _root_.ITree.ITree E (A ⊕ B))
      (t : _root_.ITree.ITree E (A ⊕ B)) : _root_.ITree.ITreeF E B (_root_.ITree.ITree E (A ⊕ B)) :=
    match t.unfold with
    | .ret (.inl a') => .tau (body a')   -- Explicit `.tau` on every loop back-edge!
    | .ret (.inr b)  => .ret b
    | .tau t'        => .tau t'
    | .vis i k       => .vis i k

  def loop {E : _root_.ITree.Effect.{0}} {A B : Type} (body : A → _root_.ITree.ITree E (A ⊕ B)) (init : A) :
      _root_.ITree.ITree E B :=
    Coinductive.CoInd.cofix (_root_.ITree.ITreeF E B) (loopStep body) (body init)
  ```
- **Total-to-Partial Bridge (`wpi_to_wpWith`, `P2`)**: Whenever an `IrisITree.IHandler (IProp GF) Eff` embeds into `MSpecs : MagicSpecs GF Eff` (`∀ i M Ψ, H.ihandle i (fun o => |={∅, M}=> Ψ o) (fun _ => False) ⊢ |={∅, M}=> MSpecs.run i M Ψ`), any total-correctness `IrisITree.wpi` proof lifts immediately into `wpWith`.

### 4.2 Symbolic Types, Values, Globals & State Directly over Lifetime-Preserving `MiniRust.LLBC.Crate` (`P0-A`, `P1-3..5`, `P1-10..12`, `P2`)

Directly from `(krate : MiniRust.LLBC.Crate)` (which now carries first-class `Region`s, `GenericArgs.regions`, `Ty.Ref.region`, and `GenericParams` outlives clauses), we unfold `TypeDeclKind.Alias` up to fuel and construct `SymTy`, `SymTraitRef`, `SymVal`, and `SymState`:

```lean
namespace Aeneas.Sym

open MiniRust.LLBC

mutual
  /-- Recursive symbolic trait reference supporting supertrait upcasts (`ParentClause` for
      `DerefMut: Deref` / `IndexMut: Index`), associated-item clauses, concrete impls, and `Self` (`P1-12`). -/
  inductive SymTraitRef where
    | clause        (clauseIdx : TraitClauseId)
    | parentClause  (base : SymTraitRef) (clauseId : TraitClauseId)
    | itemClause    (base : SymTraitRef) (assocId : AssocTypeId) (clauseId : TraitClauseId)
    | traitImpl     (implId : TraitImplId) (regions : List RegionVar) (types : List SymTy)
                    (consts : List Int) (traitRefs : List SymTraitRef)
    | builtinOrAuto (traitId : TraitDeclId) (assocTys : List (AssocTypeId × SymTy))
    | selfId

  /-- Region-annotated symbolic LLBC type derived directly from `MiniRust.LLBC.Crate` (`P0-A`, `P1-5`, `P2`). -/
  inductive SymTy where
    | scalar    (s : ScalarTy)
    | tuple     (elems : List SymTy)
    | array     (elem : SymTy) (len : Nat)
    | slice     (elem : SymTy)
    | adt       (id : TypeDeclId) (regions : List RegionVar) (types : List SymTy)
                (consts : List Int) (traitRefs : List SymTraitRef)
    | box       (inner : SymTy)
    | ref       (ρ : RegionVar) (inner : SymTy) (kind : RefKind)
    | rawPtr    (inner : SymTy) (kind : RefKind)
    | pattern   (base : SymTy) (pat : TypePattern)        -- `NonNull` / `NonZero` niche constraints (`P2`)
    | fnDef     (fnPtr : FnPtr) (regions : List RegionVar)
    | fnPtr     (inputs : List SymTy) (output : SymTy)
    | typeVar   (vid : TypeVarId)
    | traitType (tr : SymTraitRef) (assocId : AssocTypeId)
    | never
end

/-- Symbolic values (`SymVal`) over Charon `0.1.340` (`P1-3`, `P1-11`, `P2`). -/
inductive SymVal where
  | bool        (b : Bool)
  | int         (it : IntegerTy) (n : Int)
  | char        (c : Char)
  | fnDef       (fp : FnPtr)
  | tuple       (fields : List SymVal)
  | variant     (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fields : List SymVal)
  | array       (elemTy : SymTy) (elems : List SymVal)
  | slice       (elemTy : SymTy) (elems : List SymVal)
  | box         (inner : SymVal)
  /-- Transient raw-pointer alias produced by Charon `0.1.340`'s `Cast("BoxDerefTransmute")(Copy(b.0))`
      lowering of safe `*b` (`containers.llbc` `def_id: 3`, `P1-3`), routing `Projection tmp .Deref`
      directly to `boxPlace`'s `.box` hole! -/
  | boxDerefPtr (boxPlace : SymPlace) (innerTy : SymTy)
  | bot         (ty : SymTy)
  | loanMut     (ℓ : LLBC.Loan) (ty : SymTy)
  | borrowMut   (ℓ : LLBC.Loan) (inner : SymVal)
  | loanShr     (ℓ : LLBC.Loan) (snap : SymVal)
  | borrowShr   (ℓ : LLBC.Loan) (ty : SymTy)
  | borrowRes   (ℓ : LLBC.Loan) (ty : SymTy)             -- `BorrowKind.TwoPhaseMut`
  | borrowFake  (ty : SymTy)                             -- `BorrowKind.Shallow | .Fake` (`P1-11`)
  | sym         (σ : SymId) (ty : SymTy)                 -- borrow-free symbolic value
  | symB        (σ : SymId) (ty : SymTy)                 -- borrow-bearing symbolic value
  | ignored     (ty : SymTy)

inductive LocalSlot where
  | dead (ty : SymTy)
  | live (val : SymVal)

structure SymState where
  locals      : Std.ExtTreeMap LocalId LocalSlot compare
  anons       : Std.ExtTreeMap LLBC.Unnamed SymVal compare
  /-- Immutable `'static` shared loans allocated for literal & lazy `GlobalDecl`s / promoted consts (`P1-2`): -/
  staticLoans : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅
  abs         : List RegionAbs := []

end Aeneas.Sym
```

### 4.3 Handling Every Real Charon `0.1.340` Construct in `SymEval` & `TranslateITree`

1. **`StorageLive loc` & 3-Part `StorageDead loc` (`P1-7`, `P2-1`)**:
   - Skipped `0..argCount` locals remain `.live (.bot ty)`. On `loc > argCount`, `StorageDead` allows already-`.dead` (`lstmt_storageDead_none`), evacuates non-outer loans (`!v.isPlainOrBot`) to `Ω.anons[u]` (`lupd_loc_alloc_anon`), and deinits stack bytes via `DeinitRaw.lupd_deinit_stack_slot` (under `ShareablePoly`).
2. **`Switch data branches` (`Bool`, Multi-Way `Integer`, and Direct Enum Scrutinee, `P1-6`)**:
   - Checks `isEnumPlaceTy krate p.ty` **first** on `data.scrutinee = Operand.Copy p` (`Json.lean:2638`, `AstLowerExpr.lean:2315`) **without** requiring `p.ty : Copy`, generalizing `expandSymSum` to $N$-variant **`expandSymEnum`**.
3. **Structured `Loop body`, `Break depth`, `Continue depth`, Early `Return`, & Heterogeneous Enum-Borrow Loop Invariants (`[AU-2]`, `38785ce..cc5c934`)**:
   - Outcomes `SymOutcome` match `LAstPost` 1-to-1; normal fallthrough at the end of `Loop body` and `.cont 0` refine back to `Ω_inv` and step via `.tau`-emitting `ITree.loop`.
   - Incorporates all five Dec 10–11 `SumBorrowLoops` upgrades generalized to $N$-variant flat borrow-bearing Charon `Enum`s (`Option<&'a mut T>`, `Option<&'a T>`, `Result<&'a mut A, &'b mut B>`):
     1. **4-pass verified fixed-point widening (`synthesizeLoopInvariant?`, `iterFuel := 4`)**: checks `loopContRefines Ω_b Ω_cand` and `synthInitSteps? Ω₀ Ω_cand` at every acceptance exit (`okNow`, `tryPlain?`, `k = 0`) so concrete-entry `Some(&mut x)` loops expand `.symB` across all enum arms (`Some` and `None`) before locking `Ω_inv`.
     2. **Atomic multi-kind cancellation (`cancelMatchingMarkedProjs`, `cancelMatchingMutBorrows`, `cancelMatchingShrBorrows`)** + `collapseElimPlainVal?` + `insideAbs` shared-borrow identity fast-path across `JoinCollapse` and `StateRel`, preventing multi-region enums (`Result<&'a mut A, &'b mut B>`) from stranding a second `(projLoans, projBorrows)` or `(loanShr, borrowShr)` pair inside a merged abstraction.
     3. **Region-preserving enum type recovery (`inferJoinSymBTy`)**: recovers loan regions via linear `O(|Ω|)` frontier-deduplicated `inferLoanRegion?` BFS over `Ω.locals`, `Ω.anons`, and `Ω.abs` so erased `v.ty` regions never clobber multi-region `.symB` loop headers; permits parameter-reborrow `.freshMutLoanAbs` at `(.Local x).step .borrowMut`.
     4. **Hole-targeted `endShrBorHole`, `pickBrkPostReorgStep?`, & `Return` `.symB` enum teardown**: ends dead shared/reserved borrows strictly by hole (never clobbering alphabetically earlier live copies), tears down eligible regionless `A_loop` abstractions on `Break 0`, and expands non-returned `.symB` enum locals at `Return` via `hasNonRetOuterEnvLoan` + `expandSymEnumFallback`.
4. **Signature-Only Residual Borrow Slot Inference & Multi-Hop DAG Outlives Relay (`[AU-1]`, `8a7ea8f..da092e6`; `'static` Region Abstractions Out-of-Scope)**:
   - **Zero `remSlotTys` / `remEdgeSlotTys` annotations on declarations or externs**: `Proofs/Aeneas/Sym/InferRemSlots.lean` infers `remSlotTys` (`whole-slot-first` `eraseAllExact?` multiset subtraction + tuple leaf fallback `subtractSlotTys`) and `remEdgeSlotTys` (Kahn in-degree-0 topological peeling over `outlivesChildrenFor` + reflexive `outlReachableBfs` + `immediateActiveShorts`, cleanly selecting immediate hops on `rustc`/Charon transitively-closed outlives chains `[('0:'1), ('1:'2), ('0:'2)]` and emitting explicit `[]` overrides where needed to block `remEdgeSlotTysFor` fallback) purely from `fd.signature` and `fd.generics.regionsOutlive`.
   - **`DagOutlivesPrep` body-checker hardenings (`da092e6`)**: harvests overwritten `&'0 mut` borrows from `Ω.anons` (`.unnamed u`), performs typed multi-hop relay reborrowing (`reborrowMutBorAbs` + `tryMergeAbsIntoShort?`) across 2+-hop outlives chains, and protects `pipeIdsDag` nested-inner sinks (`*w = &mut *x`) so loans relay into `main_{ρ_pipe}` rather than prematurely cancelling into `A_long`.
   - **Explicit `'static` Region-Abstraction Scope Boundary**: First-class `'static` region abstractions (`staticRegion` / `mkStaticOutAbs` / `Box::leak -> &'static mut T`, currently WIP in `aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/*`) remain **out-of-scope** while the toy theory settles (read-only `GlobalDecl`s / promoted constants continue to use `StaticGlobalEnv` `staticLoans` in §5.2.5 without `'static` `RegionAbs`).
5. **All 6 `BorrowKind`s (`P1-11`, `P2`)**:
   - `Shared` ↦ `borrowShr`; `Mut` and `UniqueImmutable` (`AstLowerExpr.lean:2087`) ↦ `borrowMut`/`borrowRes`; `TwoPhaseMut` ↦ `borrowRes`; `Shallow`/`Fake` ↦ `SymVal.borrowFake` (`ℓ_fake ↦addr p'`, zero `hiLoanShrTok`).
6. **Exact Charon `0.1.340+` `Box<T>` Deref & Shallow `Box::drop` (`containers.llbc`, `P1-3`)**:
   - In real Charon `0.1.340` output (`containers.llbc`), safe `*b` (move, overwrite, or field projection `(*b).f`) lowers to `tmp := UnaryOp(Cast(Other("BoxDerefTransmute")), Copy(b.0)); ... Projection(tmp, Deref)`!
   - `EvalRval` on `Cast(Other("BoxDerefTransmute")) (Copy/Move (b.0))` produces `SymVal.boxDerefPtr b T`, and `ResolvePlace` routes `Projection tmp .Deref` directly through `b`'s `.box` hole (`ownValPlace_box_acc`)!
   - When `*b` is moved out (without `--treat-box-as-builtin`), `b` transitions to `SymVal.box (.bot T)` (owning the `Box` stack pointer + heap `stackSlotTok` + `live_place_pts_uninit` on the heap!), and elaborated MIR emits the 2-statement shallow-drop sequence `tmp := Rvalue.Ref b .Mut; Call(<Box<T, Global> as Drop>::drop, [Move(tmp)], dest)` (`charon/src/transform/resugar/reconstruct_box_drops.rs:29–52`, `R3-P1-2`, `R4-P3-2`)! Because `*b` is `.bot` on entry and `Box::drop` frees the heap block leaving `b` uninitialized (`.bot`), `Box::drop` is **not** an `aeneasPolyFnSpec` `&mut` call: `SymEvalStmtsCharon` matches this 2-statement sequence directly on `b = SymVal.box (.bot T)` (`0`-op `pure ()` in `ITree`, transitioning `b ↦ .bot (Box<T>)`, `tmp ↦ .bot (&mut Box<T>)`, and `dest ↦ .tuple []`) and discharges the call via dedicated **`shallowBoxDropFnSpec`** (§5.2.4; with `box_new_itree lay_T` guarding `lay_T.size > 0`, `R4-P1-3`), whereas full `<Box<T, Global> as Destruct>::drop_glue` on an initialized `SymVal.box v_in` runs `T`'s `drop_glue` on `*b` and then frees the heap allocation!
7. **DST Slices `[T]`, `&[T]`, `&mut [T]`, & `Unsize` (`ValOwnDst.lean`, `P1-4`, `P2`)**:
   - Because `ValOwnFix.lean:505, 684` maps `.Slice` to `False`, `[T]`'s `SemTyInterp` (`isSized = false`) is constructed directly from **`ValOwnDst.ownSlicePlace` / `shrSlicePlace`**.
   - At Layer 3, an active `&mut [T]` local in `LLBCFrame` is stored with **`v_llbc = .borrowRes ℓ`** (`ValOwnFix.lean:506`: owns the 16-byte wide fat pointer `live_place_pts p (.own 1) (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p')` without triggering `evalOwnPlace (.Slice _)`!), while Layer-2 `OwnValLoanFrac` holds `H_[T].ownHiPlace γt p' xs (.slice vs)`! Unsizing `&[T; N] → &[T]` and `&mut [T; N] → &mut [T]` apply `ValOwnDst.shrValPlace_array_to_shrSlicePlace` / `ownValPlace_array_to_ownSlicePlace` directly!
8. **Machine Arithmetic & `OverflowMode` (`P1-8`)**:
   - `Div .Wrap` and `Rem .Wrap` emit **`ITree.ub`** whenever `rhs == 0` or `(signed ∧ lhs == MIN ∧ rhs == -1)`.
9. **`PlaceMention`, `Assert`, and Dual-Path `Statement.Drop` (`P0-E`, `P1-6`, `P2`)**:
   - Both `PlaceMention` and `Drop` check deref-prefix initialization first.
   - For `Drop p fnPtr kind onUnwind`: runs `Reorg` to end loans in `p`; if `kind == .Conditional` and `p` holds `.bot`, 0-op; otherwise invokes **`DropGlueSpec`**, handling **both** monomorphization paths of `AstMonoInst.lean:2044` for generic `T`:
     - When `dropCalleeNeedsDrop? = false` (`TermInst.dropNoop`, e.g. `T = u64`), `ValidHiInst` ties `NoopDestruct` to `[HiPureDrop H_T]` (`H_T.dropItree a = pure ()`), discharging `lcfg_drop_noop` via `DeinitRaw`!
     - When `dropCalleeNeedsDrop? = true` (`TermInst.dropCall`, e.g. `T = Vec<u64>`), `ValidHiInst` supplies `lfn_spec` for `dropGlueFnSpec` on the resolved `drop_glue` callee!
10. **Trait Calls, Pure `Arc<T>` Erasure (Option 2), & Lazy/Literal `'static` Globals (`P0-4`, `P1-2`, `P1-12`, `D6`)**:
   - Recursive `SymTraitRef` dispatches clause/supertrait/item-clause calls via `<Trait>Dict`.
   - **100% Pure `Arc<T> ↦ H_T.HiTy` (`α`) Erasure Under Panic-Allowing Safety (`D6`, Option 2)**: Because `core::mem::forget` / `ManuallyDrop` leaking is permitted in safe Rust and Rust libraries intentionally panic/abort (`TerminationInfo.Abort`) to prevent UB, top-level safety adequacy uses `allowAbort = true` (`TermPost .Abort = True` via `ImportedAdequacy.llbc_verified_program_raw_1step_safety_gen`). Under `TermPost .Abort = True`, `Arc::clone`'s cold `old_size > isize::MAX` `abort_immediate()` path closes immediately against `TermPost .Abort`, so **`Arc<T>` erases 100% purely to `H_T.HiTy` (`α`)** (`Arc::new(x) = pure x`, `Arc::clone(&x) = pure x`, `Arc::deref(&x) = pure x`, `Drop = pure ()`, with **zero** `ArcE` effect or `arcCredit` ghost tickets!).
   - `PlaceKind.Global` and `ConstExprKind.RefGlobal` access `StaticGlobalEnv` (§5.2.5), handling both literal `g.bytes = some bs` globals and lazy `g.initFun? = some fid` globals/promoted constants!

---

## 5. Porting the Logical Relation (`LLBCSharp/IrisWP/*`) Directly onto `LAstWP`

### 5.1 Absorbing `NaPool γt (↑unsyncN)` Directly Into `LFnSpec` — Zero Custom `lfn_wp_mask` Wrapper Needed! (`P0-D`, `P1-1`)

In `CallCoreWP.lean:44–59`, `minirust-lean`'s `lfn_spec` quantifies over arbitrary frame masks `F_frame : CoPset`:
`live_fn_wp pc.env TermPost func (fun args => spec.Pre γt args ∗ NaPool γt F_frame) (fun rv => spec.Post γt rv ∗ NaPool γt F_frame)`.

Rather than introducing a custom `lfn_wp_mask` wrapper (which would require duplicating `AstWP`, `CallWP`, and `Adequacy` bridges), **we place `NaPool γt (↑unsyncN)` directly inside `aeneasPolyFnSpec.Pre` / `Post`, `dropGlueFnSpec.Pre` / `Post`, and `InterpAbsDag` (`P1-1`)**!
- Upon function entry, `live_fn_wp` supplies `( ... ∗ NaPool γt (↑unsyncN) ) ∗ NaPool γt F_frame`. By `NaPool_disjoint` and `NaPool_union` (`InstCtx.lean:65–74`), these combine into **`NaPool γt (↑unsyncN ∪ F_frame)`** (so `↑unsyncN ⊆ ↑unsyncN ∪ F_frame` holds for **every** `F_frame`, including `F_frame = ∅`!), and split back into `NaPool γt (↑unsyncN)` (for `Post`) and `NaPool γt F_frame` (for `live_fn_wp`) upon `Return`!
- At `main` entry (`NaPool γt ⊤`) and `spawn` (`NaPool_alloc` gives `NaPool γt_child ⊤`), `NaPool_split (↑unsyncN ⊆ ⊤)` carves out `NaPool γt (↑unsyncN)` once. Inside `Proofs/LLBC/AstWPCore.lean` (now built & `APPROVE`d!), `last_naPool_split` and `last_naPool_frame` lift `StmtWP.LCfgWP_naPool_frame` (`R3-P2-2`) so `StmtSoundDropAndCall` carves `NaPool γt (↑unsyncN)` out of `LAstWP ... F` at every `Call` and `Drop` site cleanly.
- **Consequence**: **Every** safe function, `unsafe` `ExternFunCharon`, `drop_glue`, and shallow `Box::drop` satisfies `minirust-lean`'s **existing unmasked `lfn_spec`**, plugging straight into `AstWP`, `LAllPolyAndUnsafeSpecs_loeb_split`, `lcfg_drop_precise_call`, and a 35-line local start-wrapper lemma `threadWP_makeStartFunction_of_lfn_spec_sub` (`F := ⊤ \ ↑unsyncN`) in `AeneasAdequacy.lean` (`R3-P1-4`)!

### 5.2 Exact Signatures for `HiInstCtx`, `CharonStateInterp`, `PolyFnITreeModel`, `DropGlueSpec`, & `StaticGlobalEnv`

#### 5.2.1 `HiInstCtx` (Over `SemCtx.empty`), `ValidHiInst`, & Per-Value `Box`-Recursive Substitution (`P0-C`, `P1-5`)

```lean
structure HiInstCtx (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) where
  hiTyArgs  : List (HiTyRel T GF Eff pc)
  constArgs : List Int
  traitArgs : List (HiTraitClauseSpec T GF Eff pc)

def HiInstCtx.toInstCtx (hκ : HiInstCtx T GF Eff pc) : InstCtx T GF pc SemCtx.empty where
  tyArgs    := hκ.hiTyArgs.map (·.semInterp)
  constArgs := hκ.constArgs
  traitArgs := hκ.traitArgs.map (·.clauseSpec)
```
In `Proofs/Aeneas/HiRel/ValSubstByVal.lean` (~150 lines), `ownValPlace_subst_of_val` / `shrValPlace_subst_of_val` induct on `(sizeOf v, aliasFuel)` over `SemCtx.empty`, supporting transparent `Box`-recursive ADTs (`enum List<T> { Nil, Cons(T, Box<List<T>>) }`) across generic call boundaries (`P1-5`).

#### 5.2.2 Linear, Physical-Loan `ShrLoanPool`, & `LLBCFrame`-Coherent Resource Accounting in `CharonStateInterp` (`P0-1`, `P1-4`, `RV1-P0-1..5`, `RV2-P0-1..4`, `RV2-P1-1`)
- **Unique Symbolic Variables, Uniform Erased-ADT Give-Back Slots, & `HiCarrierBridge` (`RV1-P0-5a`, `RV2-P1-1`)**:
  - `HiCarrierBridge (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)` bridges `ctx.carrier τ` (`evalHiCarrier`: `UScalar 64`, `List` arrays, `rightProdType` tuples, `adtCodec`) and `(env.resolve? τ).HiTy` (`((Target.ptrSize T).bytesNat * 8) = 64`, length-subtyped arrays, `FieldHiList.HiTy`, `structHiTyRel`/`enumHiTyRel`) via `rel : ∀ τ H, env.resolve? τ = some H → ctx.carrier τ → H.HiTy → Prop`.
  - **Uniform Erased-ADT Give-Back Slot Type (`RV2-P1-1`, `RV3-P1-1`)**: Both `SymTy.giveBackSlotTy?` (`InferRemSlots.lean:414`) and `combineTupleBackTy` (`SubstInitFinalDagFanout.lean:106`, plus `reconstructFlatBackVal?` at `:484`) return the erased ADT carrier `some (.adt id (rs.map fun _ => .erased) (ts.map SymTy.eraseSlotTy) cs (trs.map SymTraitRef.eraseSlotRegions))` whenever `rs.any (R.contains ·) || !ts'.isEmpty` (and `mergeGiveBackSlot?`, `extractGiveBackSlotFromCarrier?`, `prePackAdtBacks`, and `relayValToSymBAtSlot` all test `(ty.giveBackSlotTy? [r]).isSome` and pack/unpack via `adtCodec`), so borrow-bearing generic ADTs with `rs = []` (`Option<&'a mut T>` including the `None` arm, `Result<&'a mut A, &'b mut B>`, `Pair<&'a mut T>`) have exact give-back slot agreement while preserving `.isSome` / `= none` across all Mode-2 `Sym/Gen/*` theorems.
  - `SymEnvCoherence` ties every `.sym σ τ` in `Ω` (`PartialStateWF.uniqueSym`) to `Γ.Binds σ H a_hi`, `env_exec.vals σ τ = some a_l1`, and `bridge.rel τ H hres a_l1 a_hi`; ties every `.symB σ τ` to `Γ_symB.get? σ = some e` (`EvalSymVal ... e.valSym e.origTy a_l1`); and ties every pinned `S.Pins ℓ_phys H a_hi w u` to its snapshot, yielding total **`CharonStateInterp_evalSymVal_total`**.
- **Combined Layer 2+3 Detached Loan Tokens, Wide-Pointer Slice Unsizing, & `RootLoanMapInj` (`RV1-P0-5b`, `RV2-P0-1`, `RV2-P0-3`)**:
  - `hiLoanMutTok H γt ℓ_phys a := ∃ p v, (ℓ_phys ↦addr p) ∗ H.ownHiPlace γt p a v` and `hiLoanShrTok H γt q ℓ_phys a w u := ∃ p, (ℓ_phys ↦addr p) ∗ H.shrHiPlace γt q p a w u`.
  - **Derived Wide-Loan Slice Unsizing (`RV2-P0-3`, `RV3-P0-3`)**: Because MiniRust `ConstructWidePointer` widens thin `[T; N]` pointer `p_thin` (`L ℓ ↦addr p_thin`, `metadata = none`) to `p_wide` (`metadata = some (.ElementCount N)`) while `EvalRval.unsizeArray{Mut,Shr}` keeps symbolic loan `ℓ`, `OwnValLoanFrac` (`OwnValCore.lean`) at `.ref _ (.slice elemTy) .Shared` and `.Mut` permits a **derived wide physical loan `ℓ_w`** (`ℓ_w = L ℓ` for native slices, or `(ℓ_w ↦addr p_wide)` widening `L ℓ`'s thin `[T; N]` place with 0-step `ValOwnDst` array↔slice reinterpretation), paired with `coerceEndedMutVal` (`(.array elemTy len, .slice _ es)` ↦ `(.array elemTy es)` when `es.length == len`) in `ReorgOne.endMutLoan` and `EvalSymVal.arrayAsSlice` in `SemanticsITreeCore` / `DagOutlivesPrepExpr` so ending `&mut [T]` and copying/returning `&[T]` preserve exact symbolic typing.
  - **`RootLoanMapInj` (Allowing 0-Step Virtual Loan Aliases, `RV2-P0-1`)**: Because 0-step `expandSymRefMut`, `expandSymRefShr`, `reborrowMutBorAbs`, and `reborrowMutLoanAbs` allocate fresh symbolic loans `ℓ_fresh` aliasing the unchanged physical `LLBCVal` loan (`L' ℓ_fresh = L ℓ₀`), `L` is NOT globally injective on all symbolic loans; instead **`RootLoanMapInj`** enforces injectivity of `L` on **physical root loans** (the distinguished root symbolic loans `ℓ_root` of `LocalShrLoanLedger`, `Ω.staticLoans` where `L = id`, and concrete owner-place `.loanMut` roots, plus `ExtMutInNonEndAbs` for external loans). Fresh physical root loans allocate via `loanAddrTok_alloc_cofinite` outside all mapped physical loans.
- **Physical-Loan-Indexed `Qp` Ledger (`InterpAbsEntriesF` + `SymBShrReachableShadowed` + `AliasLoanShadowed`, `RV1-P0-1..2`, `RV2-P0-1..2`)**:
  - **Explicit `AbsEntryFrac` (`RV1-P0-1`)**: `InterpAbsEntriesF env L Γ Γ_symB S γt es (qs : List (Option Qp))` assigns explicit `some q` to every `.borrowShr ℓ _` entry.
  - **`SymHole`-Only `LocalShrLoanLedger`, `RootShrShadowed`, & `StateRelStepWithEnv.splitProjAdt` (`RV2-P0-2c,d`, `RV3-P0-1a`)**: Because `InterpAbsEntry` (`OwnValSplitAbs.lean:885–892`) on an `absHole` `.loanShr ℓ snap` holds only `OwnValLoanFrac ... snap` (never a physical `OwnValPlace`), `endShrLoan` on `absHole` and `absEndSharedLoanDrop` need **zero** physical `LUpd` (`0` `q_ret = 1` obligation), whereas `LocalShrLoanLedger` tracks **only** `SymHole`-hosted physical shared loans (`h.read? Ω = some (.loanShr ℓ_root snap)`). By `CountingWF` (`AtMostOneLoan`), `.loanShr ℓ_root` never appears in `Ω.abs`, so `MergeAbs.shrCancel` stays **100% unrestricted** (preserving `JoinCollapse.lean` Canary 3 `Some(&'0 x)` vs `None`!) while `.borrowShr ℓ_root` in `A_anc` anchors the entire projector/alias DAG (`RootShrShadowed`: every active `.symB σ`, `.projBorrows σ`, and virtual alias `ℓ_v` holding fraction of `L ℓ_root` implies `Ω.containsBorrowShr ℓ_root = true`). Meanwhile, `StateRelStepWithEnv.splitProjAdt` wraps `env.backs A.id` (packing `(.proj σ r)` from `fieldSlotTy` to `adtSlotTy` via `adtCodec` + `mergeGiveBackSlot?` on `.projLoans`, and unpacking `adtSlotTy` to `fieldSlotTy` via `extractGiveBackSlotFromCarrier?` on `.projBorrows`), keeping `splitProjAdtEntry?` unrestricted as well.
  - **Physical-Loan `LocalShrLoanLedger` & `StaticShrLoanReserve` (`RV2-P0-1`, `RV3-P0-1b`)**:
    - *Local physical shared loans `ℓ_phys` (with root symbolic `.loanShr ℓ_root snap`, `L ℓ_root = ℓ_phys`)*: `LocalShrLoanLedger` holds `S.get? ℓ_phys = some e`, return bucket `q_ret : Option Qp`, stored 0-step `.compound` unshare wand, **`optQpVal q_ret + stateShrFracSumPhys Ω Γ_symB L F_loc F_anon F_abs ℓ_phys = 1`** (summing over **all** symbolic loans `ℓ` with `L ℓ = ℓ_phys`), and **`AliasLoanShadowed`** (`∀ ℓ_v ≠ ℓ_root, L ℓ_v = ℓ_phys → stateShrFracSumSym ... ℓ_v = 0 ∨ Ω.containsBorrowShr ℓ_root = true`, excluding `.borrowRes`!). Thus `endShrLoan` (`¬ Ω.containsBorrowShrRes ℓ_root`) gives `q_ret = 1` and `activateResBor` (`¬ Ω.containsBorrowShr ℓ_root`) gives `optQpVal q_ret + q_resBor = 1` to physically unshare `ℓ_phys`, while `endShrLoan` on a virtual alias `ℓ_v` (from `expandSymRefShr`) is a 0-step ghost step!
    - *Static `ℓ ∈ Ω.staticLoans`*: `StaticShrLoanReserve` pins `(w_e, u_e)` once on first materialization and halves `q_res : Qp` on subsequent reads.
- **`LLBCFrame` (`locOwn γf`) Non-Duplication, `SymEval.call` Destination-First Deinit, & `BoxDerefPtrCoherence` (`RV1-P0-4`, `RV2-P0-4`)**:
  - `CharonStateInterp` stores `localPlace ∗ locOwn γf (.alloc id) pty v_llbc ∗ OwnValLoanFrac ...` for `.live v_sym` (opened to `OwnValPlace` via **`lupd_local_ownValPlace_acc`**, with an optional `DropGlueRootSlot` override on local `1` in `M65` pairing `locOwn γf (.alloc id_1) (.RawPtr) (.rawPtr p_target.ptr)` with `(L ptrLoan ↦addr p_target) ∗ H_ty.ownPlace γt p_target v_in_llbc ∗ OwnValLoanFrac ... v_in ty v_in_llbc`, `RV3-P1-2`), `localPlace ∗ locOwn γf (.alloc id) pty .bot` for `.dead` `x = 0 ∨ x ≤ argCount`, `⌜fr.locals.get ⟨mkName x⟩ = none⌝` for `.dead` `x > argCount`, `locOwn γf (.anon u) pty v_llbc ∗ OwnValLoanFrac ...` for `Ω.anons`, and **`BoxDerefPtrCoherence`**.
  - **Destination-First `SymEval.call` Matching MiniRust `prepareForInplacePassingLang` (`RV2-P0-4`)**: In MiniRust (`LangWP.lean:1073, 1173`), `Terminator.Call` evaluates `ret_expr` FIRST and **deinitializes `ret_place` (`deinitLang`) BEFORE `evalArgumentsLang`**. Therefore `SymEval.call` (and `dagPrep_checkStraightStep?` `.Call`) evaluates `dest` first (`let env₀ ← it_dest env`), checks `v_old.hasNoLoansOrBorrows`, and writes `.bot τ_dest` into `h_dest` (`Ω_preArgs`) **before** `EvalOperands ... Ω_preArgs c.args`, matching `AstWPCall.last_call_lfn_{live,uninit}` 1-for-1 with `0` `Proofs/LLBC/` edits!

#### 5.2.3 Associated-Type-Aware `PolyFnITreeModel`, `aeneasPolyFnSpec`, & Partial-Input-Safe `InterpAbsBack` / `InterpAbsDag` (`P1-1`, `P1-4`, `P1-6`, `RV1-P0-3`, `RV2-P0-2`)

On disk (`M21`), backward closures execute as `SlotValMap ctx` transformers (`env.backs`), with `applySlotClosureToMap` guarding **strictly on `if (m firedKey).isSome then pure m`**, stamping `firedKey : BackSlotKey`, and **preserving `inKeys` without erasing them when `outKeys = []`** (`RV2-P0-2a`, `RV3-P0-2`), while `packActiveProjTuple`, `prePackAdtBacks`, and `execEndAbsBack` `childPreStep` **never fabricate missing active sub-slots from stale `a_orig`** (`RV3-P0-2`, writing `(.proj σ r)` / `(.loanInner ℓ r)` iff all active sub-slots are present!) and `CharonStateInterp` tracks `AllFiredInSlots : firedKeysAll ⊆ dom(env_exec.slots)`:

```lean
/-- `SlotValMap`-indexed backward-closure specification (`InterpAbsBack`) with:
    (1) explicit `qs : List (Option Qp)` (`InterpAbsEntriesF`),
    (2) partial-input purity & monotonicity (for stage-1 `f₁ m_in` inside `composeBacks` = `f₁; f₂; f₁` when `A₁`
        waits on `A₂`'s cancelled output key `k`, `RV2-P0-2b`), and
    (3) total-input single-fire `wpWith` wand stamping `firedSet` with `PureRelayEq` post-firing idempotency: -/
noncomputable def InterpAbsBack ...
    (A : RegionAbs) (qs : List (Option Qp))
    (back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)) : IProp GF :=
  iprop(
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries qs ∗
    ∃ (firedSet : List BackSlotKey) (wireIn wireOut : List (BackSlotKey × SymTy)),
      ⌜(∀ m, SlotMapDisjoint m firedSet → ¬ SlotMapHasKeys m (absInKeys A ++ wireIn) →
          ∃ m', PureRelayEq (back m) m' ∧ SlotMapExtends m m' ∧ SlotMapDisjoint m' firedSet)⌝ ∗
      (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF),
        ⌜SlotMapDisjoint m_in firedSet ∧ SlotMapHasKeys m_in (absInKeys A ++ wireIn)⌝ -∗
        NaPool γt (↑unsyncN) -∗
        InterpAbsInEntries env ctx bridge L γt m_in A.entries -∗
        WireInRes env ctx bridge L γt wireIn m_in -∗
        wpWith (MSpecs γt) ⊤ TermPost' (back m_in) (fun m_out =>
          ⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out firedSet ∧
            (∀ m_ext, SlotMapExtends m_out m_ext → PureRelayEq (back m_ext) m_ext)⌝ ∗
          NaPool γt (↑unsyncN) ∗
          InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt m_out A.entries qs ∗
          WireOutRes env ctx bridge L γt wireOut m_out)))
```
- **Whole-DAG `InterpAbsDag`**: Pairs `([∗list] i ↦ A ∈ Ω.abs, InterpAbsBack ... A (F_abs i) (env_exec.backs A.id))` with **`WireSlotBag`** and `AllFiredInSlots`.
- **Upfront 3-File `M47` Decomposition (`OwnStateCore.lean` + `OwnStateAbs.lean` + `OwnState.lean`)**:
  1. `M47a` `IrisWP/OwnStateCore.lean`: `HiCarrierBridge`, `RootLoanMapInj`, `SymBShrReachableShadowed`, `AliasLoanShadowed`, physical-loan `LocalShrLoanLedger` + `StaticShrLoanReserve`, `BoxDerefPtrCoherence`, `OwnLocalSlot`/`OwnAnonSlot`, and `lupd_local_ownValPlace_acc`.
  2. `M47b` `IrisWP/OwnStateAbs.lean`: `InterpAbsInEntry`, `InterpAbsOutEntry`, `WireSlotBag`, partial-input-safe `InterpAbsBack`, `InterpAbsDag`, `InterpAbsBack_composeBacks`, `InterpAbsBack_of_applySlotClosureToMap`, and `InterpAbsDag_endAbs_fire`.
  3. `M47` `IrisWP/OwnState.lean`: `@[irreducible] CharonStateInterp` (+ single-local / single-anon / single-abs / `shrPool` focus lemmas + `CharonStateInterp_evalSymVal_total`) and `LLBC.lfn_spec`-targeted `aeneasPolyFnSpec`, `dropGlueFnSpec`, `shallowBoxDropFnSpec`, and `CalleeSpecsSound`.

#### 5.2.4 Dedicated `DropGlueSpec`, `ShallowBoxDropSpec`, & `FinalSymDropGlue` (`P0-E`, `P1-1`, `P1-6`, `R3-P1-2`, `R4-P3-1`)
- `dropGlueFnSpec pc MSpecs H mk : LFnSpec GF` takes raw pointer `[(.Ptr p.ptr, .Ptr (.Raw mk))]` + `NaPool γt (↑unsyncN)` + `H.ownHiPlace γt p a v` + `wpWith ... (H.dropItree a) Ψ` in `Pre`, and returns `NaPool γt (↑unsyncN)` + `H.deinitPlace p` (`live_place_pts_uninit` for sized `H`, `live_typed_slice_pts_uninit` for unsized `[T]` under `Box<[T]>`, `R4-P3-1`) + `Ψ ()` in `Post`!
- `shallowBoxDropFnSpec pc boxTy innerTy : LFnSpec GF` (for `<Box<T, Global> as Drop>::drop(&mut b)` on moved-out `SymVal.box (.bot T)`, `R3-P1-2`) takes `[(.Ptr p_b.ptr, .Ptr (.Ref .Mutable boxPointee))]` + `NaPool γt (↑unsyncN)` + `live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy ∗ stackSlotTok T id .Heap p_heap.ptr.thin_pointer.addr sz al ∗ live_place_pts_uninit T pc.env p_heap (.own 1) innerTy` in `Pre`, and returns `NaPool γt (↑unsyncN)` + `live_place_pts_uninit T pc.env p_b (.own 1) boxTy` in `Post`!

#### 5.2.5 Lazy & Literal `'static` Globals (`StaticGlobalEnv` Persistent Spine + `Timeless` Vault, `P1-2`, `R3-P1-3`, `R3-P1-4`)
Charon `0.1.340` globals and promoted constants come in two forms (`Lower.lean:3115`):
1. **Compile-time byte literals (`g.bytes = some bs`, `[HiSync H_glob]`, `R3-P1-3`)**: Includes `const`-initialized interior-mutable statics like `static LOCK: SpinMutex<u32> = SpinMutex::new(0);` as well as string/array literals! At startup (`|={⊤}=>`, before `inv_alloc`, so there is **no `▷`**!), we decode and share via `H_glob.hi_share` into `H_glob.shrHiPlace γt₀ 1 p_glob a_glob w_glob u_glob`, and apply **`HiSync.shrHiPlace_split_timeless`** (`R3-P1-3`, `R4-P1-2`) to factor it into **`#Hspine ∗ Hcore 1`**:
   - **`#Hspine` (`Persistent`)** holds all `q`-independent non-`Timeless` invariants (`pcellInv`, `CancelableInvariant.cinv`, `arcInv`, `alloc_info`) **outside** `inv (staticN .@ gid)`!
   - **`Hcore : Qp → IProp GF` (`Fractional` & `∀ q, Timeless (Hcore q)`)** (`live_place_pts (.own q)`, `alloc_alive (.own q)`, `CancelableInvariant.own γ_mtx q`, `arcFrag γ q`) is placed inside `inv (staticN .@ gid) (∃ q_rem : Qp, Hcore q_rem)`!
   Whenever any thread `γt` evaluates `PlaceKind.Global gid` (`0` physical steps!), opening `inv (staticN .@ gid)` strips `▷` from **`Timeless` `Hcore q_rem`** in **0 steps**, splits `q_rem ↦ q_rem.half + q_rem.half`, and recombines `#Hspine ∗ Hcore q_rem.half` (`⊣⊢ H_glob.shrHiPlace γt q_rem.half p_glob a_glob w_glob u_glob`) to mint a genuine fractional `hiLoanShrTok`!
2. **Lazy initializer globals & promoted constants (`g.bytes = none`, `g.initFun? = some fid`)**: Lowered by `Lower.lean:3115` to `(flag, retBuf, STATIC_INIT_LOCK)` and backed by `minirust-lean`'s **`PromotedCacheInv.staticInitLockInv`** (`Proofs/LLBC/IrisExt/PromotedCacheInv.lean:24`), storing `#Hspine` + the `Timeless` `Hcore` vault in `e.P v` once initialized!
   - *Scoping note under `"0 edits to Proofs/LLBC/"` (`R3-P1-4`)*: On disk, `AstLower.lean:1275` (`pf.promotedLocals.isEmpty = true`) and `AstMonoInst.lean:341, 2801` currently omit `splitBlock` hoisted promoted locals, `.staticInitAddr`, and `.builtinCopyClone` for `safeFunIds`. Under strict `0` edits to `Proofs/LLBC/`, `ExternFunCharon` stdlib shims (`Box::new`, `Vec::*`, verified directly on `mfn` via `lfn_wp` + `PromotedCacheInv` without `AstFunLowered`) use lazy promoted constants freely while `safeFunIds` uses literal `g.bytes = some bs` globals and concrete `TraitImpl` calls (or registers an `ExternFunCharon` shim for auto-derived `Clone::clone`); small additive extensions to `AstLower`/`AstMonoInst`/`AstWP` for `splitBlock`, `.staticInitAddr`, and `.builtinCopyClone` can land cleanly once in-flight `Proofs/LLBC/` builds complete.

### 5.3 Core Logical Relation Soundness Theorems (`StmtSoundCharon` & `FnSoundCharon`, `P1-1`, `P1-9`)

```lean
/-- Function-Level Mode-1 Polymorphic Soundness (targeting existing unmasked `lfn_wp` with unified `TermPost : TerminationInfo → IProp GF`!): -/
theorem fn_sound_charon_poly ...
    (hlower : AstFunLowered krate ptrSize pc.bundle fd pf)
    (hbc : BorrowChecksCharonGen krate fd f_poly_itree) :
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hκ : HiInstCtx T GF Eff pc) (hvalid : ValidHiInst krate fd hκ)
        (fnName : FnName) (mfn : MiniRust.Function),
        ⌜tbl.fnOfKey { funId := fd.id, env := hκ.toInstCtx.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn ∧
          LLBC.Poly.AstFunInst T pc.bundle pc.env.prog tbl pf hκ.toInstCtx.monoEnv mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasPolyFnSpec MSpecs TermPost krate fd f_poly_itree hκ hvalid)
```

### 5.4 Dual-Mode Generic Instantiation (`Mode 1: Region-Free {α : Type}` vs `Mode 2: Full Borrow-Bearing Matrix`, `P0-C`, `D4`, `[AU-3]`, `RV2-P1-2`)

From **one single polymorphic certificate `BorrowChecksCharonGen`**:
- **Mode 1 (`hasNoRegions = true`)**: Proved directly in **`M66` (`IrisWP/FnSoundTop.lean`)**, instantiating the single polymorphic `{α₀ ... : Type}` Lean `ITree` function `f_poly_itree` via `HiInstCtx` (`BorrowChecksCharonGen → lfn_wp mfn (aeneasPolyFnSpec ...)`, supporting associated types `I::Item` via dependent `dicts`).
- **Mode 2 (Borrow-Bearing Generic Instantiation Matrix — Porting `aeneas-unsafe` Stages 3, 3b-1..3, 4 & `673ce6a..442334a`; Soundness Separation `RV2-P1-2`)**: Because instantiating a type parameter `T` with a borrow-bearing type (`T = &'2 mut U`) **changes the Layer-1 Lean `ITree` return type** from `fd`'s region-free signature to the region-expanded `substGSymFunSig` (adding backward closures for `'2`), Mode-2 soundness does NOT cram into `fd`'s fixed-signature `aeneasPolyFnSpec`. Instead, `Proofs/Aeneas/Sym/Gen/*` (`M27..M35`) lowers the symbolic borrow-checking derivation to the region-expanded signature `substGSymFunSig`, and `FnSoundTop` (`M66` / `M66b` `FnSoundMode2`) applies `M64`'s `fn_sound_charon_sig` to the lowered `substGSymFunSig`-typed `aeneasMode2FnSpec` (`lfn_wp mfn (aeneasMode2FnSpec ...)`), covering:
  1. **Single- & Multi-Lifetime Fan-Out + Repeated Lifetimes Inside `T` (`ValidTySubstMulti` without `allRegions.Nodup`)**: Supports `T = &'2 mut U`, `(&'2 mut U, &'3 mut V)`, same-lifetime mutable pairs `(&'2 mut U, &'2 mut V)`, mixed `(&'2 mut U, &'2 V)`, shared pairs `(&'2 U, &'2 V)` (0-`HiTy` `.symProj` links under `hasMutSignature = true`), and 3-leaf mixed `((&'2 mut U, &'3 mut V), &'2 mut W)` via `mapRegionDedup`, `substGAbsProjDedup?`, `combineTupleBackTy`, and grouped leaf-abstraction merging (`GenExpandFanoutMerge.lean`).
  2. **Shared-Borrow `&'a U` Lift Under `&'0 mut T` (`Stage 3b-1`)**: Transfers concrete `.borrowShr` leaves linearly into `A_pipe` while conserving `borLeavesFrac` across `splitPendingMutBorrow{,Multi}` (`swap<'0, &'2 U>`, `choose<'0, &'2 U>`, `f_mut2<'0, '1, &'2 U>`).
  3. **Expand-Mode Generic-Calling-Generic Composition (`GenExpandCall.lean`)**: Supports `expandRefMut = true` across `.callSymbolic` and `.mergeAbs` (`MergeAbsGen.projCancel` → `MergeAbs.mutCancel`), verifying compositions like `apply_id_twice<&'2 mut U>`.
  4. **2-Tier Nested Mutable References Inside `T` (`GenNestedTvarTop.lean`)**: Relaxes top-level/tuple type-parameter `flatMut` via `ValidTySubstNested2` (`innerSymOf := id`, lowering `A_{r_tp}` to `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]`) for `T = &'2 mut (&'3 mut U)` on `id<T>` and `pair_swap<T, U>`.
  5. **Borrow-Generalized DAG Externs (`ExternFunCharon.WellFormedDag`, `Stage 3b-2`)**: Supports signature-inferred DAG extern contracts (`ExternFunCharon.stubOfSig` via `InferRemSlots`) for borrow-generalized `core::mem::swap` at `&'a mut U` and `&'a U` (with `'static` `Box::leak` deferred until `'static` region abstractions settle in `aeneas-unsafe`).

---

## 6. Safe + Unsafe Linking (`LinkedCharonCrate`) & End-to-End `RawMachineTrace` Adequacy

### 6.1 External / Unsafe Function Contract (`ExternFunCharon`, `P1-1`)

```lean
structure ExternFunCharon (T : Type) [Target T] (GF : BundledGFunctors)
    [InvGS GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : MiniRust.LLBC.Crate) where
  funId     : MiniRust.LLBC.FunDeclId
  fd        : MiniRust.LLBC.FunDecl
  hfind     : krate.funDecls[funId]? = some (some fd)
  pureShrOk : Bool := true
  fModel    : PolyFnITreeModel Eff krate fd
  hSound    :
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hκ : HiInstCtx T GF Eff pc) (hvalid : ValidHiInst krate fd hκ)
        (fnName : FnName) (mfn : MiniRust.Function),
        ⌜tbl.fnOfKey { funId := funId, env := hκ.toInstCtx.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasPolyFnSpec MSpecs TermPost krate fd fModel hκ hvalid)
```

### 6.2 Exact Certificate Bundle (`makeStartFunction mainName` → `mainFn`) & `RawMachineTrace` Adequacy (`P1-1`, `P1-10`)

Notice (`P1-1`, `R3-P1-4`) how `Monomorphize.lean:6309–6334` sets `prog.start` to the synthetic `.C`-ABI wrapper `makeStartFunction mainName`, which calls the `.Rust`-ABI user entry point `mainFn` (`MainFnAbiOk mainFn`)! Because `Adequacy.threadWP_makeStartFunction_of_main_spec` (`Adequacy.lean:597`) passes `F := ⊤` alongside `mainSpec.Pre`, `Proofs/Aeneas/AeneasAdequacy.lean` includes a 35-line local bridge **`threadWP_makeStartFunction_of_lfn_spec_sub`** (`0` edits to `Adequacy.lean`!) that splits `NaPool γt ⊤ ⊣⊢ NaPool γt (↑unsyncN) ∗ NaPool γt (⊤ \ ↑unsyncN)` via `InstCtx.NaPool_split`, feeds `NaPool γt (↑unsyncN)` into `aeneasPolyFnSpec.Pre`, runs `LCfgWP_adequacy ... (F := ⊤ \ ↑unsyncN)`, and closes into `ImportedAdequacy.llbc_verified_program_no_ub_panic_abort_gen`:

```lean
structure CrateLoweringAndMonoCerts (T : Type) [Target T]
    (krate : MiniRust.LLBC.Crate)
    (bundle : MiniRust.Poly.PolyBundle) (prog : MiniRust.Program)
    (safeFunIds : List MiniRust.LLBC.FunDeclId) where
  oracleValid    : MiniRust.Poly.OracleValid T prog bundle
  polyTysWf      : LLBC.Poly.BundlePolyTysWf T prog bundle
  oracleExact    : ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy T prog bundle declId
  noCycleStubs   : LLBC.Poly.OracleNoCycleStubs bundle
  tbl            : MonoTables
  mainFunId      : MiniRust.LLBC.FunDeclId
  mainName       : FnName
  mainFn         : MiniRust.Function
  hEntry         : krate.entryPoint? = some mainFunId
  hMainKey       : tbl.fnOfKey { funId := mainFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
                     some mainName
  hStartWrap     : prog.functions.get prog.start = some (MiniRust.Poly.makeStartFunction mainName)
  hMainFn        : prog.functions.get mainName = some mainFn
  mainAbiOk      : MainFnAbiOk mainFn
  safeFunLowered : ∀ fid ∈ safeFunIds, ∃ fd pf,
    krate.funDecls[fid]? = some (some fd) ∧
    AstFunLowered krate (Target.ptrSize T).toNat bundle fd pf ∧
    ∀ env fnName mfn,
      tbl.fnOfKey { funId := fid, env } = some fnName →
      prog.functions.get fnName = some mfn →
      LLBC.Poly.AstFunInst T bundle prog tbl pf env mfn

def GlobalAndFnInitResources (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (prog : MiniRust.Program) : IProp GF :=
  iprop(
    listSep (global_init_res T env) prog.globals.entries ∗
    listSep (fn_init_res T env) prog.functions.entries ∗
    ⌜∀ fnName func, prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr⌝ ∗
    listSep (vtable_init_res T env) prog.vtables.entries ∗
    ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
      ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid env vtName vtPtr⌝)

def aeneasTermPost {GF : BundledGFunctors} [InvGS GF] [OutputGS GF]
    (allowAbort : Bool) (ExpectedIO : String → String → Prop) : TerminationInfo → IProp GF
  | .MachineStop | .MemoryLeak =>
    iprop(∀ out err, output_interp out err ={⊤}=∗ ⌜ExpectedIO out err⌝)
  | .Deadlock => iprop(True)
  | .Abort => if allowAbort then iprop(True) else iprop(False)
  | .Ub _ | .IllFormed _ => iprop(False)

/-- **Flagship End-to-End Aeneas-on-MiniRust Safety & Functional Adequacy Theorem (`X86_64`)**:
    Uses a single unified `TermPost := aeneasTermPost allowAbort ExpectedIO : TerminationInfo → IProp GF` across both `wpWith` (over `termE ⊕ₑ Eff`) and `lfn_wp` / `ImportedAdequacy` (zero separate `Φ_panic`!):
    - **Panic-Allowing Mode (`allowAbort = true`, `TermPost .Abort = True`)**:
      • *Library / RustBelt Safety*: Panics (`TermE.term .Abort` from `assert!`, `unwrap()`, slice bounds, `Vec::push` overflow, or `Arc::clone` `abort_immediate`) satisfy `TermPost .Abort = True` immediately, yielding full **No-UB + SC-DRF** raw 1-step `Machine.step` safety via `ImportedAdequacy.llbc_verified_program_raw_1step_safety_gen` AND letting `Arc<T>` erase purely to `α` (`Arc::clone(&x) = pure x`)!
      • *Functional Panic-Freedom*: A user proving `wp (MSpecs γt) ⊤ (main_itree ()) Φ` (`TermPost' := NoErrPost`, i.e. `fun _ => False`) lifts in 1 line via `wpWith_mono_termPost` into `wpWith (MSpecs γt) ⊤ (aeneasTermPost true ExpectedIO) (main_itree ()) ...`, proving `main_itree` never hits `TermE.term .Abort` while still linking cleanly against pure-erased `Arc::clone`!
    - **Strict No-Abort Mode (`allowAbort = false`, `TermPost .Abort = False`)**: Additionally proves `info ≠ .Abort` for crates whose linked `ExternFunCharon` shims satisfy `TermPost`-parametric `hSound`. -/
theorem aeneas_imported_crate_adequacy_x86_64
    {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Crate)
    (bundle : MiniRust.Poly.PolyBundle) (prog : MiniRust.Program)
    (safeFunIds : List MiniRust.LLBC.FunDeclId)
    (hInit : prog.InitOk X86_64 = true)
    (hCerts : CrateLoweringAndMonoCerts X86_64 krate bundle prog safeFunIds)
    (allowAbort : Bool)
    (ExpectedIO : String → String → Prop)
    (main_itree : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (Hverify : ∀ [InvGS GF] [BasicMemGS X86_64 GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx X86_64),
      pc.bundle = bundle → pc.env.prog = prog →
      pc.env.stdout = .Stdout → pc.env.stderr = .Stderr →
      ⊢ NaPool γt ⊤ -∗
        GlobalAndFnInitResources X86_64 pc.env prog -∗
        thread_count 1 -∗ par_lock_count 0 -∗
        output_is .Stdout "" -∗ output_is .Stderr "" -∗
        |={⊤}=>
          ∃ (sglob : StaticGlobalEnv X86_64 GF Eff pc)
            (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
            (lc : LinkedCharonCrate X86_64 GF Eff pc sglob hCerts.tbl
                    (aeneasTermPost allowAbort ExpectedIO) MSpecs krate safeFunIds),
            ⌜lc.mainItree? hCerts.mainFunId = some main_itree⌝ ∗
            sglob.inv ∗
            NaPool γt ⊤ ∗
            lc.AllExternsAndDropsSound ∗
            wpWith (MSpecs γt) ⊤ (aeneasTermPost allowAbort ExpectedIO) (main_itree ())
              (fun () => aeneasTermPost allowAbort ExpectedIO .MachineStop)) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
            info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
          (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out' err') ∨
                info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
              (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)))
```

---

## 7. 84-Module Decomposition (`<= 2,700` Lines/File) & 54-Agent High-Parallelism Orchestration Master Plan

> [!TIP]
> **Zero Contention With `tcb/` or `Proofs/LLBC/`!** Round 69 `tcb/LLBC/{Syntax,Import/Json}.lean` **already** parses all 7 Charon `Region` variants + `RegionBinder`s, and `Proofs/LLBC/{AstWP*,AstTactics,ImportedAdequacy,Showcases/Std*WP}.lean` + `PromotedCacheWP.lean` are **already built and locked**. Because Layer-2 `HiTyRel` owns all container heaps over **`SemCtx.empty`** and `NaPool γt (↑unsyncN)` is absorbed directly into `LFnSpec`, **zero existing files in `tcb/` or `Proofs/LLBC/` are modified during Waves 0–5**!

### 7.1 Why 84 Focused Modules (`1,000–2,650` LOC) Instead of 35 Monoliths
In `aeneas-unsafe/lean-dev/LeanDev/` (`679k` total LOC: `114` files in `IrisWP`, `48` in `Generic`, `16` in `Basic`, `12` in `StateWF`, `18k` LOC in `Elab` + checker utilities), keeping companion files `<= 2,650` lines was essential both for `< 90s` `lean-lsp` incremental response times and for 1-agent-per-file parallel fan-out. Compressing that full feature set into 35 files would push `StmtSound`, `ReorgSound`, `GenExpand`, and `Elab` past `6,000–10,000` lines and serialize provers. Decomposing `Proofs/Aeneas/**` (including `Proofs/Aeneas/Elab/*` inside the existing `Proofs` `lean_lib`, requiring **0** `lakefile.toml` edits) into **84 crisp modules (`~154k` total LOC, every file strictly `<= 2,700` LOC, hard ceiling `<= 3,500` LOC)** across a **6-Wave Interface-First DAG** lets **10–14 MCP-enabled `lean-lsp` worker agents elaborate concurrently in every wave (`54` coordinated agents total)** with zero shared-file edit collisions.

### 7.2 Complete 84-Module Wave-by-Wave DAG & 1-to-1 Agent Ownership Table

| Wave & Barrier | Track | Module IDs & Paths (`Proofs/Aeneas/...`) | Per-File LOC | Assigned Agents | Upstream `.olean` Dependencies |
| :--- | :--- | :--- | :---: | :---: | :--- |
| **Wave 0: Frozen Contracts & Litmus Canary**<br/>*(1.5 – 2.5 hrs wall)* | **0A: Core Contracts** | `M01` `ITree/Effects.lean` (~650)<br/>`M02` `ITree/WeakestPreDefs.lean` (~950)<br/>`M03` `Std/ScalarDefs.lean` (~850)<br/>`M04` `HiRel/HiTyRelDefs.lean` (~1,150)<br/>`M05` `Sym/Syntax.lean` (~1,200)<br/>`M06` `Sym/InferRemSlots.lean` (~950; Kahn BFS signature slot inference)<br/>`M07` `Sym/Holes.lean` (~1,500; `boxDerefPtr`, `ResolvePlace`) | `650 – 1,500` | **7** Interface Architect Provers + **1** Canary Litmus Verifier | `Proofs.LLBC.AstWP` (`M01–M05` 100% parallel; `M06–M07` after `M05`). **Barrier B0**: `lake build` + 3-fn litmus check freezes core defs! |
| **Wave 1: Vertical Stack & Symbolic `LLBC#` Judgments**<br/>*(2.0 – 3.5 hrs wall)* | **1A: `ITree` & `Std`** | `M08` `ITree/WeakestPreLaws.lean` (~1,200)<br/>`M09` `ITree/Tactics.lean` (~900)<br/>`M10` `Std/ScalarOps.lean` (~1,250)<br/>`M11` `Std/AeneasStdBridge.lean` (~950) | `900 – 1,250` | **4** `lean-prover`s | `M01–M03` |
| *(runs concurrently w/ 1A)* | **1B: `HiRel` (`SemCtx.empty`)** | `M12` `HiRel/HiTyRelLaws.lean` (~1,250)<br/>`M13` `HiRel/DeinitRaw.lean` (~1,450)<br/>`M14` `HiRel/ValSubstByVal.lean` (~1,150)<br/>`M15` `HiRel/StructuralAdts.lean` (~1,950)<br/>`M16` `HiRel/BoxAndSliceHiRel.lean` (~1,650) | `1,150 – 1,950` | **5** `lean-prover`s | `M03–M04` + `ValOwnDst` (`M12–M14` parallel → `M15–M16`) |
| *(runs concurrently w/ 1A, 1B)* | **1C: `Sym` Judgments** | `M17` `Sym/State.lean` (~1,350; `inferLoanRegion?` BFS)<br/>`M18` `Sym/Reorg.lean` (~1,850; `splitPendingMutBorrow{,Multi}` `.borrowShr` lift)<br/>`M19` `Sym/StateRelAndJoin.lean` (~2,050; `splitProj*`, `expandSymEnum`)<br/>`M20` `Sym/DagAndSig.lean` (~1,900; `InitSymDag`, `FinalSymDag`, `FinalSymDropGlue`)<br/>`M21` `Sym/SemanticsITree.lean` (~2,450; `SymEvalStmtsCharon`, shallow `Box::drop`, `postReorg`, `BorrowChecksCharonGen`) | `1,350 – 2,450` | **5** `lean-prover`s + **1** Wave-1 `lean-reviewer` | `M05–M07` (`M17` locks first in ~20 min → `M18–M20` parallel → `M21`). **Barrier B1**: `lake build M08..M21`. |
| **Wave 2: Wide Symbolic Fan-Out & Stdlib `HiRel`**<br/>*(2.5 – 4.5 hrs wall; 22 modules in 2 sub-batches of 11)* | **2A: `StateWF`** | `M22` `Sym/StateWF/BasicWF.lean` (~1,600)<br/>`M23` `Sym/StateWF/CountingWF.lean` (~1,850)<br/>`M24` `Sym/StateWF/ReorgWF.lean` (~2,100)<br/>`M25` `Sym/StateWF/StateRelWF.lean` (~2,200)<br/>`M26` `Sym/StateWF/NestedAndDagWF.lean` (~2,350) | `1,600 – 2,350` | **5** `lean-prover`s | `M17–M21` (`M22–M23` → `M24–M26` parallel) |
| *(runs concurrently w/ 2A, 2C, 2D)* | **2B: Mode-2 `Sym/Gen/*`** | `M27` `Sym/Gen/SyntaxAndValid.lean` (~1,600)<br/>`M28` `Sym/Gen/SubstCoreFanout.lean` (~1,950; `mapRegionDedup`, no `Nodup`)<br/>`M29` `Sym/Gen/SubstInstSigFanout.lean` (~2,100)<br/>`M30` `Sym/Gen/SubstReorgFanout.lean` (~2,250)<br/>`M31` `Sym/Gen/SubstStateRelFanout.lean` (~2,100)<br/>`M32` `Sym/Gen/SubstInitFinalDagFanout.lean` (~2,300; `combineTupleBackTy`, 0-`HiTy` links)<br/>`M33` `Sym/Gen/GenExpandFanoutMerge.lean` (~1,550; repeated-lifetime leaf merge)<br/>`M34` `Sym/Gen/GenExpandCall.lean` (~2,150; expand `.callSymbolic` + `.mergeAbs`)<br/>`M35` `Sym/Gen/GenNestedTvarTop.lean` (~2,400; 2-tier `T = &'2 mut (&'3 mut U)`) | `1,550 – 2,400` | **9** `lean-prover`s (batched via `run_workflow`) | `M17–M21` (`M27–M28` lock first → `M29–M35` 7-way parallel!) |
| *(runs concurrently w/ 2A, 2B, 2D)* | **2C: Certified `Sym/Checker/*`** | `M36` `Sym/Checker/JoinCollapse.lean` (~2,100; atomic multi-kind cancel + `inferJoinSymBTy`)<br/>`M37` `Sym/Checker/SolveStateRel.lean` (~2,200; param `.freshMutLoanAbs`, `pickDedupShrBorStep?`)<br/>`M38` `Sym/Checker/LoopAndPostReorg.lean` (~2,050; 4-pass `synthesizeLoopInvariant?`, `endShrBorHole`, `Break 0`/`Return` `.symB` enum teardown)<br/>`M39` `Sym/Checker/DagOutlivesPrep.lean` (~1,650; `Ω.anons` harvest, 2-hop relay, `pipeIdsDag` sink routing, `checkBorrowChecksCharon`) | `1,650 – 2,200` | **4** `lean-prover`s | `M17–M21` |
| *(runs concurrently w/ 2A–2C)* | **2D: Container `HiRel`** | `M40` `Stdlib/PromotedCache4.lean` (~1,500; 4-cache `LAYOUT`/`ZST`/`isize`/`usize`)<br/>`M41` `Stdlib/VecHiRel.lean` (~1,850; `ShrWit`-indexed `vecOwnRel`/`vecShrRel`, ZST + non-ZST)<br/>`M42` `Stdlib/CellAndArcHiRel.lean` (~1,900; `cellHiTyRel` + pure-erased `arcHiTyRel`)<br/>`M43` `Stdlib/SpinMutexHiRel.lean` (~1,850; non-cancelling `SpinMutex` + outer `hiDerefTok`) | `1,500 – 1,900` | **4** `lean-prover`s + **1** Wave-2 `lean-reviewer` | `M08–M16` + `Std*WP` + `PromotedCacheWP` (can start even before 1C finishes!). **Barrier B2**: `lake build M22..M43`. |
| **Wave 3: Logical Relation (`IrisWP/*` → `LAstWP`)**<br/>*(4.5 – 8.0 hrs wall)* | **3A: State & Global Contract** | `M44` `IrisWP/OwnVal.lean` (~2,200; sealed `OwnValLoanFrac`, `hiLoan*Tok`, `&mut [T]` `.borrowRes`)<br/>`M45` `IrisWP/OwnValSplit.lean` (~2,050; shared reborrow & `OwnValSplitProj`)<br/>`M46` `IrisWP/StaticGlobals.lean` (~1,400; `#Hspine` + `Timeless` `Hcore` vault + `PromotedCache4`)<br/>`M47` `IrisWP/OwnState.lean` (~2,450; sealed `CharonStateInterp`, `InterpAbsDag`, `aeneasPolyFnSpec`) | `1,400 – 2,450` | **4** Senior Soundness Provers | `M08–M26` (`M44` + `M46` parallel → `M45` + `M47`). **Sub-Barrier B3a**: `lake build M44..M47` unlocks **both** 3B and Wave 4! |
| *(11-way parallel fan-out after B3a)* | **3B: `Reorg`, `StateRel`, & `Expr` Soundness** | `M48` `IrisWP/ReorgSoundBorrows.lean` (~2,100)<br/>`M49` `IrisWP/ReorgSoundExpandRef.lean` (~1,950)<br/>`M50` `IrisWP/ReorgSoundSplitPending.lean` (~2,350)<br/>`M51` `IrisWP/ReorgSoundEndAbsFlat.lean` (~2,100)<br/>`M52` `IrisWP/ReorgSoundEndAbsDag.lean` (~2,400)<br/>`M53` `IrisWP/StateRelSoundToAbs.lean` (~2,050)<br/>`M54` `IrisWP/StateRelSoundMerge.lean` (~2,250)<br/>`M55` `IrisWP/StateRelSoundSplitProj.lean` (~1,950)<br/>`M56` `IrisWP/StateRelSoundJoin.lean` (~2,200)<br/>`M57` `IrisWP/EvalPlaceAndOpSound.lean` (~2,100)<br/>`M58` `IrisWP/EvalRvalSound.lean` (~2,250) | `1,950 – 2,400` | **11** `lean-prover`s + **1** Wave-3B `lean-reviewer` | `M44–M47` (all **11** modules elaborate 100% independently in parallel!). **Sub-Barrier B3b**: `lake build M48..M58`. |
| *(8-way parallel fan-out after B3b)* | **3C: `StmtSound` & `FnSound`** | `M59` `IrisWP/StmtSoundBasic.lean` (~2,150)<br/>`M60` `IrisWP/StmtSoundControl.lean` (~2,350; enum `Switch` + `.tau`-`Loop`)<br/>`M61` `IrisWP/StmtSoundDrop.lean` (~2,100; dual-path `Drop` + shallow `Box::drop`)<br/>`M62` `IrisWP/StmtSoundCallFlat.lean` (~2,250)<br/>`M63` `IrisWP/StmtSoundCallDag.lean` (~2,600; DAG + trait-dict calls)<br/>`M64` `IrisWP/FnSoundInitAndFinal.lean` (~2,350)<br/>`M65` `IrisWP/FnSoundDropGlue.lean` (~1,850)<br/>`M66` `IrisWP/FnSoundTop.lean` (~2,200; Mode 1 + Mode 2 `M27..M35` → unmasked `lfn_wp`) | `1,850 – 2,600` | **8** `lean-prover`s + **1** Wave-3C `lean-reviewer` | `M48–M58` (`M59–M65` 7-way parallel → `M66`). **Barrier B3c**: `lake build M59..M66`. |
| **Wave 4: Stdlib `ExternFunCharon` WPs & `#aeneas_*` Frontend**<br/>*(2.5 – 4.0 hrs wall; overlaps Wave 3B/3C!)* | **4A: Stdlib & DropGlue WPs** | `M67` `Stdlib/BoxOpsWP.lean` (~1,850; `Box::{new,drop,drop_glue}`)<br/>`M68` `Stdlib/MemAndSliceOpsWP.lean` (~2,150; `mem::replace`, `WellFormedDag` `mem::swap`, slices)<br/>`M69` `Stdlib/VecCoreWP.lean` (~2,100)<br/>`M70` `Stdlib/VecGrowAndPushWP.lean` (~2,450; `grow_amortized` + `vecPushSafeBound` + `memcpy`)<br/>`M71` `Stdlib/VecPopIndexDropWP.lean` (~2,200)<br/>`M72` `Stdlib/CellAndArcOpsWP.lean` (~2,150; `Cell` + pure-erased `Arc`)<br/>`M73` `Stdlib/SpinMutexOpsWP.lean` (~2,200; `#![no_std]` `SpinMutex` + `SpinMutexGuard`) | `1,850 – 2,450` | **7** `lean-prover`s | `M40–M47` + `Std*WP` (starts immediately after Sub-Barrier **B3a**, overlapping 3B & 3C!) |
| *(runs concurrently w/ 4A & 3B/3C)* | **4B: `Proofs/Aeneas/Elab/*` Meta** | `M74` `Elab/GenTypes.lean` (~2,050; `#aeneas_gen_types`)<br/>`M75` `Elab/TranslateExprAndBody.lean` (~2,250)<br/>`M76` `Elab/TranslateDagAndLoops.lean` (~2,100; `InferRemSlots` + enum-borrow loops)<br/>`M77` `Elab/CompileCrateCmd.lean` (~1,650; `#aeneas_compile_crate`) | `1,650 – 2,250` | **4** Meta/Elab Engineers + **1** Wave-4 `lean-reviewer` | `M36–M39` (`M74–M76` start right after **B2**, `M77` wires `M66` after **B3c**!). **Barrier B4**: `lake build M67..M77`. |
| **Wave 5: Linking, Adequacy, 4 Real-Charon Showcases & 3-Axiom Gate**<br/>*(2.0 – 3.5 hrs wall)* | **5A: Linking & Adequacy**<br/>**5B: End-to-End Showcases** | `M78` `LinkedCrate.lean` (~1,850)<br/>`M79` `AeneasAdequacy.lean` (~1,250)<br/>`M80` `Showcases/PureBorrowsAndEnumLoops.lean` (~1,400; `Option<&mut T>` loops + 2-hop DAG relay)<br/>`M81` `Showcases/GenericBorrowMatrix.lean` (~1,550; Mode-1 + Mode-2 repeated lifetimes, `apply_id_twice<&mut U>`, `&mut &mut`, `&U` lift, `mem::swap`)<br/>`M82` `Showcases/VecAndRecursiveTree.lean` (~1,550; `Vec<T>`, `Vec<()>`, recursive `Node`)<br/>`M83` `Showcases/CellArcSpinMutexCrate.lean` (~1,600; `Cell`, pure `Arc`, `static LOCK: SpinMutex`)<br/>`M84` `Proofs/Aeneas.lean` (~150; umbrella root) | `150 – 1,850` | **6** `lean-prover`s (`max_concurrency = 4` on `import_llbc` crates) + **1** Final Adversarial & 3-Axiom Auditor | `M66–M77` (`M78 → M79` lock in ~45 min → `M80–M83` 4-way parallel → `M84`). **Final Gate**: `lake build Proofs.Aeneas` + `#print axioms` = `[propext, Classical.choice, Quot.sound]`. |
| **Total** | **84 focused modules (`0` `tcb/` or `Proofs/LLBC/` edits)** | **~154k LOC** (`avg ~1,830` LOC/file; **max `2,650` LOC** `<= 3,500` cap) | **150 – 2,650** | **54 coordinated agents** (reused/rotated across waves with fresh 0-token contexts) | **Calibrated Wall-Clock: ~15 – 26 hrs** (vs ~110–190 hrs active proof-hours). |

### 7.3 Technical Risk Matrix & Mitigations

| Risk | Severity | Likelihood | Concrete Mitigation Built Into Final Plan |
| :--- | :--- | :--- | :--- |
| **`whnf` 200k-heartbeat timeouts on `[∗list]` / `CharonStateInterp` unfoldings** | High | High (if unsealed) | Seal `CharonStateInterp`, `OwnValLoanFrac`, `vecOwnRel`, `vecShrRel` with explicit `*_unfold` lemmas; extract single-element step lemmas and use `bigSepL_mono` / `Eq.mp` structural head-matching (never `maxHeartbeats`). |
| **Machine OOM or `.lake/build` lock corruption under ~50 worker agents** | Critical | Certain if unthrottled | Throttle active `lean-lsp` elaboration to **`max_concurrency = 10–12`** (`~35–48 GB` total RSS) on non-`import_llbc` waves and **`max_concurrency = 3–4`** on `import_llbc` Showcase waves via `advanced.parallel`; enforce **single-writer `.lake/build`** (only Coordinator runs `lake build` at wave barriers `B0..B5`). |
| **Cross-agent interface drift fanning out to 10+ downstream provers** | High | Medium | **Wave-0 Frozen Contracts + Litmus Canary (`B0`) & `B3a` State-Contract Canary**: zero `sorry` inside any `def`/`structure`/`inductive`, sanity-tested on 3 concrete litmus functions before wide fan-out. |
| **Charon `0.1.341` `ub_checks = true` 4-cache `PromotedCache` & `Box` MIR quirks** | Medium | High | Already solved in `Showcases/GenericsAndContainersBoxShims.lean` and `UnsafeCellAndArcImportedArc.lean`; packaged once in `M40` `Stdlib/PromotedCache4.lean` and `SymVal.boxDerefPtr` + `shallowBoxDropFnSpec`. |
| **Kernel reduction blowup on `import_llbc` crates (> 500 functions)** | High | Certain if $O(N^2)$ scans | Use single-pass `bundle.polyTypes.toList` `O(N)` scanners, `Kernel.whnf`-extracted `StructuredBody` / `MiniRust.Function` command macros (`compile := false`-safe), and linear certificate validators (`by decide` / `by cbv`). |

---

## 8. Resolved Architectural Decisions (`D1–D6` Locked In by User + Review-Loop Refinements)

All six core design decisions have been reviewed and **locked in by the user**:

1. **`D1` (`ITree` Foundation) — LOCKED IN: Option A (`Coinductive.ITree` + Native `termE` / `TermPost` `wpWith`)**:
   - Reuse upstream `_root_.ITree.ITree` (`Coinductive.ITree`) over `minirust-lean`'s native `termE` (`I := TerminationInfo`, `O _ := PEmpty` from `Proofs/MiniRust/Iris/ITreeBase.lean:85`) with greatest-fixpoint `wpWith MSpecs M TermPost t Φ` (`.tau` emits `|={M}=> ▷`, `TermE.term info` emits `|={M}=> TermPost info`), `.tau`-guarded `ITree.loop`, `wpi_to_wpWith`, and `liftAeneasResult` — eliminating `LeanDev`'s ad-hoc `BaseE` and `Φ_panic` completely!
2. **`D2` (Layer-1 Machine Integers & Aeneas Library Reuse) — LOCKED IN: Option A (`Aeneas.Std` Scalars on `v4.36.0`)**:
   - Reuse `Aeneas.Std`'s `BitVec`-backed bounded scalar types (`U8..U128`, `Usize`, `I8..I128`, `Isize`) and `scalar_tac` / `agrind` / `@[step]` ecosystem on shared toolchain `leanprover/lean4:v4.36.0` (with `mathlib`-free target-fixed 64-bit `Usize64`/`Isize64` in `minirust-lean/Proofs/Aeneas/Std/Scalar.lean` and zero-cost `aeneas-minirust` bridge to `Aeneas.Std`). Ensure `divWrap` / `remWrap` emit `ITree.ub` on `rhs == 0` or signed `MIN / -1` (`P1-8`).
3. **`D3` (`Vec<T>` & `Vec::push` Model) — LOCKED IN: Option A (`Vec<T> ↦ List α` with Deterministic Capacity-Overflow Panic)**:
   - Model `Vec<T>` as `List α` (with zero-cost coercion from `Aeneas.Std.alloc.vec.Vec α`), separate ZST `cap = 0` from non-ZST `len ≤ cap` (`P0-4`), and guard `vec_push_itree lay_T xs x` by `RawVec::grow_amortized`'s exact safe bound `vecPushSafeBound lay_T xs.length`, emitting deterministic `ITree.panic` above that bound (`P0-G`).
4. **`D4` (Generic Translation & Borrow Checking) — LOCKED IN: Option A (Single-Pass Polymorphic `BorrowChecksCharonGen`)**:
   - Verify generic safe functions once via `BorrowChecksCharonGen`: Mode 1 (`hasNoRegions = true`) directly instantiates the single `{α : Type}` Lean `ITree` function via `HiInstCtx` (threading `dicts` into `ParamTuple`/`ReturnAndBackTuple` for associated types `I::Item`, `P1-6`); Mode 2 (borrow-bearing `T = &'a mut U`, `SpinMutexGuard<'a, U>`) synthesizes the region-expanded `ITree` signature from the **same** `BorrowChecksCharonGen` certificate (`P0-C`).
5. **`D5` (Container Heap & `ValShare.lean` Interaction) — LOCKED IN: Zero `Proofs/LLBC/` Patches Needed via Non-Persistent Layer-2 `HiTyRel` + `SemCtx.empty`**:
   - `Vec<T>` at Layer 3 (`ValOwn` with `SemCtx.empty`) is the structural 24-byte `(ptr, cap, len)` tuple, while Layer 2 `HiTyRel` owns the heap buffer and elements via linear `ownRel`, decoded `hiOwnVal` (`P0-2`), and `ShrWit`-indexed fractional `shrRel q` (`P0-1`, `0`-step `hi_share` / `hi_unshare`). Absorbing `NaPool γt (↑unsyncN)` directly into `LFnSpec` (`P1-1`) leaves `Proofs/LLBC/` **100% untouched**!
6. **`D6` (Panic/Abort Semantics & Pure `Arc<T>` Erasure) — LOCKED IN: `panic = abort` via Unified `TermPost : TerminationInfo → IProp GF` (`termE`) & Option 2 Pure `Arc<T> ↦ α`**:
   - Extract with `-C panic=abort` (`P0-3`) and use the single unified `TermPost : TerminationInfo → IProp GF` across `wpWith` (`termE ⊕ₑ Eff`), `LAstWP`, `lfn_wp`, and `ImportedAdequacy` (`TermE.term (.Ub msg)` is **always** `False` in `aeneasTermPost`!).
   - With `allowAbort = true` (`TermPost .Abort = True`), panicking/aborting (`TermE.term .Abort`) is **safe** (crucial for Rust libraries that panic to avoid UB, routed through `ImportedAdequacy.llbc_verified_program_raw_1step_safety_gen`), **`Arc<T>` erases 100% purely to `H_T.HiTy` (`α`)** (`Arc::clone(&x) = pure x`, zero `ArcE`/`arcCredit` overhead!), and functional sub-proofs that prove strict panic-freedom (`wp MSpecs ⊤ t Φ := wpWith MSpecs ⊤ NoErrPost t Φ`) lift into `TermPost` in 1 line via `wpWith_mono_termPost`! (`allowAbort = false` remains available as a strict `info ≠ .Abort` corollary for `Arc`-free crates.)

---

## 9. Multi-Agent Coordination Protocol for ~50+ Worker Agents (`lean-lsp` MCP + `run_workflow` + Single-Writer `.lake/build`)

Scaling Lean 4 separation-logic verification to **~50+ worker agents** in a single repository requires strict mechanical enforcement of five coordination invariants so agents never lose `lean-lsp` MCP access, never corrupt `.lake/build`, never OOM the host machine, and never thrash on upstream definitions.

### 9.1 Orchestration Topology: Why `run_workflow` + MCP Subagents (NEVER `swarm`)
1. **Strict Ban on `swarm(action="add")` for Lean Provers**: Jetski's native `swarm` hardcodes `Mcp: {InheritUser: false}`, stripping `lean-lsp` (`call_mcp_tool`) from every worker. Every agent touching Lean code **must** be spawned via **`run_workflow`** (`agent(..., type_name="hydrogen-high-oq", workspace="inherit")`, pinned to OneQuota `"Gemini 4 Hydrogen (2-High, OneQuota)"` via `~/.gemini/config/agents/hydrogen-high-oq/agent.json` with `disable_model_selection: true` and `mcp.inherit_user: true`) or **`invoke_subagent`** (`hydrogen-high-oq` / `lean-reviewer`), all of which inherit `lean-lsp` MCP automatically.
2. **3-Tier 54-Agent Command Hierarchy**:
   - **Tier 0 — Central Build & Wave Coordinator (`1` agent, main session)**: Exclusively owns `.lake/build` (`timeout 300 lake build ...` at barriers `B0..B5`), launches per-wave `run_workflow` scripts stored in `<appDataDir>/brain/<conversation-id>/scratch/wave_<k>_workflow.py`, arbitrates any cross-file interface change requests, and tracks the 84-module manifest.
   - **Tier 1 — Wave Interface Architects & Litmus Canary (`7` agents in Wave 0 / `B3a`)**: Author the frozen definition/signature contracts (`M01–M07` and `M44–M47`, containing **zero `sorry` in any `def`/`structure`/`inductive`**) and run a fast Canary verification on 3 concrete litmus functions (`id_u64`, `choose_outlives<'a, 'b>`, `option_mut_loop<'a>`) **before** 11–16 downstream provers fan out.
   - **Tier 2 — Disjoint-File Leaf `lean-prover` Fleet (`40` fresh 0-token worker instances across Waves 1–5) + Continuous Read-Only `lean-reviewer`s (`6` auditors)**:
     - Executed via `from advanced import parallel` with **`parallel(wave_specs, run_module_prover, max_concurrency=10, return_exceptions=True)`** (`max_concurrency=4` on `import_llbc` Showcase Wave 5B).
     - Why `advanced.parallel(..., return_exceptions=True)` is mandatory: base `parallel()` cancels all 11 sibling provers if 1 prover raises or hits an upstream spec edge case, whereas `advanced.parallel(..., return_exceptions=True)` lets all 10 healthy modules finish and lock `.olean`s while isolating any single blocked module for targeted fixup!
     - Why fresh 0-token per-module workers win: each worker owns **one `1,000–2,650`-line file** from a clean 0-token context window, finishing well under `~350k` tokens without ever hitting 950k-token context compaction lag.

### 9.2 Ironclad File-Ownership, Memory, & `.lake/build` Rules Propagated Into Every Worker Brief
1. **Strict 1-Agent-1-File Write Lock**: Every worker prompt explicitly names its **single writable target path** (`M<XX>`) and lists its upstream read-only imports. Editing any upstream or sibling `.lean` file is strictly forbidden; if a worker discovers a genuinely missing upstream lemma or guard, it returns `{"status": "NEEDS_UPSTREAM", "upstream_module": "...", "requested_signature": "..."}` via `finish` so the Coordinator applies it once at the wave barrier.
2. **Single-Writer `.lake/build` Barrier**: **No worker agent ever executes `lake build` or `lake env lean`.** Workers check 100% of their edits via `call_mcp_tool(ServerName="lean-lsp", ToolName="lean_diagnostic_messages", ...)` (using narrow `start_line`/`end_line` windows during iteration, then one full-file `lean_diagnostic_messages` pass reporting `partial: false, success: true, items: []` before calling `finish`). Between waves (`B0`, `B1`, `B2`, `B3a`, `B3b`, `B3c`, `B4`, `B5`), when **zero** `lean-lsp` edits are in flight, the Coordinator runs serialized `timeout 300 lake build` batches to lock `.olean`s on disk so the next wave's `lean-lsp` servers start in `< 2s`.
3. **Host RAM & `import_llbc` Guardrail**:
   - At `max_concurrency = 10–12` on pure/Iris modules (`M01–M79`, ~3.5 GB RSS per `lean` server), peak RAM stays safely within `~38–45 GB`.
   - On `import_llbc` Showcase crates (`M80–M83`, ~18–25 GB RSS if elaborating `import_llbc`), isolate `import_llbc` into thin `<Crate>Defs.lean` companions compiled **once** via serialized `lake build` by the Coordinator, and forbid workers from ever opening `*Defs.lean` in `lean-lsp` (`max_concurrency = 4` on the proof modules consuming prebuilt `*Defs.olean`s).
4. **Two-Phase Proof Discipline & Continuous Parallel Review (`lean_proof_workflow.md` Rules 2 & 3)**:
   - Every completed module must satisfy: **`<= 3,500` lines** (`target <= 2,700`), **`0` errors & `0` warnings**, and **zero** `sorry`, `admit`, custom `axiom`, `unsafe` (`unsafeCast`/`mkSorry`), `bv_decide`, `native_decide` (`decide +kernel` only), `set_option maxHeartbeats`, `set_option maxRecDepth`, or `cbv.maxSteps`.
   - As soon as Barrier `B_k` locks Wave `k`'s `.olean`s, a read-only `lean-reviewer` audits Wave `k`'s files **in parallel** while Wave `k+1` provers elaborate (zero critical-path review latency!).

### 9.3 Standard `run_workflow` Wave-Execution Template (`scratch/run_aeneas_wave.py`)

```python
from advanced import parallel

MODULE_SCHEMA = {
    "type": "object",
    "properties": {
        "module": {"type": "string"},
        "status": {"type": "string", "enum": ["CLEAN", "NEEDS_UPSTREAM"]},
        "lines": {"type": "integer"},
        "exports": {"type": "array", "items": {"type": "string"}},
        "upstream_request": {"type": "string"},
    },
    "required": ["module", "status", "lines", "exports"],
}

def spawn_module_prover(spec):
    return agent(
        prompt=spec["brief"],   # Includes exact target file, imports, required signatures, and lean-lsp rules
        schema=MODULE_SCHEMA,
        role=f"{spec['id']} {spec['short_name']}",
        type_name="hydrogen-high-oq",   # Pinned to Gemini 4 Hydrogen (2-High, OneQuota) + lean-lsp MCP
        workspace="inherit",
    )

phase(args["wave_name"])
results = await parallel(
    args["modules"],
    spawn_module_prover,
    max_concurrency=args.get("max_concurrency", 10),
    return_exceptions=True,
)
for spec, res in zip(args["modules"], results):
    log(f"{spec['id']} ({spec['path']}): {res}")
```

### 9.4 Calibrated Active vs. Wall-Clock Convergence Schedule (`lean_proof_workflow.md` Rule 4)

- **Mechanical / Settled-Invariant Porting Waves (`Wave 0`, `Wave 1`, `Wave 2`, `Wave 4`, `Wave 5` — `61` modules)**:
  - Active proof time: **~48 – 82 agent-hours** (`~45–80 min` per `1,500–2,400`-line file).
  - Wall-clock with `10–12` concurrent `lean-lsp` workers + serialized `.olean` barriers: **~8.5 – 14.0 hours**.
- **First-Time Semantic-Model / Soundness Wave (`Wave 3` `IrisWP/*` → `LAstWP` — `23` modules)**:
  - Applying the mandatory **3–5× first-time soundness multiplier** plus an explicit tail budget for **`4–8` upstream guard/lemma round-trips** (`~15–20 min` each across `B3a`/`B3b`/`B3c`):
  - Active proof time: **~55 – 98 agent-hours**.
  - Wall-clock across `3A` (4-way) → `3B` (11-way, overlapped with Wave 4!) → `3C` (8-way): **~6.5 – 12.0 hours**.
- **Total End-to-End Port Convergence (`M01..M84` + `Proofs.Aeneas` 3-Axiom Gate)**:
  - **P50 – P90 Active Agent-Hours**: **~103 – 180 agent-hours** across 54 fresh-context agents.
  - **P50 – P90 Wall-Clock Time**: **~15 – 26 hours** (comfortably converging within **1–2 days** of continuous orchestrated execution).
