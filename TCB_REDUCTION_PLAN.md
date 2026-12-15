# TCB Audit & Reduction Plan (`minirust-lean-importer`)

Baseline commit: `d539838` (`importer-audit` branch)

---

## 1. Baseline TCB Measurement

### Counting Rules
1. **Definitions only:** Count non-blank, non-comment code lines belonging to Lean definitions (`def`, `abbrev`, `structure`, `inductive`, `coinductive`, `class`, `instance`, `deriving instance`, `syntax`, `elab`, `notation`). Exclude blank lines, line/block comments (`--`, `/- ... -/`), module/structural directives (`import`, `namespace`, `section`, `mutual`, `end`, `open`, `export`), `theorem`/`lemma` declarations and their proof bodies, and `#guard`/`#eval`/`#check` tests.
2. **Equivalent definitions:** When two definitions have a machine-checked equivalence proof (`=` or `↔`), count only the simpler one.

### Component Summary (`HEAD = d539838`)

| Component | Files | Raw Lines | Blank / Comments | Module Boilerplate | `theorem` + `#guard` | Raw Definition LoC | Equiv.-Def Dedup (`=` / `↔`) | **Verified TCB LoC** | *(excl. `decreasing_by`)* |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **MiniRust** (`Specr` + `MiniRustSpec`) | 24 | 7,170 | 1,217 | 314 | 154 + 79 | 5,406 | −26 | **5,380** (10.6%) | *5,271* |
| ↳ *`tcb/Specr*`* | *5* | *1,109* | *310* | *39* | *101 + 60* | *599* | *0* | ***599*** | *598* |
| ↳ *`tcb/MiniRustSpec*`* | *19* | *6,061* | *907* | *275* | *53 + 19* | *4,807* | *−26* | ***4,781*** | *4,673* |
| **LLBC** (`tcb/LLBC*`) | 7 | 20,560 | 1,360 | 127 | 0 + 0 | 19,073 | 0 | **19,073** (37.5%) | *19,073* |
| **PolyMiniRust** (`Syntax`, `HasRepr`) | 3 | 15,289 | 893 | 108 | 0 + 0 | 14,288 | 0 | **14,288** (28.1%) | *14,272* |
| **Monomorphization** (`Monomorphize`) | 1 | 12,829 | 687 | 80 | 0 + 0 | 12,062 | 0 | **12,062** (23.7%) | *12,062* |
| **Total TCB** | **35** | **55,848** | **4,157** | **629** | **154 + 79** | **50,829** | **−26** | **50,803** (100%) | ***50,678*** |
| **Non-MiniRust TCB** | **11** | **48,678** | **2,940** | **315** | **0 + 0** | **45,423** | **0** | **45,423** (89.4%) | ***45,407*** |

### Per-File Breakdown of the Non-MiniRust TCB (45,423 Definition LoC)

* **LLBC (`19,073` def LoC):**
  * `tcb/LLBC/Syntax.lean`: **1,321** def (1,557 raw) — Charon LLBC AST
  * `tcb/LLBC/Import/Json.lean`: **4,619** def (4,971 raw) — `.llbc` JSON deserializer (incl. 1,483 LoC of De Bruijn region-binder dedup/canonicalization and 322 LoC of const/global byte serialization)
  * `tcb/LLBC/Import/Destructure.lean`: **166** def (205 raw) — structured LLBC → flat CFG
  * `tcb/LLBC/Import/Oracle.lean`: **5,374** def (5,812 raw) — `LayoutOracle` synthesis & polymorphic `Freeze`/`Unpin`/`UnsafeUnpin` rule inference
  * `tcb/LLBC/Import/Lower.lean`: **7,121** def (7,416 raw) — LLBC → `PolyBundle` lowering, `core`/`std` intrinsic/shim synthesis (`synthesizeFunction` 1,304 LoC), and `DiscriminantKind` trait-impl synthesis (`synthesizeDiscriminantIntTraitImpls` 946 LoC)
  * `tcb/LLBC/Import/Meta.lean`: **472** def (593 raw) — `ToExpr` reflection & `import_llbc` elaborator (`tcb/LLBC.lean` has 0 def)
* **PolyMiniRust (`14,288` def LoC):**
  * `tcb/PolyMiniRust/Syntax.lean`: **2,136** def (2,576 raw) — `PolyBundle` & `OracleEntry` AST (`tcb/PolyMiniRust.lean` has 0 def)
  * `tcb/PolyMiniRust/HasRepr.lean`: **12,152** def (12,710 raw) — `1,132` LoC core `#[repr]`/`PointeeInfo` spec + `11,020` LoC `OracleEntry` re-verifier
* **Monomorphization (`12,062` def LoC):**
  * `tcb/PolyMiniRust/Monomorphize.lean`: **12,062** def (12,829 raw) — polymorphic type/const/niche/nominal-key evaluator (~5,100 LoC), static initializer dependency & cyclic-taint analysis (~1,310 LoC), function/special-op instantiation (~1,480 LoC), vtable/dyn-trampoline synthesis (~490 LoC), and driver/helpers

*(Equivalence-dedup audit notes: `BasicMemory.isDereferenceable` [−16], `TreeBorrowsMemory.dereferenceable` [−4], and `Permission{Unprot,Prot}.preventsDeallocation` [−6] in `MiniRustSpec` have proved `=`/`↔` equivalences and are deduplicated. Fast fuel-bounded checkers `checkProgramWfFuel` / `checkBundleOracleFuel` [~2,990 raw lines in `Proofs/PolyMiniRust/Proofs.lean`], `FastBasicMem`, and `Run.lean` already live outside `tcb/`.)*

---

## 2. Diagnosis: Why the Non-MiniRust TCB Grew to 45.4K LoC

### 2.1 Anatomy of `tcb/PolyMiniRust/HasRepr.lean` (12,152 Definition LoC)

Only **9.3% (`1,132` LoC)** of `HasRepr.lean` defines Rust's `#[repr]` and `PointeeInfo` layout rules; the remaining **90.7% (`11,020` LoC)** is an adversarial re-verifier checking every `OracleEntry` in a `PolyBundle`:

| Line Range | Def LoC | Share | Role |
| :--- | ---: | ---: | :--- |
| `L1–1294` | **1,132** | 9.3% | **Core ADT `#[repr]` & `PointeeInfo` spec:** `UnsafeCell` interval normalization, `checkTupleRepr`, `checkUnionRepr`, `checkEnumRepr` + NPO niche checks, `checkPointeeRepr`, `AdtHasRepr`, and unused `MType.HasRepr` (87 LoC). |
| `L1295–4052` | **2,635** | 21.7% | **`OracleEntry` 13-tuple key & env validation:** Re-checks nominal keys, trait-impl pattern matching, associated types, `NoopDestruct`, and niche trees (`evalClauseNominalKey?` 231, `expectedNominalNicheTreesHR` 189, `buildEntryEnv?` 184, `validateEntryNominalKey?` 142). |
| `L4053–6737` | **2,591** | 21.3% | **Coinductive 3-valued marker-trait (`Freeze`/`Unpin`/`UnsafeUnpin`) solver:** Re-computes marker traits via Kleene 3-valued logic + exactness + `MarkerVisitTyKey` unification (`nominalKeyMarkerExactAux` 351, `nominalKeyStructuralMarkerTri` 184, `polyTyMarkerExact` 181). |
| `L6738–10322` | **3,508** | 28.9% | **Type-arg `PointeeInfo` & trait-witness (`Clone`/`Copy`/parent) verifier:** `checkNominalKeyTypeArg?` (720 LoC), `expectedNominalKeyPointee*` + `nominalKeyInhabited?` (971 LoC), `checkSingleTraitClauseSpec?` (393 LoC), `isBuiltinClonePairHR` (217 LoC), `validateTraitParentWitness?` (195 LoC). |
| `L10323–11710` | **1,353** | 11.1% | **Pointer-cutoff stubs & recursive witness field resolution:** Rewrites omitted pointer-target stubs and resolves field witnesses across `&T`/`Box<T>` boundaries (`resolveWitnessField?` 685 LoC, `normalizeOmittedFrontierPtrStubs` + `applyNominalTyRewrites` 347 LoC). |
| `L11711–12365` | **617** | 5.1% | **Custom DST / `CoerceUnsized` tail checks:** `polyTyPrefixMentionsVarNonPhantom` (166 LoC), `checkDstUnsizeCompat?` (81 LoC). |
| `L12366–12710` | **316** | 2.6% | **Top-level `OracleEntry` spec builder:** `buildEntrySpecFresh?` (247 LoC) + `OracleNoConflicts` / `OracleValid` / `checkBundleOracle` (69 LoC). |

### 2.2 Why Removing the 11K-LoC `OracleEntry` Re-Verifier Is *Not* "Garbage In, Garbage Out"

1. **Fixed-oracle verification (`import_llbc` with Charon's `rustc` layouts):**
   * The end-to-end theorem in `Proofs/LLBC/Adequacy.lean` concludes `SafeStepsIO (fun s => (Machine.step s).run) TermOk "" "" (Machine.new (BasicMem T) prog () .Stdout .Stderr).run`.
   * **`OracleValid` / `HasRepr` does not appear in that final statement at all.** `Machine.new` validates `prog.checkWf` directly under MiniRust's operational semantics; `OracleValid` is strictly an internal proof invariant for `Proofs/LLBC/`. Moving `HasRepr.lean` completely out of `tcb/` into `Proofs/` cannot weaken or compromise `SafeStepsIO`.
2. **Universal-oracle / layout-polymorphic verification (`∀ oracle, OracleValid ... oracle → SafeStepsIO ...`):**
   * Here `OracleValid` sits in **negative (hypothesis) position**. Strengthening `OracleValid` with 11K LoC of extra side-conditions *weakens* the theorem (quantifies over fewer oracles); **simplifying `OracleValid` *strengthens* the theorem** while Lean's kernel still requires `Proofs/LLBC/` to prove `SafeStepsIO` (so an invalid layout can never be proved safe).
   * In `Proofs/LLBC/`, all five re-verifier subsystems (`checkEntryMarkerRules?`, `checkNominalKeyTypeArg?`, `checkSingleTraitClauseSpec?`, `resolveWitnessField?`, `checkDstUnsizeCompat?`) have **0 occurrences**. `Proofs/LLBC/Poly/ResolvePolyWf.lean` (`buildEntrySpec?_struct_eq`) only uses `OracleNoConflicts`, direct ADT field resolution via `resolvePoly?`, and the **1,132-LoC `AdtHasRepr` core** (`inv_struct`, `inv_enum`, `inv_union`, `layout_eq`, `pointee_wf`).

### 2.3 Why `Oracle.lean`, `HasRepr.lean`, and `Monomorphize.lean` Triplicate ~30K LoC of Type/Layout Evaluation

* **Legitimate work (~350 LoC):** Because we import polymorphic LLBC, Charon provides concrete `rustc` layouts on `TypeDecl`s (ADTs), while `Monomorphize.lean` still substitutes concrete type/const args into compound generic types (`&[T; N]`, `<I as Iterator>::Item`) and looks up concrete ADTs in `LayoutOracle`.
* **Self-inflicted explosion (~5,000+ LoC in `Monomorphize.lean` & `Oracle.lean`, + 11,000 LoC in `HasRepr.lean`):**
  1. **Erased `MiniRust.Ty` lookup keys:** `Oracle.lean` keyed `OracleEntry` by erased `typeArgs : List MiniRust.Ty` (`Monomorphize.lean:5429-5438`). Because distinct Rust types erase to the same `MiniRust.Ty` (e.g., two different 1-ZSTs `Foo` and `Bar` both erase to `unitTy`, yet `Wrapper<Foo>` and `Wrapper<Bar>` can have different layouts, niches, or `Unpin`/`Freeze` bits), **10 side-channel disambiguators** (`typeArgPointees`, `resolvedTraitArgs`, `typeArgPointeeOnly`, `typeArgNicheTrees`, `typeArgDynAssocs*`, `typeArgNominalKeys`, `typeArgRawMarkers`, `traitArgParents`) were bolted onto the key. `Oracle.lean`, `Monomorphize.lean` (`evalPolyNominalTyKey` 2,339 LoC + `evalNiche*` 810 LoC), and `HasRepr.lean` (`*HR` clones) all re-compute those 10 side-channels independently so keys match bit-for-bit.
  2. **Re-deriving `rustc` facts missing from Charon JSON:** Because Charon does not export `is_freeze` / `is_unpin` per concrete layout entry (or `DiscriminantKind` impls), `Oracle.lean` spends **2,245 LoC** (`computePolyUnpinRule`/`computePolyFreezeRule`) re-implementing `rustc`'s auto-trait solver and `Lower.lean` spends **946 LoC** (`synthesizeDiscriminantIntTraitImpls`) synthesizing `DiscriminantKind` tables.

---

## 3. Phased TCB Reduction Plan

### Phase 1: Eliminate the 11K-LoC `OracleEntry` Re-Verifier from `tcb/PolyMiniRust/HasRepr.lean`
**Savings:** `−11,060` to `−12,152` TCB definition LoC (brings non-MiniRust TCB from `45,423` → `~33.3K–34.4K` LoC)

Choose between two clean variants depending on whether universal-oracle quantification belongs in the TCB spec:

* **Option 1A (Fixed-Oracle TCB — `−12,152` LoC):**
  * Move `tcb/PolyMiniRust/HasRepr.lean` out of `tcb/` into `Proofs/PolyMiniRust/HasRepr.lean` (neither `Lower.lean` nor `Monomorphize.lean` imports `HasRepr.lean`).
  * Remove the 2-line `checkBundleOracle` call in `tcb/LLBC/Import/Meta.lean:507-508` (keep `monoProg.checkWf` in `Meta.lean:505`, and run `checkBundleOracle` in `Proofs/` when proving polymorphic specs).
* **Option 1B (Keep Universal-Oracle `OracleValid` in TCB — `−11,060` LoC):**
  * Delete lines `1202–12710` of `tcb/PolyMiniRust/HasRepr.lean` (unused `MType.HasRepr` + all 11,020 LoC of `*HR` marker/nominal-key/Clone/cutoff/DST re-checkers).
  * Keep only the ~1,050-LoC declarative `AdtHasRepr` layout checker (`L1–1201`: `#[repr(Rust/C/packed/align/transparent/Int)]`, unions, enums, NPO niches, `PointeeInfo`).
  * Define `OracleValid` (~40 LoC) using `OracleNoConflicts` + direct ADT field resolution (via a single shared `resolvePoly?` helper, handling down-closed Charon layout tables including empty, partial down-closed, or full reachable layouts) + `AdtHasRepr`.
  * Update `Proofs/PolyMiniRust/Proofs.lean` (`checkBundleOracle_sound`) and reconnect `Proofs/LLBC/Poly/ResolvePolyWf.lean` (`buildEntrySpec?_struct_eq`).

---

### Phase 2: Replace the 13-Field Erased `OracleEntry` Key with Canonical `NominalTyKey`
**Savings:** `−6,000` to `−7,500` TCB definition LoC across `PolyMiniRust/Syntax.lean`, `LLBC/Import/Oracle.lean`, and `PolyMiniRust/Monomorphize.lean` (brings non-MiniRust TCB → `~26.3K–27.5K` LoC)

1. **Simplify `OracleEntry` key in `tcb/PolyMiniRust/Syntax.lean`:**
   * Key `LayoutOracle` purely by `(declId : Nat, typeArgs : List NominalTyKey, constArgs : List Int)` — the canonical nominal concrete Rust instantiation.
   * Delete the 10 erased-`Ty` disambiguator key fields from `OracleEntry` and `LayoutOracle.lookup?`: `typeArgs : List Ty` (as a lookup key), `typeArgPointees`, `resolvedTraitArgs`, `typeArgPointeeOnly`, `typeArgNicheTrees`, `typeArgDynAssocs`, `typeArgDynAssocArgKeys`, `typeArgDynAssocValKeys`, `typeArgRawMarkers`, and `matchesKeyDestructCompat`.
   * Delete `ReprCNicheTree`, `computeReprCEnumNicheTree`, `computeMultiNicheEnumTree`, `scalarRangeAtOffsetWithTree?`, and `DynAssoc*Key` normalization from `PolyMiniRust/Syntax.lean` (~650 LoC).
2. **Collapse `Monomorphize.lean` type/const resolution (`L511–5680`, currently ~5,100 LoC → ~700 LoC):**
   * Delete the standalone `evalNiche*` mutual block (`L1029–1861`, **810 LoC**) and `PointeeOnlyTree` side-channel propagation (`L1863–2143`, **273 LoC**).
   * Unify `evalPolyNominalTyKey` + `resolvePoly?` (`L3272–5680`, **2,339 LoC**) into a single ~500-LoC substitution + associated-type projection pass that evaluates concrete `(NominalTyKey, Ty, PointeeInfo)` and looks up ADTs by `(declId, nominalArgKeys, constArgs)` in `bundle.oracle` (failing cleanly if a required reachable by-value layout is missing from a partial oracle, while handling empty or down-closed Charon layout tables uniformly).
3. **Clean up `LLBC/Import/Oracle.lean`:**
   * Stop computing `monoReprCNicheTree`, `computeNicheEnumTreeWithUninhab`, `dynAssoc*` keys, and erased-`Ty` key disambiguators when emitting `OracleEntry` (~1,000 LoC removed).

---

### Phase 3: Export `rustc`-Known Facts Directly from Charon Instead of Re-Deriving Them in Lean
**Savings:** `−4,500` to `−5,000` TCB definition LoC across `LLBC/Import/Oracle.lean` and `LLBC/Import/Lower.lean` (brings non-MiniRust TCB → `~21.5K–22.5K` LoC)

We trust Charon's output and own our Charon checkout (`/usr/local/google/home/jhostert/internship/aeneas/dev/charon`):

1. **Export `is_freeze` and `is_unpin` booleans on concrete layouts in Charon (~30 lines of Rust in Charon):**
   * Query `tcx` directly for `is_freeze` and `is_unpin` on each exported layout entry (and on `dyn Trait` pointees).
   * **Delete** `computePolyUnpinRule` / `computePolyUnsafeUnpinRule` / `computePolyFreezeRule` (`L2088–4439`, **2,245 LoC**) and `computePolyMarkerRuleFromImpls` in `tcb/LLBC/Import/Oracle.lean`, plus `PolyUnpinRule` definitions and checks across `Syntax.lean`, `Lower.lean`, and `Monomorphize.lean` (~2,600 LoC total).
2. **Export concrete tuple layouts & `DiscriminantKind` metadata from Charon:**
   * **Delete** `synthesizeDiscriminantIntTraitImpls` in `tcb/LLBC/Import/Lower.lean` (`L6219–7170`, **946 LoC**).
   * Simplify `Oracle.lean`'s tuple/wrapper synthesis and `krateHasCtfeOrRawMem` fallback heuristics (~500 LoC).
   * Audit `synthesizeFunction` in `tcb/LLBC/Import/Lower.lean` (`L2349–3664`, **1,304 LoC**) to keep only genuine MiniRust primitive intrinsic lowerings rather than re-synthesizing library functions Charon can emit directly (~500–800 LoC).

---

### Phase 4: Move Executable `Monomorphize.lean` Out of `tcb/`
**Savings:** `−7,500` to `−8,500` remaining TCB definition LoC in `Monomorphize.lean` (brings non-MiniRust TCB → `~13K–14K` LoC total, or `~8K–9K` excluding `.llbc` JSON + `Meta.lean`)

Currently `Monomorphize.lean` (12,062 LoC today; ~8,000 LoC after Phases 2–3) remains in `tcb/` only because `MonoInst` is defined operationally via `monomorphize?` (`Monomorphize.lean:12826-12827`), pulling `Std.HashMap` caches, static initializer dependency/taint graphs (`analyzeStaticDepGraph?`, ~1,310 LoC), and vtable/trampoline worklists into the TCB. Two paths remove it:

* **Path 4A (Reconnect `Proofs/LLBC/Poly/MonoBundleSound.lean`):**
  * Once Phases 1–2 stabilize the simplified `PolyBundle`/`LayoutOracle`, update `MonoBundleSound.lean` so polymorphic LLBC proofs discharge monomorphization soundness inside Lean's kernel, leaving only MiniRust `SafeStepsIO` on the emitted `MiniRust.Program` in the theorem statement; move `Monomorphize.lean` to `Tools/`.
* **Path 4B (Small Relational `MonoInst` Spec + Untrusted Worklist Driver):**
  * Keep a ~500-LoC declarative `MonoInst` relation (`FunInst`, `GlobalInst`, `VTableInst`) in `tcb/PolyMiniRust/` and move the executable `Std.HashMap` worklist/taint driver to `Tools/Monomorphize.lean`, checking its output via a lightweight certificate checker in `Proofs/`.

---

### Phase 5: Optional Hygiene & Serialization Boundary Cleanup
**Savings:** `−500` to `−2,000` TCB definition LoC

* **MiniRust duplicate pure/`PanicM` layout helpers (`−43` LoC):** Prove full bidirectional `↔` equivalences in `Proofs/MiniRust/Meta/RepresentationLemmas.lean` for `Ty.layout` ↔ `Ty.layout?`, `IntType.align` ↔ `IntType.align?`, and `IntType.withOverflow` ↔ `IntType.withOverflow?` (or define `Ty.layout` as `(ty.layout? T).unwrapM ...`).
* **MiniRust JSON codecs (`−158` LoC):** Move `tcb/Specr/Json.lean` (57 LoC) and `section ExprJson` in `tcb/MiniRustSpec/Lang/Syntax.lean` (101 LoC) out of `tcb/` into `Tools/` (used only by `parse-json-test` and `minirun-lean`, never by `import_llbc` or `MiniRustSpec` semantics).
* **`.llbc` JSON parser (`tcb/LLBC/Import/Json.lean`, 4,619 LoC):** Simplify `canonPlainJson` / `parseRegion*` (1,483 LoC) — since MiniRust and `PolyMiniRust` erase lifetimes/regions completely, region arguments in `Json.lean` only need minimal skipping/validation rather than full De Bruijn region canonicalization (~1,000+ LoC removable).

---

## 4. Projected TCB Size Trajectory

| Milestone | MiniRust | LLBC | PolyMiniRust | Monomorphization | **Non-MiniRust TCB** | **Total TCB** |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Baseline (`d539838`)** | 5,380 | 19,073 | 14,288 | 12,062 | **45,423** | **50,803** |
| **After Phase 1** (drop 11K `HasRepr` re-verifier) | 5,380 | 19,073 | ~2,140–3,230 | 12,062 | **~33,275–34,365** | **~38,655–39,745** |
| **After Phase 2** (`NominalTyKey` oracle key) | 5,380 | ~18,000 | ~1,500–2,600 | ~7,600 | **~27,100–28,200** | **~32,480–33,580** |
| **After Phase 3** (Charon exports `Freeze`/`Unpin`/tuples/`Discr`) | 5,380 | ~13,200 | ~1,450–2,550 | ~7,400 | **~22,050–23,150** | **~27,430–28,530** |
| **After Phase 4** (move `Monomorphize` driver out of `tcb/`) | 5,380 | ~13,200 | ~1,450–2,550 | ~0–500 | **~14,650–16,250** | **~20,030–21,630** |
| **After Phase 5** (trim region JSON dedup & move JSON codecs) | ~5,180 | ~12,000¹ | ~1,450–2,550 | ~0–500 | **~13,450–15,050**¹ | **~18,630–20,230** |

¹ *Of the remaining ~12,000 LoC in `LLBC`, ~4,000 LoC is `.llbc` JSON deserialization + `Meta.lean` reflection glue, leaving **~9.5K–11K LoC** of actual LLBC → MiniRust semantic lowering.*

---

## 5. Actual Execution Results (Phases 1B, 5, 2, 4B — Phase 3 Lean Deferred)

All measurements use the same definition-LoC counter (`count_tcb_loc.py`, matching Section 1's counting rules):

| Milestone | MiniRust (`Specr` + `MiniRustSpec`) | LLBC | PolyMiniRust | **Non-MiniRust TCB** | **Grand Total TCB** | Delta vs Baseline |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Baseline (`d539838`)** | 5,405 | 19,084 | 26,360 | **45,444** | **50,849** | — |
| **Phase 1B (`8eee5c8`)** — split 11K `HasRepr` checker out of `tcb/` | 5,405 | 19,082 | 15,422 | **34,504** | **39,909** | −10,940 (−21.5%) |
| **Phase 5 (`5739427`)** — dedup `PanicM` layout helpers, move MiniRust JSON & LLBC regions out of `tcb/` (`Tools/MiniRustJson.lean`, `Tools/LlbcRegions.lean`), remove dead `canon*` & sysroot anti-spoofing | 5,193 | 17,829 | 15,422 | **33,251** | **38,444** | −12,405 (−24.4%) |
| **Phase 2 (`04bd93f`)** — collision-free 4-field `NominalTyKey` + `TraitArgKey` `LayoutOracle`, drop `ReprCNicheTree`/`PointeeOnlyTree`/`DynAssocVal`/`TraitParentWitness` & redundant checks (deletes 11.3K obsolete `Tools/HasReprAudit.lean`) | 5,193 | 16,930 | 13,085 | **30,015** | **35,208** | −15,641 (−30.8%) |
| **Phase 4B (current)** — split `tcb/PolyMiniRust/{Resolve,MonoSpec}.lean` (total, `HashMap`-free, declarative `MonoInst`), move executable `Tools/Monomorphize.lean` + `Tools/ImportMeta.lean` out of `tcb/`, kernel-proved `checkMonoInst_sound` (`Proofs/PolyMiniRust/MonoCert*.lean`) + `decide +kernel` `gcd_monoInst` | **5,193** | **16,462** | **8,443** | **24,905** | **30,098** | **−20,751 (−40.8%)** |

*(Phase 3 status: the Charon side — `ImplementsMarkerTraits.is_unsafe_unpin` and `Layout.marker_traits` on concrete `TypeDecl.layout` and `monomorphic_layouts` — is implemented and tested in `dev/charon`; the Lean-side Phase 3 cleanup is deferred per user request, keeping polymorphic marker inference in `tcb/` for no-layout-poly mode.)*
