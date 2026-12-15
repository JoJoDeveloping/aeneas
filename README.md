# AeneasBelt

This is is re-implementation of Aeneas in Lean, called AeneasBelt.

The tool is still under development, as is this documentation.
Tool usage is as follows:

* Use our fork of `charon`, to be found at [`https://github.com/JoJoDeveloping/charon/tree/minirust-magic-lean-thing`](https://github.com/JoJoDeveloping/charon/tree/minirust-magic-lean-thing). At the time of writing, commit `d4d1febdf50b26882b2dd55147d2b41410656dc5` is the latest commit.
* Set `$CHARON` to the `charon_dir/bin/charon` file (where `charon_dir` is wherever you cloned charon to).
* Follow the `extract.sh` from one of the folders in `Proofs/Aeneas/Showcases`, e.g. `rust_pure_borrows`. The proof is currently incomplete, see the :robot: outline below.

## Current Status of the `rust_pure_borrows` Showcase

The showcase in `Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.rs` is currently backed by two cleanly compiling Lean files — `Proofs/Aeneas/Showcases/PureBorrowsAndEnumLoopsDefs.lean` and `Proofs/Aeneas/Showcases/PureBorrowsAndEnumLoopsL1.lean` (both migrated to the reduced-TCB `import_llbc (withRegions := true)` / `MiniRust.LLBC.Reg` importer):

**What these files currently do:**
* **LLBC import, AST lowering, and monomorphization certificates (`PureBorrowsAndEnumLoopsDefs.lean`, compiles cleanly with `0` `sorry`s):** Imports `pure_borrows.llbc` via `import_llbc (withRegions := true)` and proves `pureBorrowsCerts : CrateLoweringAndMonoCertsCore`, certifying MiniRust program well-formedness (`InitOk`), layout-oracle validity, LLBC-to-PolyMiniRust AST lowering (`AstFunLowered`), and PolyMiniRust-to-MiniRust monomorphization (`AstFunInst`) on `X86_64` for all four safe Rust functions (`opt_mut_sum_zero`, `relay_2hop`, `overwrite_anon_bump`, and `main`).
* **Signature inference and symbolic borrow-checking certificates (`PureBorrowsAndEnumLoopsL1.lean`, compiles cleanly):** Infers the functional region/backward-slot signatures (`inferSigSlots?`, including the 2-hop `'a: 'b, 'b: 'c` outlives DAG on `relay_2hop`), runs the kernel-decidable symbolic borrow checker (`checkBorrowChecksCharon?`), and constructs `BorrowChecksCharonGen` certificates for `opt_mut_sum_zero` and `overwrite_anon_bump` (`0` `sorry`s; `relay_2hop`'s body-cert synthesis under `MiniRust.LLBC.Reg` currently has 2 tracked `sorry`s being closed).

**What these files do *not* yet do (in progress):**
* **Single-command `#aeneas_import` + clean shallow Lean function emission not yet wired into this showcase:** The shallow compiler (`Proofs/Aeneas/Elab/CompileCrateShallow.lean`, compiled) and unified single-command importer (`Proofs/Aeneas/Elab/ImportAndCompileCmd.lean`, finishing compilation) are being wired in next to collapse the two-file `*Defs.lean` + `*L1.lean` boilerplate into one `#aeneas_import` command and replace the raw `canonicalPolyFnITreeModel` interpreter wrappers (`fd0Model`–`fd2Model`) with idiomatic standalone Lean functions.
* **No functional correctness proofs or `main()` certificate yet:** `PureBorrowsAndEnumLoopsL1.lean` does not yet certify `main()` (linking the three intra-crate callees and `minirust_print`) or prove user-level functional specifications on the translated Lean functions (such as `main` printing `"53\n"` without panicking).
* **Not yet linked end-to-end to MiniRust machine adequacy:** The lowering/monomorphization certificates in `PureBorrowsAndEnumLoopsDefs.lean` and the Layer-1 borrow-checking certificates in `PureBorrowsAndEnumLoopsL1.lean` are not yet combined via the Layer-2 soundness theorem (`linked_charon_crate_adequacy_x86_64`) into a closed `X86_64` MiniRust operational adequacy theorem while the `IrisWP` soundness stack finishes compiling.
