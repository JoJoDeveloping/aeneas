# AeneasBelt

This is is re-implementation of Aeneas in Lean, called AeneasBelt.

The tool is still under development, as is this documentation.
Tool usage is as follows:

* Use our fork of `charon`, to be found at [`https://github.com/JoJoDeveloping/charon/tree/minirust-magic-lean-thing`](https://github.com/JoJoDeveloping/charon/tree/minirust-magic-lean-thing). At the time of writing, commit `d4d1febdf50b26882b2dd55147d2b41410656dc5` is the latest commit.
* Set `$CHARON` to the `charon_dir/bin/charon` file (where `charon_dir` is wherever you cloned charon to).
* Follow the `extract.sh` from one of the folders in `Proofs/Aeneas/Showcases`, e.g. `rust_pure_borrows`. The proof is currently incomplete, see the :robot: outline below.

## Current Status of the `rust_pure_borrows` Showcase

The showcase in `Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.rs` is currently backed by two Lean files — `Proofs/Aeneas/Showcases/PureBorrowsAndEnumLoopsDefs.lean` and `Proofs/Aeneas/Showcases/PureBorrowsAndEnumLoopsL1.lean`:

**What these files currently do:**
* **LLBC import, AST lowering, and monomorphization certificates (`PureBorrowsAndEnumLoopsDefs.lean`):** Imports `pure_borrows.llbc` via `import_llbc` and proves `pureBorrowsCerts : CrateLoweringAndMonoCerts`, certifying MiniRust program well-formedness (`InitOk`), layout-oracle validity, LLBC-to-PolyMiniRust AST lowering (`AstFunLowered`), and PolyMiniRust-to-MiniRust monomorphization (`AstFunInst`) on `X86_64` for all four safe Rust functions (`opt_mut_sum_zero`, `relay_2hop`, `overwrite_anon_bump`, and `main`).
* **Signature inference and symbolic borrow-checking certificates (`PureBorrowsAndEnumLoopsL1.lean`):** Infers the functional region/backward-slot signatures (`inferSigSlots?`, including the 2-hop `'a: 'b, 'b: 'c` outlives DAG on `relay_2hop`), runs the kernel-decidable symbolic borrow checker (`checkBorrowChecksCharon?`), and constructs `BorrowChecksCharonGen` certificates (`fd0BorrowChecks`–`fd2BorrowChecks`) for `opt_mut_sum_zero`, `relay_2hop`, and `overwrite_anon_bump`.

**What these files do *not* yet do:**
* **No clean shallow Lean function emission yet:** They do not yet use `#aeneas_compile_shallow` to emit idiomatic, standalone Lean definitions for the Rust functions; `fd0Model`–`fd2Model` are still raw `canonicalPolyFnITreeModel` terms wrapping the symbolic interpreter.
* **No functional correctness proofs or enabled `main()` certificate yet:** The `BorrowChecksCharonGen` block for `main()` (`fd3BorrowChecks`, linking the three intra-crate callees and `minirust_print`) is still commented out in `PureBorrowsAndEnumLoopsL1.lean`, and the files do not yet prove functional specifications on the translated Lean functions (such as `main` printing `"53\n"` without panicking).
* **Not yet linked end-to-end to MiniRust machine adequacy (or migrated to the reduced-TCB importer):** The lowering/monomorphization certificates in `PureBorrowsAndEnumLoopsDefs.lean` and the Layer-1 borrow-checking certificates in `PureBorrowsAndEnumLoopsL1.lean` are not yet combined via the Layer-2 soundness theorem (`linked_charon_crate_adequacy_x86_64`) into a closed `X86_64` MiniRust operational adequacy theorem, and both files still target the pre-reduction `import_llbc` interface while.
