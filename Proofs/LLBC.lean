-- Wave 0 — Iris Extensions (`LLBC.IrisExt.*`)
import Proofs.LLBC.IrisExt.StorageLiveReuse
import Proofs.LLBC.IrisExt.DivergingCallWP
import Proofs.LLBC.IrisExt.AtomicExtWP
import Proofs.LLBC.IrisExt.VTableWP

-- Wave 0 — Polymorphic Monomorphization Soundness (`LLBC.Poly.*`)
import Proofs.LLBC.Poly.ReprInversion
import Proofs.LLBC.Poly.MonoSound
import Proofs.LLBC.Poly.ResolvePolyWf
import Proofs.LLBC.Poly.MonoSoundMain
import Proofs.LLBC.Poly.MonoBundleSound
import Proofs.LLBC.Poly.MonoComplete

-- Wave 1 — Value/Place Ownership, Framing, Sharing, & Copy (`LLBC.*`)
import Proofs.LLBC.NaCInv
import Proofs.LLBC.LLBCVal
import Proofs.LLBC.Holes
import Proofs.LLBC.GhostState
import Proofs.LLBC.LivePlaceAlgebra
import Proofs.LLBC.LivePlaceWP
import Proofs.LLBC.InstCtx
import Proofs.LLBC.ValOwn
import Proofs.LLBC.ValOwnFix
import Proofs.LLBC.Frame
import Proofs.LLBC.ValOwnLaws
import Proofs.LLBC.ValOwnHoles
import Proofs.LLBC.ValSendSync
import Proofs.LLBC.ValOwnSubst
import Proofs.LLBC.ValOwnPlaceIff
import Proofs.LLBC.ValShare
import Proofs.LLBC.ValCopy

-- Wave 2 — Reorganization Rules
import Proofs.LLBC.ReorgMut
import Proofs.LLBC.Reorg

-- Wave 3 — Polymorphic CFG & Symbolic Execution WP
import Proofs.LLBC.PlaceWP
import Proofs.LLBC.ExprOpsWP
import Proofs.LLBC.StmtWP
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.CallWP
import Proofs.LLBC.ExprValWP

-- Wave 4 — Structured LLBC Bridge & Universal-Oracle Adequacy
import Proofs.LLBC.StructLowering
import Proofs.LLBC.StructBridge
import Proofs.LLBC.Adequacy

-- Wave 5 — Flagship End-to-End Showcases
import Proofs.LLBC.Showcases.PolySwapAndEnum
import Proofs.LLBC.Showcases.PolySwapAndEnumAdequacy
import Proofs.LLBC.Showcases.DynTraitDispatch
import Proofs.LLBC.Showcases.UnsafeCellAndArc

/-!
# Instantiation-Parametric LLBC Iris Program Logic (`LLBC`)

Top-level library root importing all 42 modules of the instantiation-parametric,
higher-order concurrent separation logic for LLBC over `MiniRust`:

- **Wave 0 (`LLBC.IrisExt.*`, `LLBC.Poly.*`)**: Iris program-logic extensions
  (stack-slot reuse, diverging calls, extended atomics, vtables) and full soundness
  of target-dependent polymorphic monomorphization (`monomorphizeWithOracle?`).
- **Wave 1 (`LLBC.NaCInv` .. `LLBC.ValCopy`)**: Non-atomic thread-pinned invariants,
  LLBC semantic values and evaluation holes, region/loan ghost state, live-place algebra,
  extensible semantic ADT contexts (`InstCtx`), recursive value/place ownership (`ValOwn`),
  framing, `Send`/`Sync` predicates, sharing (`ShareRel`), and copying (`Copy`).
- **Wave 2 (`LLBC.ReorgMut`, `LLBC.Reorg`)**: Borrow-checker-style view-shift
  reorganization rules (mutable/shared loan creation, two-phase borrows, reborrowing,
  and loan ending).
- **Wave 3 (`LLBC.PlaceWP` .. `LLBC.ExprValWP`)**: Polymorphic weakest-precondition
  rules for places, expressions, statements, function calls (direct, dyn-trait, and
  unsafe linking), and symbolic execution over MiniRust CFGs.
- **Wave 4 (`LLBC.StructLowering` .. `LLBC.Adequacy`)**: Structured LLBC-to-CFG
  lowering bridge and open-`GF` / universal-oracle concurrent I/O adequacy (`SafeStepsIO`).
- **Wave 5 (`LLBC.Showcases.*`)**: End-to-end verified Rust showcases covering polymorphic
  enums/swap with universal-oracle adequacy, `dyn Trait` dispatch, and `UnsafeCell`/`Arc`.
-/
