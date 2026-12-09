import LLBC.Import.Meta
import Proofs.PolyMiniRust.Proofs
import Tools.LayoutCompute
import Proofs.MiniRust.Iris.MachineInit

namespace LLBC.Tests.ImportMetaTest

import_llbc (allowHarnessIntrinsics := true) "Proofs/LLBC/Showcases/rust_gcd/gcd.llbc" as gcd

example : MiniRust.LLBC.Crate := gcdCrate
example : MiniRust.Poly.PolyBundle := gcdRustcBundle
example : MiniRust.Poly.PolyBundle := gcdBundle
example : MiniRust.Program := gcdMonoProg

theorem gcdMonoProg_wf : gcdMonoProg.Wf MiniRust.X86_64 := by
  unfold MiniRust.Program.Wf
  decide +kernel

theorem gcdMonoProg_initOk : gcdMonoProg.InitOk MiniRust.X86_64 = true := by
  decide +kernel

theorem gcdBundle_oracleValid :
    MiniRust.Poly.OracleValid MiniRust.X86_64 gcdMonoProg gcdBundle :=
  MiniRust.Poly.checkBundleOracle_sound MiniRust.X86_64 gcdMonoProg gcdBundle
    (by cbv)

-- Note: `importLlbc?`, `completeBundleOracle?`, and `monomorphize?` internally use
-- `Std.HashMap` / `Std.HashSet` (whose buckets hash via `USize` /
-- `System.Platform.numBits`, an `extern` constant) and `partial` helpers such as
-- `tyHasSafePtr`, so round-trip equality does not reduce in the Lean kernel (`cbv`/`rfl`).
-- We verify the entire round-trip pipeline at elaboration time via `#guard`.
#guard (gcdCrate.hasErrors == false)
#guard (reprStr (MiniRust.LLBC.importLlbc? MiniRust.X86_64 gcdCrate none true) ==
  reprStr (Except.ok gcdRustcBundle : Except String MiniRust.Poly.PolyBundle))
#guard (reprStr (MiniRust.Poly.completeBundleOracle? MiniRust.X86_64 gcdRustcBundle) ==
  reprStr (Except.ok gcdBundle : Except String MiniRust.Poly.PolyBundle))
#guard (MiniRust.Poly.monomorphize? MiniRust.X86_64 gcdBundle == .ok gcdMonoProg)
#guard (reprStr (MiniRust.LLBC.monomorphizeLlbc? MiniRust.X86_64 gcdCrate (allowHarnessIntrinsics := true)) ==
  reprStr (Except.ok (gcdBundle, gcdMonoProg) : Except String (MiniRust.Poly.PolyBundle × MiniRust.Program)))
#guard (MiniRust.Poly.verifyFixedOracle MiniRust.X86_64 gcdBundle == .ok ())
#guard (MiniRust.Poly.checkBundleOracle MiniRust.X86_64 gcdMonoProg gcdBundle == .ok ())

theorem gcdRustcBundle_eq_gcdBundle : gcdRustcBundle = gcdBundle := rfl

example : (gcdBundle.functions[0]'(by decide)).locals.isEmpty = false := by decide

end LLBC.Tests.ImportMetaTest
