import Proofs.Aeneas.Sym.Checker.DagOutlivesPrep

/-!
# Kernel-Checked `cbv` Canaries for `DagOutlivesPrep` (`Aeneas.Sym.Checker.DagOutlivesPrepCanaries`)

4 kernel-checked `private example ... := by cbv` canaries for `checkBorrowChecksCharon?` and
`checkBorrowChecksDropGlue?`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym.Checker

open Aeneas.Sym
open MiniRust.LLBC

section BodyAndFunctionChecker

/-! ## Section 3: 4 Kernel-Checked `cbv` Canaries (`Zero #check`) -/

private def dpCanU64 : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
private def dpCanUnit : MiniRust.LLBC.Ty :=
  .Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := [] },
         builtin := some (.Tuple 0) }
private def dpCanUnitRval : Rvalue :=
  .Aggregate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := [] },
                     builtin := some (.Tuple 0) } none none) []
private def dpCanCrate : Crate :=
  { crateName := "dp_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }
private def dpCanR (i : Nat) : MiniRust.LLBC.Region := .Var { depth := 0, id := i, isFree := true }
private def dpCanMut (r : MiniRust.LLBC.Region) (t : MiniRust.LLBC.Ty) : MiniRust.LLBC.Ty := .Ref t .Mut r
private def dpCanLoc (i : LocalId) (t : MiniRust.LLBC.Ty) : MiniRust.LLBC.Place := { kind := .Local i, ty := t }
private def dpCanDeref (p : MiniRust.LLBC.Place) (t : MiniRust.LLBC.Ty) : MiniRust.LLBC.Place :=
  { kind := .Projection p .Deref, ty := t }
private def dpCanFd (id argCount numRegions : Nat) (outl : List (MiniRust.LLBC.Region × MiniRust.LLBC.Region))
    (inputs : List MiniRust.LLBC.Ty) (output : MiniRust.LLBC.Ty) (locals : List LocalDecl) (stmts : List Statement) : FunDecl :=
  { id, itemMeta := { name := "dp_can", shortName := "dp_can" },
    generics := { numRegions, regionsOutlive := outl }, signature := { inputs, output },
    body := some { argCount, locals, body := { statements := stmts } } }

/-- Canary 1: 2-hop DAG outlives relay (`relay_2hop<'0, '1, '2>`, `'0 : '1`, `'1 : '2`, `'0 : '2`). -/
private example :
    let r0 := dpCanR 0; let r1 := dpCanR 1; let r2 := dpCanR 2
    let tIn := dpCanMut r0 dpCanU64; let tOut := dpCanMut r2 dpCanU64
    let s0 : Statement := .Assign (dpCanLoc 0 tOut) (.Ref (dpCanDeref (dpCanLoc 1 tIn) dpCanU64) .Mut)
    let fd := dpCanFd 1 1 3 [(r0, r1), (r1, r2), (r0, r2)] [tIn] tOut [{ index := 0, ty := tOut }, { index := 1, ty := tIn }] [s0, .Return]
    let preRet := match mkInitSymResult? dpCanCrate fd 64 with
      | some ir => (dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 1 ir.state s0).getD .empty | none => .empty
    checkBorrowChecksCharon? dpCanCrate fd [] 64 {} { stmts := [.plain, .retPrep [] [] 16], preRetState := preRet, prepFuel := 16 } = true := by cbv

/-- Canary 2: `Ω.anons` overwritten-borrow harvest passing `prepFinalSymDag?` / `checkBorrowChecksCharon?`. -/
private example :
    let tR := dpCanMut (dpCanR 0) dpCanU64; let u64S : SymTy := .scalar (.Integer (.Unsigned .U64))
    let sL : Statement := .StorageLive 3
    let s0 : Statement := .Assign (dpCanLoc 3 tR) (.Ref (dpCanDeref (dpCanLoc 1 tR) dpCanU64) .Mut)
    let s1 : Statement := .Assign (dpCanLoc 3 tR) (.Ref (dpCanDeref (dpCanLoc 2 tR) dpCanU64) .Mut)
    let s2 : Statement := .Assign (dpCanLoc 0 tR) (.Use (.Move (dpCanLoc 3 tR)))
    let fd := dpCanFd 2 2 1 [] [tR, tR] tR [{ index := 0, ty := tR }, { index := 1, ty := tR }, { index := 2, ty := tR }, { index := 3, ty := tR }] [sL, s0, s1, s2, .Return]
    let mv : List StateRelStep := [.moveToAnon (.localHole 3 .hole) 0 (.ref (.free 0) u64S .Mut)]
    let preRet := (do
      let ir ← mkInitSymResult? dpCanCrate fd 64
      let Ω₁ ← dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 2 ir.state sL
      let Ω₂ ← dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 2 Ω₁ s0
      let Ω₃ ← checkStateRelTraceWithEnv? dpCanCrate [] 64 Ω₂ mv
      let Ω₄ ← dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 2 Ω₃ s1
      dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 2 Ω₄ s2).getD .empty
    checkBorrowChecksCharon? dpCanCrate fd [] 64 {} { stmts := [.plain, .plain, .plain [] mv [], .plain, .retPrep [] [] 16], preRetState := preRet, prepFuel := 16 } = true := by cbv

/-- Canary 3: `pipeIdsDag` nested-inner sink protection (`[main_'0, pipe_'1, main_'1]`) via `prepFinalSymDag?` & `checkBorrowChecksCharon?`. -/
private example :
    let r0 := dpCanR 0; let r1 := dpCanR 1; let tX := dpCanMut r1 dpCanU64; let tW := dpCanMut r0 tX
    let sL : Statement := .StorageLive 3
    let s0 : Statement := .Assign (dpCanLoc 3 tX) (.Ref (dpCanDeref (dpCanLoc 2 tX) dpCanU64) .Mut)
    let s1 : Statement := .Assign (dpCanLoc 0 dpCanUnit) dpCanUnitRval
    let fd := dpCanFd 3 2 2 [(r1, r0)] [tW, tX] dpCanUnit [{ index := 0, ty := dpCanUnit }, { index := 1, ty := tW }, { index := 2, ty := tX }, { index := 3, ty := tX }] [sL, s0, s1, .Return]
    let preRet := (do
      let ir ← mkInitSymResult? dpCanCrate fd 64
      let Ω₁ ← dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 2 ir.state sL
      let Ω₂ ← dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 2 Ω₁ s0
      dagPrep_checkStraightStep? dpCanCrate [] 64 fd {} 2 Ω₂ s1).getD .empty
    let pipeCheck := (mkInitSymResult? dpCanCrate fd 64).bind fun ir =>
      (prepFinalSymDag? dpCanCrate [] ir preRet 16).map fun p => (ir.mainAbsIds, ir.pipeAbsIds, p.endState.abs.length)
    pipeCheck = some ([(.free 0, 0), (.free 1, 1)], [(.free 1, 2)], 3) ∧
    checkBorrowChecksCharon? dpCanCrate fd [] 64 {} { stmts := [.plain, .plain, .plain, .retPrep [] [] 16], preRetState := preRet, prepFuel := 16 } = true := by cbv

/-- Canary 4: `drop_glue` certificate verification passing `checkBorrowChecksDropGlue?`. -/
private example :
    let u64S : SymTy := .scalar (.Integer (.Unsigned .U64)); let tPtr := dpCanMut (dpCanR 0) dpCanU64
    let fp : FnPtr := { kind := .Builtin .ArrayToSliceShared, generics := { types := [], constGenerics := [], traitRefs := [], regions := [] } }
    let s0 : Statement := .Drop (dpCanDeref (dpCanLoc 1 tPtr) dpCanU64) fp .Precise { statements := [] }
    let s1 : Statement := .Assign (dpCanLoc 0 dpCanUnit) dpCanUnitRval
    let fd := dpCanFd 4 1 1 [] [tPtr] dpCanUnit [{ index := 0, ty := dpCanUnit }, { index := 1, ty := tPtr }] [s0, s1, .Return]
    let Ω₀ : SymState := (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 1 (.sym 1 u64S)))
    let endSt : SymState := (SymState.empty.setLocal 0 (.live (.tuple []))).setLocal 1 (.live (.borrowMut 1 (.bot u64S)))
    checkBorrowChecksDropGlue? dpCanCrate fd u64S 1 (.sym 1 u64S) Ω₀ [] 64 {} { stmts := [.plain, .plain, .plain], endState := endSt } = true := by cbv

end BodyAndFunctionChecker

end Aeneas.Sym.Checker
