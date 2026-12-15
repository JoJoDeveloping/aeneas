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
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

section BodyAndFunctionChecker

/-! ## Section 3: 4 Kernel-Checked `cbv` Canaries (`Zero #check`) -/

@[cbv_eval] private theorem dp_array_getElem?_toList {α : Type _} (a : Array α) (i : Nat) :
    a[i]? = a.toList[i]? :=
  Array.getElem?_toList.symm

private def dpCanU64 : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private def dpCanUnit : MiniRust.LLBC.Reg.Ty :=
  .Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := [] },
         builtin := some (.Tuple 0) }
private def dpCanUnitRval : Rvalue :=
  .Aggregate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := [] },
                     builtin := some (.Tuple 0) } none none) []
private def dpCanCrate : Crate :=
  { crateName := "dp_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }
private def dpCanR (i : Nat) : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := i, isFree := true }
private def dpCanMut (r : MiniRust.LLBC.Reg.Region) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty := .Ref t .Mut r
private def dpCanLoc (i : LocalId) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place := { kind := .Local i, ty := t }
private def dpCanDeref (p : MiniRust.LLBC.Reg.Place) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection p .Deref, ty := t }
private def dpCanFd (id argCount numRegions : Nat) (outl : List (MiniRust.LLBC.Reg.Region × MiniRust.LLBC.Reg.Region))
    (inputs : List MiniRust.LLBC.Reg.Ty) (output : MiniRust.LLBC.Reg.Ty) (locals : List LocalDecl) (stmts : List Statement) : FunDecl :=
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
      let Ω₃ ← checkStateRelTraceWithEnv? dpCanCrate [] 64 fd Ω₂ mv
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

/-- Canary 5 (`[P2-B112-1]`): `if`/`else` modifying `p.x = 10` on 2-field `Point { x: u32, y: u32 }`
    in one arm and leaving `p` untouched (`.sym _ (.adt 0 ...)`) in the other arm; `joinBranchList?`
    with `fdLocalSymTyHint?` infers `.adt 0 [] [] [] []` (not `.tuple`) and passes `checkJoinBranchesWithEnv?`
    and `checkBorrowChecksCharon?`. -/
private example :
    let tU32 : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
    let tBool : MiniRust.LLBC.Reg.Ty := .Scalar .Bool
    let pointDecl : TypeDecl :=
      { id := 0, itemMeta := { name := "Point", shortName := "Point" }, generics := {},
        kind := .Struct [{ name := "x", ty := tU32 }, { name := "y", ty := tU32 }],
        layouts := [], monoLayouts := [] }
    let krate : Crate := { dpCanCrate with typeDecls := #[some pointDecl] }
    let tPoint : MiniRust.LLBC.Reg.Ty :=
      .Adt { id := 0, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := none }
    let c10 : Operand := .Const { kind := .Integer { ty := .Unsigned .U32, value := 10 }, ty := tU32 }
    let cTrue : ConstExpr := { kind := .Bool true, ty := tBool }
    let setX : Statement :=
      .Assign { kind := .Projection (dpCanLoc 2 tPoint) (.Field none 0), ty := tU32 } (.Use c10 false)
    let sw : Statement :=
      .Switch { scrutinee := .Copy (dpCanLoc 1 tBool), branches := [(cTrue, 0)], fallback := 1 }
        [{ statements := [setX] }, { statements := [] }]
    let mvRet : Statement := .Assign (dpCanLoc 0 tPoint) (.Use (.Move (dpCanLoc 2 tPoint)) false)
    let fd := dpCanFd 5 2 0 [] [tBool, tPoint] tPoint
      [{ index := 0, ty := tPoint }, { index := 1, ty := tBool }, { index := 2, ty := tPoint }]
      [sw, mvRet, .Return]
    let expP : List ReorgStep := [.expandSymStruct (.symHole (.localHole 2 .hole))]
    let pointSym : SymTy := .adt 0 [] [] [] []
    (match do
        let ir ← mkInitSymResult? krate fd 64
        let Ω_exp ← runReorgTrace? krate [] ir.state expP
        let Ω_t ← dagPrep_checkStraightStep? krate [] 64 fd {} 2 Ω_exp setX
        let Ω_f := ir.state
        let jres ← joinBranchList? krate [] [Ω_t, Ω_f] 64 (fdLocalSymTyHint? krate 64 fd)
        match jres.traces with
        | [tRel, fRel] =>
          let Ω_preRet ← dagPrep_checkStraightStep? krate [] 64 fd {} 2 jres.joined mvRet
          let joinedIsAdt := match jres.joined.getLocal? 2 with
            | some (.live (.sym _ ty)) => ty == pointSym
            | _ => false
          let joinEnvOk := checkJoinBranchesWithEnv? krate [] 64 fd [(Ω_t, tRel), (Ω_f, fRel)] jres.joined
          let bodyOk := checkBorrowChecksCharon? krate fd [] 64 {}
            { stmts := [.switchSym [] [] [.plain expP [] []] [] (some Ω_t) (some Ω_f) (some jres.joined) tRel fRel,
                        .plain, .retPrep [] [] 16],
              preRetState := Ω_preRet, prepFuel := 16 }
          some (joinedIsAdt && joinEnvOk && bodyOk)
        | _ => none with
      | some ok => ok
      | none => false) = true := by cbv

/-- Canary 6 (`[P1-B112-4]` + `[P2-B112-3]`): 2-hop `'0 : '1, '1 : '2` call outlives check:
    verifies forward 2-hop `Ω.parentsReachable A_l.id A_s.id` succeeds while backwards `'2 : '0`
    is rejected, and transitive `fdRegionsOutliveReachable` across inactive `'1` certifies a call
    requiring `'0 : '2` via `checkBorrowChecksCharon?`. -/
private example :
    let r0 := dpCanR 0; let r1 := dpCanR 1; let r2 := dpCanR 2
    let t0 := dpCanMut r0 dpCanU64; let t2 := dpCanMut r2 dpCanU64
    let fdEmpty := dpCanFd 60 0 3 [] [] dpCanUnit [{ index := 0, ty := dpCanUnit }] [.Return]
    let Ω_dag : SymState :=
      { SymState.empty with
        abs := [ { id := 0, regions := [.free 0], parents := [1] }
               , { id := 1, regions := [.free 1], parents := [2] }
               , { id := 2, regions := [.free 2], parents := [] } ] }
    let dagFwdOk := dagPrep_callerOutlivesOk fdEmpty Ω_dag (.free 0) (.free 2)
    let dagRevRejected := !dagPrep_callerOutlivesOk fdEmpty Ω_dag (.free 2) (.free 0)
    let calleeFd := dpCanFd 61 2 2 [(r0, r1)] [t0, dpCanMut r1 dpCanU64] dpCanUnit [] []
    let spec : SymOracleSpec :=
      { callSig? := fun fp =>
          match fp with
          | .Regular { kind := .Fun 61, .. } =>
            (inferSigSlots? dpCanCrate 64 calleeFd).bind fun info =>
              let sub : RegionVar → RegionVar
                | .free 0 => .free 0
                | .free 1 => .free 2
                | r => r
              some { sig := { regions := [.free 0, .free 2]
                              inputs := info.sig.inputs.map (·.substRegion sub)
                              output := info.sig.output.substRegion sub
                              outlives := [(.free 0, .free 2)] }
                     remSlotTys := [], remEdgeSlotTys := [], outlivesDagOrder := [.free 0, .free 2], isDag := true }
          | _ => none }
    let callStmt : Statement :=
      .Call { func := .Regular { kind := .Fun 61, generics := { regions := [r0, r2], types := [], constGenerics := [], traitRefs := [] } },
              args := [.Move (dpCanLoc 1 t0), .Move (dpCanLoc 2 t2)] }
            (dpCanLoc 0 dpCanUnit) { statements := [] }
    let callerFd := dpCanFd 62 2 3 [(r0, r1), (r1, r2)] [t0, t2] dpCanUnit
      [{ index := 0, ty := dpCanUnit }, { index := 1, ty := t0 }, { index := 2, ty := t2 }]
      [callStmt, .Return]
    let reorgSteps : List ReorgStep :=
      [ .endAbsDag 4, .endMutLoan (.absHole 2 1 .hole) (.anonHole 1 .hole)
      , .endAbsDag 3, .endMutLoan (.absHole 0 1 .hole) (.anonHole 2 .hole) ]
    let endCall? := do
      let ir ← mkInitSymResult? dpCanCrate callerFd 64
      let Ω_afterCall ← dagPrep_checkStraightStep? dpCanCrate [] 64 callerFd spec 2 ir.state callStmt
      runReorgTrace? dpCanCrate [] Ω_afterCall reorgSteps
    let callCertOk := match endCall? with
      | some Ω_preRet =>
        checkBorrowChecksCharon? dpCanCrate callerFd [] 64 spec
          { stmts := [.plain, .retPrep reorgSteps [] 16], preRetState := Ω_preRet, prepFuel := 16 }
      | none => false
    let badCallerFd := dpCanFd 63 2 3 [(r2, r1), (r1, r0)] [t0, t2] dpCanUnit
      [{ index := 0, ty := dpCanUnit }, { index := 1, ty := t0 }, { index := 2, ty := t2 }]
      [callStmt, .Return]
    let badCallRejected := match (mkInitSymResult? dpCanCrate badCallerFd 64).bind
        (fun ir => dagPrep_checkStraightStep? dpCanCrate [] 64 badCallerFd spec 2 ir.state callStmt) with
      | none => true
      | some _ => false
    (dagFwdOk && dagRevRejected && callCertOk && badCallRejected) = true := by cbv

/-- Canary 7 (`[P2-B116-1]`): `write_wrap` (`let w: Wrap<'_> = Wrap { r: p }; *w.r = 7; return;`
    with `w > argCount` live at `Return`) and `overwrite_point` (`r = &mut *p1; (*r).x = 10;`
    coarsened via `.valToSym` to `.sym _ Point` before `.moveToAnon`, `r = &mut *p2`, `Return`)
    both pass `prepFinalSymDag?` with `fdLocalSymTyHint?` and `checkBorrowChecksCharon?`. -/
private example :
    let tU32 : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
    let r0 := dpCanR 0
    let tMutU64 := dpCanMut r0 dpCanU64
    let pointDecl : TypeDecl :=
      { id := 0, itemMeta := { name := "Point", shortName := "Point" }, generics := {},
        kind := .Struct [{ name := "x", ty := tU32 }, { name := "y", ty := tU32 }],
        layouts := [], monoLayouts := [] }
    let wrapDecl : TypeDecl :=
      { id := 1, itemMeta := { name := "Wrap", shortName := "Wrap" }, generics := { numRegions := 1 },
        kind := .Struct [{ name := "r", ty := tMutU64 }],
        layouts := [], monoLayouts := [] }
    let krate : Crate := { dpCanCrate with typeDecls := #[some pointDecl, some wrapDecl] }
    let wrapErasedRef : TypeDeclRef :=
      { id := 1, generics := { regions := [.Erased], types := [], constGenerics := [], traitRefs := [] }, builtin := none }
    let tWrapErased : MiniRust.LLBC.Reg.Ty := .Adt wrapErasedRef
    let wField0 : MiniRust.LLBC.Reg.Place :=
      { kind := .Projection (dpCanLoc 2 tWrapErased) (.Field none 0), ty := dpCanMut .Erased dpCanU64 }
    let c7 : Operand := .Const { kind := .Integer { ty := .Unsigned .U64, value := 7 }, ty := dpCanU64 }
    let sWrap : Statement :=
      .Assign (dpCanLoc 2 tWrapErased) (.Aggregate (.Adt wrapErasedRef none none) [.Move (dpCanLoc 1 tMutU64)])
    let sSet7 : Statement := .Assign (dpCanDeref wField0 dpCanU64) (.Use c7 false)
    let sUnit : Statement := .Assign (dpCanLoc 0 dpCanUnit) dpCanUnitRval
    let wrapFd := dpCanFd 70 1 1 [] [tMutU64] dpCanUnit
      [{ index := 0, ty := dpCanUnit }, { index := 1, ty := tMutU64 }, { index := 2, ty := tWrapErased }]
      [.StorageLive 2, sWrap, sSet7, sUnit, .Return]
    let wrapOk := match do
        let ir ← mkInitSymResult? krate wrapFd 64
        let Ω₁ ← dagPrep_checkStraightStep? krate [] 64 wrapFd {} 1 ir.state (.StorageLive 2)
        let Ω₂ ← dagPrep_checkStraightStep? krate [] 64 wrapFd {} 1 Ω₁ sWrap
        let Ω₃ ← dagPrep_checkStraightStep? krate [] 64 wrapFd {} 1 Ω₂ sSet7
        let Ω₄ ← dagPrep_checkStraightStep? krate [] 64 wrapFd {} 1 Ω₃ sUnit
        pure (checkBorrowChecksCharon? krate wrapFd [] 64 {}
          { stmts := [.plain, .plain, .plain, .plain, .retPrep [] [] 16], preRetState := Ω₄, prepFuel := 16 }) with
      | some ok => ok | none => false
    let tPoint : MiniRust.LLBC.Reg.Ty :=
      .Adt { id := 0, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := none }
    let tMutPt := dpCanMut r0 tPoint
    let tMutPtErased := dpCanMut .Erased tPoint
    let rFieldX : MiniRust.LLBC.Reg.Place :=
      { kind := .Projection (dpCanDeref (dpCanLoc 3 tMutPtErased) tPoint) (.Field none 0), ty := tU32 }
    let c10 : Operand := .Const { kind := .Integer { ty := .Unsigned .U32, value := 10 }, ty := tU32 }
    let sR1 : Statement := .Assign (dpCanLoc 3 tMutPtErased) (.Ref (dpCanDeref (dpCanLoc 1 tMutPt) tPoint) .Mut)
    let sSetX : Statement := .Assign rFieldX (.Use c10 false)
    let sR2 : Statement := .Assign (dpCanLoc 3 tMutPtErased) (.Ref (dpCanDeref (dpCanLoc 2 tMutPt) tPoint) .Mut)
    let ptFd := dpCanFd 71 2 1 [] [tMutPt, tMutPt] dpCanUnit
      [{ index := 0, ty := dpCanUnit }, { index := 1, ty := tMutPt }, { index := 2, ty := tMutPt }, { index := 3, ty := tMutPtErased }]
      [.StorageLive 3, sR1, sSetX, sR2, sUnit, .Return]
    let ptSym : SymTy := .adt 0 [] [] [] []
    let ptOk := match do
        let ir ← mkInitSymResult? krate ptFd 64
        let Ω₁ ← dagPrep_checkStraightStep? krate [] 64 ptFd {} 2 ir.state (.StorageLive 3)
        let Ω₂ ← dagPrep_checkStraightStep? krate [] 64 ptFd {} 2 Ω₁ sR1
        let ℓ_r1 ← match Ω₂.getLocal? 3 with | some (.live (.borrowMut ℓ _)) => some ℓ | _ => none
        let expReorg : List ReorgStep := [.expandSymStruct (.symHole (.localHole 3 (.borrowMut ℓ_r1 .hole)))]
        let Ω₂_exp ← checkReorgTraceWithEnv? krate [] 64 Ω₂ expReorg
        let Ω₃ ← dagPrep_checkStraightStep? krate [] 64 ptFd {} 2 Ω₂_exp sSetX
        let preRel : List StateRelStep :=
          [ .valToSym (.localHole 3 (.borrowMut ℓ_r1 .hole)) Ω₃.freshSym ptSym
          , .moveToAnon (.localHole 3 .hole) Ω₃.freshAnon (.ref (.free 0) ptSym .Mut) ]
        let Ω₃_ev ← checkStateRelTraceWithEnv? krate [] 64 ptFd Ω₃ preRel
        let Ω₄ ← dagPrep_checkStraightStep? krate [] 64 ptFd {} 2 Ω₃_ev sR2
        let Ω₅ ← dagPrep_checkStraightStep? krate [] 64 ptFd {} 2 Ω₄ sUnit
        pure (checkBorrowChecksCharon? krate ptFd [] 64 {}
          { stmts := [.plain, .plain, .plain expReorg [] [], .plain [] preRel [], .plain, .retPrep [] [] 16],
            preRetState := Ω₅, prepFuel := 16 }) with
      | some ok => ok | none => false
    (wrapOk && ptOk) = true := by cbv

end BodyAndFunctionChecker

end Aeneas.Sym.Checker
