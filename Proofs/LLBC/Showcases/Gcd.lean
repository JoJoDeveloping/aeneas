import LLBC.Import.Meta
import Proofs.LLBC.AstTactics
import Proofs.LLBC.ImportedAdequacy

/-!
# End-to-End Structured LLBC Showcase: Euclidean `gcd`

Imports `Proofs/LLBC/Showcases/rust_gcd/gcd.llbc` via `import_llbc` (Charon `0.1.340`),
verifies `gcd(a, b)` for arbitrary `u64` inputs and `main()` (`gcd(48, 18)` + `minirust_print(6)`)
100% on the structured LLBC AST via `LAstWP` / `AstTactics`, and closes into machine adequacy
(`gcd_verified_no_ub_panic_abort`) proving zero panic/UB/abort and `stdout = "6\n"`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.Gcd

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 1: Charon `import_llbc`, `MonoTables`, & Oracle/WF Witnesses -/

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true) "Proofs/LLBC/Showcases/rust_gcd/gcd.llbc" as gcd

def gcdTbl : MonoTables :=
  buildMonoTablesForBundleProg X86_64 gcdBundle gcdMonoProg

def gcdFd : MiniRust.LLBC.FunDecl :=
  (gcdCrate.funDecls[0]'(by decide)).get (by decide)

def mainFd : MiniRust.LLBC.FunDecl :=
  (gcdCrate.funDecls[1]'(by decide)).get (by decide)

def gcdPf : PolyFunction := gcdBundle.functions[0]'(by decide)
def mainPf : PolyFunction := gcdBundle.functions[1]'(by decide)

def mainMfn : Function := (gcdMonoProg.functions.get ⟨mkName 0⟩).get (by decide)
def gcdMfn : Function := (gcdMonoProg.functions.get ⟨mkName 1⟩).get (by decide)
def printMfn : Function := (gcdMonoProg.functions.get ⟨mkName 2⟩).get (by decide)

theorem gcdMonoProg_initOk : gcdMonoProg.InitOk X86_64 = true := by
  decide +kernel

theorem gcdBundle_oracleValid :
    OracleValid X86_64 gcdMonoProg gcdBundle :=
  checkBundleOracle_sound X86_64 gcdMonoProg gcdBundle (by cbv)

private theorem gcdBundle_polyTypes_eq :
    gcdBundle.polyTypes =
      #[ .TypeVar 0 0, .Ref .Immutable 0, .Ref .Mutable 0, .Adt 0 [] [] [],
         .Int { signed := .Unsigned, size := { raw := 8 } }, .Bool,
         .Int { signed := .Unsigned, size := { raw := 1 } }, .RawPtr 6, .Never ] := rfl

private theorem mem_polyTypes_list (p : PolyTyDef) (hp : p ∈ gcdBundle.polyTypes.toList) :
    p = .TypeVar 0 0 ∨ p = .Ref .Immutable 0 ∨ p = .Ref .Mutable 0 ∨ p = .Adt 0 [] [] [] ∨
    p = .Int { signed := .Unsigned, size := { raw := 8 } } ∨ p = .Bool ∨
    p = .Int { signed := .Unsigned, size := { raw := 1 } } ∨ p = .RawPtr 6 ∨ p = .Never := by
  rw [show gcdBundle.polyTypes.toList = [.TypeVar 0 0, .Ref .Immutable 0, .Ref .Mutable 0, .Adt 0 [] [] [],
    .Int { signed := .Unsigned, size := { raw := 8 } }, .Bool,
    .Int { signed := .Unsigned, size := { raw := 1 } }, .RawPtr 6, .Never] from rfl] at hp
  simpa only [List.mem_cons, List.not_mem_nil, _root_.or_false] using hp

theorem gcdBundle_polyTysWf : BundlePolyTysWf X86_64 gcdMonoProg gcdBundle := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro it hit; rcases mem_polyTypes_list (.Int it) hit with h | h | h | h | h | h | h | h | h <;> cases h <;> decide
  · intro _ _ _ _ _ hmem; rcases mem_polyTypes_list _ hmem with h | h | h | h | h | h | h | h | h <;> cases h
  · intro _ hmem; rcases mem_polyTypes_list _ hmem with h | h | h | h | h | h | h | h | h <;> cases h
  · intro adt _ hadt hpm
    have h : gcdBundle.adts.toList = [gcdBundle.adts[0]'(by decide)] := rfl
    rw [h] at hadt; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hadt; subst hadt; cases hpm
  · intro _ _ hmem; rcases mem_polyTypes_list _ hmem with h | h | h | h | h | h | h | h | h <;> cases h

theorem gcdBundle_oracleExact : ∀ declId, OracleDeclExactNonLegacy X86_64 gcdMonoProg gcdBundle declId := by
  intro declId
  rcases declId with _ | k
  · refine OracleDeclExactNonLegacy.of_zero_traitClauses (T := X86_64) (prog := gcdMonoProg)
      (fun adt hadt => by have h0 : findAdt? gcdBundle 0 = .ok (gcdBundle.adts[0]'(by decide)) := rfl; rw [h0] at hadt; cases hadt; rfl)
      ?_ ?_ ?_ rfl ?_ ?_
    · intro adt hadt tArgs cArgs trArgs hmem
      rcases mem_polyTypes_list (.Adt 0 tArgs cArgs trArgs) hmem with h | h | h | h | h | h | h | h | h <;> cases h; rfl
    · intro entry hmem _
      have he : gcdBundle.oracle.entries = [gcdBundle.oracle.entries[0]'(by decide)] := rfl
      rw [he] at hmem; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem; subst hmem
      exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩
    · intro tr htr
      rw [show gcdBundle.traitRefs.toList = [.BuiltinOrAuto 1 false [] [] none false, .TraitImpl 2 2 [] [] [],
        .BuiltinOrAuto 3 true [] [] none false, .BuiltinOrAuto 4 false [0] [] none false] from rfl] at htr
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at htr; rcases htr with rfl | rfl | rfl | rfl <;> trivial
    · intro p hp; rcases mem_polyTypes_list p hp with h | h | h | h | h | h | h | h | h <;> subst h <;> trivial
    · refine ⟨fun id pty hget => ?_, fun tr htr => ?_⟩
      · rcases id with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
        all_goals first | (cases hget; trivial) |
          (have hnone : gcdBundle.polyTypes[k + 9]? = none := Array.getElem?_eq_none (by have hsz : gcdBundle.polyTypes.size = 9 := rfl; omega)
           change gcdBundle.polyTypes[k + 9]? = some pty at hget; rw [hnone] at hget; cases hget)
      · rw [show gcdBundle.traitRefs.toList = [.BuiltinOrAuto 1 false [] [] none false, .TraitImpl 2 2 [] [] [],
          .BuiltinOrAuto 3 true [] [] none false, .BuiltinOrAuto 4 false [0] [] none false] from rfl] at htr
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at htr; rcases htr with rfl | rfl | rfl | rfl <;> trivial
  · apply OracleDeclExactNonLegacy.of_no_adt; intro adt hadt
    have hadts : gcdBundle.adts.toList = [gcdBundle.adts[0]'(by decide)] := rfl
    dsimp only [findAdt?] at hadt; rw [← Array.find?_toList, hadts] at hadt
    have hid0 : (gcdBundle.adts[0]'(by decide)).id = 0 := rfl; simp [List.find?, hid0] at hadt

theorem gcdBundle_oracleNoCycle : OracleNoCycleStubs gcdBundle := by
  intro e he; have h : gcdBundle.oracle.entries = [gcdBundle.oracle.entries[0]'(by decide)] := rfl
  rw [h] at he; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he; subst he; decide

/-! ## Section 2: Type/Lowering Helpers & `minirust_print` Harness Shim Spec -/

section Helpers

abbrev gcdU64Int : IntType := { signed := .Unsigned, size := { raw := 8 } }
abbrev gcdU64Ty : MiniRust.Ty := MiniRust.Ty.Int gcdU64Int
private abbrev gcdU64Sz : Size := gcdU64Int.size
private abbrev gcdU64Al : Align := { log2 := 3 }
private abbrev gcdBoolSz : Size := Size.fromBytesConst 1
private abbrev gcdBoolAl : Align := Align.ONE
private abbrev gcdUnitSz : Size := Size.ZERO
private abbrev gcdUnitAl : Align := Align.ONE

private theorem gcdU64_layout : gcdU64Ty.layout? X86_64 = some (LayoutStrategy.Sized gcdU64Sz gcdU64Al) := by decide
private theorem gcdBool_layout : MiniRust.Ty.Bool.layout? X86_64 = some (LayoutStrategy.Sized gcdBoolSz gcdBoolAl) := by decide
private theorem gcdUnit_layout : MiniRust.unitTy.layout? X86_64 = some (LayoutStrategy.Sized gcdUnitSz gcdUnitAl) := by decide
private theorem gcdU64_wf : gcdU64Ty.Wf X86_64 gcdMonoProg := by decide
private theorem gcdBool_wf : MiniRust.Ty.Bool.Wf X86_64 gcdMonoProg := by decide
private theorem gcdUnit_wf : MiniRust.unitTy.Wf X86_64 gcdMonoProg := by decide
private theorem gcd_widePtrWf : Target.WidePtrWf X86_64 := by simp [Target.WidePtrWf]; rfl
private theorem gcdU64_noSafePtrs : gcdU64Ty.hasNoSafePtrs = true := by cbv
private theorem gcdUnit_noSafePtrs : MiniRust.unitTy.hasNoSafePtrs = true := by cbv
private theorem gcdBool_noSafePtrs : MiniRust.Ty.Bool.hasNoSafePtrs = true := by cbv

private theorem gcdU64_bringInBounds_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    gcdU64Int.bringInBounds (Int.ofNat n) = Int.ofNat n := by
  simp only [IntType.bringInBounds, SpecInt.bringInBounds]
  have h0 : ({ raw := 8 } : Size).isZero = false := by decide
  change (if ({ raw := 8 } : Size).isZero = true then 0 else Int.emod (Int.ofNat n) (Int.ofNat (2 ^ (({ raw := 8 } : Size).raw * 8)))) = Int.ofNat n
  rw [h0]; dsimp only
  exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn)

private theorem gcdU64_canRepresent_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    gcdU64Int.canRepresent (Int.ofNat n) = true := by
  simp only [IntType.canRepresent, SpecInt.inBounds]
  have h0 : ({ raw := 8 } : Size).isZero = false := by decide
  change (!({ raw := 8 } : Size).isZero && (Int.ofNat n == gcdU64Int.bringInBounds (Int.ofNat n))) = true
  rw [h0, gcdU64_bringInBounds_of_lt hn]; simp

private theorem gcdU64_canRepresent_uint64 (x : UInt64) : gcdU64Int.canRepresent (Int.ofNat x.toNat) = true :=
  gcdU64_canRepresent_of_lt x.toFin.isLt

private theorem gcdU64_rem_eval (x y : UInt64) (hy : y.toNat ≠ 0) :
    GlobalEnv.evalIntBinOp .Rem (Int.ofNat x.toNat) (Int.ofNat y.toNat) gcdU64Int = .ret (.ok (Int.ofNat (x.toNat % y.toNat))) := by
  have hdiv : (Int.ofNat y.toNat == (0 : Int)) = false := by simp [hy]
  have hrep : gcdU64Int.canRepresent (SpecInt.tdiv (Int.ofNat x.toNat) (Int.ofNat y.toNat)) = true :=
    gcdU64_canRepresent_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toFin.isLt)
  rw [GlobalEnv.evalIntBinOp.eq_def]; dsimp only; rw [hdiv, hrep]; rfl

private theorem gcdU64_bringInBounds_mod (x y : UInt64) :
    gcdU64Int.bringInBounds (Int.ofNat (x.toNat % y.toNat)) = Int.ofNat (x.toNat % y.toNat) := by
  rw [← UInt64.toNat_mod x y]; exact gcdU64_bringInBounds_of_lt (x % y).toFin.isLt

private theorem gcd_placeLowersAux_local {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n fuel : Nat}
    (hpl : checkPlaceLowersAux gcdCrate 8 gcdBundle { kind := .Local n, ty := ty } mp (fuel + 1) = true) : mp = .Local n := by
  cases mp with
  | Local k => unfold checkPlaceLowersAux at hpl; simp only [beq_iff_eq] at hpl; exact congrArg PolyPlaceExpr.Local hpl.symm
  | _ => unfold checkPlaceLowersAux at hpl; simp at hpl

private theorem gcd_placeLowers_local {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n : Nat}
    (hpl : PlaceLowers gcdCrate 8 gcdBundle { kind := .Local n, ty := ty } mp) : mp = .Local n :=
  gcd_placeLowersAux_local hpl

private theorem gcd_opLowers_copyLocal {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers gcdCrate 8 gcdBundle (.Copy { kind := .Local n, ty := ty }) mOp) : mOp = .Load (.Local n) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  have hnone : packedSubsliceInfoAny? gcdCrate { kind := .Local n, ty := ty } = none := rfl
  cases mOp with
  | Load mp =>
    unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; dsimp only at hop
    exact congrArg PolyValueExpr.Load (gcd_placeLowersAux_local hop)
  | _ => cases hop

private theorem gcd_opLowers_moveLocal {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers gcdCrate 8 gcdBundle (.Move { kind := .Local n, ty := ty }) mOp) : mOp = .Load (.Local n) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  have hnone : packedSubsliceInfoAny? gcdCrate { kind := .Local n, ty := ty } = none := rfl
  cases mOp with
  | Load mp =>
    unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; dsimp only at hop
    exact congrArg PolyValueExpr.Load (gcd_placeLowersAux_local hop)
  | _ => cases hop

private theorem gcd_tyLowers_u64 {pt : PolyTyId} (h : TyLowers gcdCrate 8 gcdBundle (.Scalar (.Integer (.Unsigned .U64))) pt) : pt = 4 := by
  dsimp only [TyLowers, checkTyLowers] at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | cases h

private theorem gcd_tyLowers_unit {pt : PolyTyId}
    (h : TyLowers gcdCrate 8 gcdBundle (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }) pt) :
    pt = 3 := by
  dsimp only [TyLowers, checkTyLowers] at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | cases h

private theorem gcd_constLowers_u64 {v : Int} {pc : PolyConst}
    (h : ConstLowers gcdCrate 8 gcdBundle { kind := .Integer { value := v, ty := .Unsigned .U64 }, ty := .Scalar (.Integer (.Unsigned .U64)) } pc) :
    pc = .Int v gcdU64Int := by
  dsimp only [ConstLowers, checkConstLowers] at h; rw [checkConstLowersAux.eq_def] at h; dsimp only at h
  cases pc with
  | Int iv it => dsimp only [integerTyToMini] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]; rfl
  | _ => cases h

private theorem gcd_opLowers_constU64 {v : Int} {mOp : PolyValueExpr}
    (hop : OperandLowers gcdCrate 8 gcdBundle (.Const { kind := .Integer { value := v, ty := .Unsigned .U64 }, ty := .Scalar (.Integer (.Unsigned .U64)) }) mOp) :
    mOp = .Constant (.Int v gcdU64Int) 4 := by
  dsimp only [OperandLowers, checkOperandLowers] at hop; rw [checkOperandLowersAux.eq_def] at hop; dsimp only at hop; rw [checkConstOperandLowers.eq_def] at hop
  cases mOp with
  | Constant pc pt => dsimp only at hop; simp only [Bool.and_eq_true] at hop; rw [gcd_constLowers_u64 hop.1, gcd_tyLowers_u64 hop.2]
  | _ => dsimp only at hop; cases hop

private theorem gcd_rvalueLowers_binOp {bop : MiniRust.LLBC.BinOp} {op1 op2 : MiniRust.LLBC.Operand} {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hnot : bop ≠ .Cmp) (hty1 : ∃ it, operandTy op1 = .Scalar (.Integer it)) (hty2 : ∃ it, operandTy op2 = .Scalar (.Integer it))
    (hrl : RvalueLowers gcdCrate 8 gcdBundle (.BinaryOp bop op1 op2) dty mR) :
    ∃ pbo mop1 mop2, mR = .BinOp pbo mop1 mop2 ∧ OperandLowers gcdCrate 8 gcdBundle op1 mop1 ∧
      OperandLowers gcdCrate 8 gcdBundle op2 mop2 ∧ (bop = .Ne → pbo = .Rel .Ne) ∧ (bop = .Eq → pbo = .Rel .Eq) ∧ (bop = .Rem .UB → pbo = .Int .Rem) := by
  rcases hty1 with ⟨it1, h1⟩; rcases hty2 with ⟨it2, h2⟩; dsimp only [RvalueLowers, checkRvalueLowers] at hrl; split at hrl
  · exact absurd rfl hnot
  · exact absurd rfl hnot
  · cases mR with
    | BinOp pbo mop1 mop2 =>
      dsimp only at hrl; rw [h1, h2] at hrl; dsimp only [unwrapPatternTy] at hrl; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl
      refine ⟨pbo, mop1, mop2, rfl, hrl.2.1, hrl.2.2, ?_, ?_, ?_⟩ <;>
      · intro hb; subst hb; have hchk := hrl.1
        cases pbo with
        | Rel a => cases a <;> first | rfl | cases hchk
        | Int a => cases a <;> first | rfl | cases hchk
        | _ => cases hchk
    | _ => dsimp only at hrl; cases hrl

private theorem gcd_rvalueLowers_unitTuple {mR : PolyValueExpr}
    (hrl : RvalueLowers gcdCrate 8 gcdBundle (.Aggregate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } none none) [])
      (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }) mR) : mR = .Tuple [] 3 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  have hnn : isNonNullRef gcdCrate { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } = false := rfl
  have hlb : isLoweredBoxTy gcdCrate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }) = false := rfl
  have hdm : isDynMetadataTy gcdCrate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }) = false := rfl
  cases mR with
  | Tuple elems pt =>
    dsimp only at hrl; simp only [hnn, hlb, hdm, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl
    cases elems with | nil => rw [gcd_tyLowers_unit hrl.1] | cons _ _ => rw [checkOperandListLowers.eq_def] at hrl; exact False.elim (Bool.false_ne_true hrl.2)
  | _ => dsimp only at hrl; simp only [hnn, hlb, hdm, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hrl

private theorem gcd_fnPtrLowers_fun {fid : MiniRust.LLBC.FunDeclId} {callee : PolyCallee}
    (h : FnPtrLowers gcdCrate 8 gcdBundle ⟨.Fun fid, { types := [], constGenerics := [], traitRefs := [] }⟩ callee) :
    callee = .Fun { funId := fid, typeArgs := [], constArgs := [], traitRefs := [] } := by
  cases callee with
  | Fun fr =>
    unfold FnPtrLowers checkFnPtrLowers at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases fr with ⟨id, ta, ca, tr⟩; dsimp only at h
    have hta : ta = [] := by cases ta with | nil => rfl | cons _ _ => rw [checkTyListLowersAux.eq_def] at h; exact False.elim (Bool.false_ne_true h.1.1.2)
    have hca : ca = [] := by cases ca with | nil => rfl | cons _ _ => rw [checkConstListLowersAux.eq_def] at h; exact False.elim (Bool.false_ne_true h.1.2)
    have htr : tr = [] := by cases tr with | nil => rfl | cons _ _ => rw [checkTraitRefListLowersAux.eq_def] at h; exact False.elim (Bool.false_ne_true h.2)
    rcases h with ⟨⟨⟨rfl, _⟩, _⟩, _⟩; subst hta hca htr; rfl
  | _ => unfold FnPtrLowers checkFnPtrLowers at h; cases h

end Helpers

/-! ### `minirust_print` Foreign Harness Shim Specification (`lfn_spec`) -/

section PrintShimSpec

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem gcd_localPlace_of_allocInfo (fr : StackFrame (BasicMem X86_64)) (k : Nat) (id : AllocId) (ba : Address)
    (ty : MiniRust.Ty) (sz : Size) (al : Align) (hfty : fr.func.locals.get ⟨mkName k⟩ = some ty)
    (hloc : fr.locals.get ⟨mkName k⟩ = some ⟨ba, some (id, ())⟩) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF} localPlace X86_64 fr k id ba ty sz al := by
  unfold localPlace; iintro H; isplitr; { ipureintro; exact ⟨hfty, hloc⟩ }; iexact H

noncomputable def printSpec (env : GlobalEnv (BasicMem X86_64)) (x : UInt64) (s : String) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat x.toNat), gcdU64Ty)]⌝ ∗ output_is env.stdout s)
  Post := fun _ rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout (s ++ toString x.toNat ++ "\n"))

/-- Verified specification for the synthesized 2-BB foreign harness shim `minirust_print`
    (`gcdMonoProg.functions.get ⟨mkName 2⟩`), appending `toString x.toNat ++ "\n"` to `stdout`. -/
theorem printMfn_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = gcdMonoProg) (TermPost : TerminationInfo → IProp GF)
    (x : UInt64) (s : String) :
    ⊢@{IProp GF} lfn_spec pc TermPost printMfn (printSpec pc.env x s) := by
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec; imodintro
  iapply (lfn_wp_of_LCfgWP κ0 TermPost printMfn (printSpec pc.env x s))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold printSpec at Hpre; icases Hpre with ⟨%hargs, Hout⟩
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = MiniRust.unitTy := by
    have h0 : printMfn.locals.get printMfn.ret = some MiniRust.unitTy := by cbv
    rw [h0] at hret_ty; exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr; icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [gcdUnit_layout] at hlay0; cases hlay0
    have hret_print : printMfn.ret = ⟨mkName 0⟩ := rfl
    have hargs_print : printMfn.args = [⟨mkName 1⟩] := rfl
    rw [hret_print, hargs_print] at hperm
    irevert Hargs_fr; rw [hargs_print, live_frame_args_pts]; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]; iintro ⟨Harg1, _⟩
    iunfold live_frame_arg_pts at Harg1; icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have haty1 : aty1 = gcdU64Ty := by have h1 : printMfn.locals.get ⟨mkName 1⟩ = some gcdU64Ty := (by cbv); rw [hfn, h1] at hfty1; exact (Option.some.inj hfty1).symm
    subst haty1; rw [gcdU64_layout] at hlay1; cases hlay1
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1; rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ := LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some gcdU64Ty := by rw [hfn]; cbv
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by rw [hfn]; cbv
    have Hlp1 := gcd_localPlace_of_allocInfo (GF := GF) callee_fr 1 id1 ba1 gcdU64Ty gcdU64Sz gcdU64Al hfty1' hget1
    let bb0 : BasicBlock := { statements := [.Validate (.Local ⟨mkName 1⟩) true], terminator := .Intrinsic .PrintStdout [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩), kind := .Regular }
    let bb1 : BasicBlock := { statements := [], terminator := .Return, kind := .Regular }
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some bb0 := by rw [hfn, hnb]; rfl
    have hne0 : (callee_fr.next_stmt == bb0.statements.len) = false := by rw [hns]; rfl
    have hstmt0 : bb0.statements.indexAtM callee_fr.next_stmt = .ret (.Validate (.Local ⟨mkName 1⟩) true) := by rw [hns]; rfl
    let RestPrint : IProp GF := iprop(stackSlotTok X86_64 id0 .Stack ba0 gcdUnitSz gcdUnitAl ∗ stackSlotTok X86_64 id1 .Stack ba1 gcdU64Sz gcdU64Al ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (printSpec pc.env x s).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗ threadWP pc.env TermPost tid caller_th'))
    irevert Hp1; dsimp only; rw [show ({ ptr := ThinPointer.widen ⟨ba1, some (id1, ())⟩ none, aligned := true } : MrPlace) = stackPlace id1 ba1 from rfl]; iintro Hp1
    irevert Hun0; rw [show ({ ptr := ThinPointer.widen ⟨ba0, some (id0, ())⟩ none, aligned := true } : MrPlace) = stackPlace id0 ba0 from rfl]; iintro Hun0
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) callee_fr up bb0 (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext
    have Hval_step : iprop(live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
        output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗ RestPrint) ⊢@{IProp GF}
        LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
          (.Validate (.Local ⟨mkName 1⟩) true)
          (fun th1 => iprop(∃ init1 fr1, ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
            LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
              { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        (.Local ⟨mkName 1⟩) true _ _ ?_
      iintro ⟨Hp1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 gcdU64Sz gcdU64Al $$ Htok1 with ⟨Htok1, #Hinfo1⟩
      ihave #Hlp1_val := Hlp1 $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        callee_fr 1 id1 ba1 gcdU64Ty gcdU64Sz gcdU64Al
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1_val
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont] Hpl1
      iintro %p_v %ty_v ⟨%hp_v, %hty_v⟩; subst hp_v hty_v
      iexists (.Int (Int.ofNat x.toNat))
      isplitr; · (ipureintro; exact ⟨hpc ▸ gcdU64_wf, gcd_widePtrWf, gcdU64_noSafePtrs, callers ++ [caller_fr], callee_fr, rfl⟩)
      isplitl [Hp1]; · (dsimp only [stackPlace]; iexact Hp1)
      iintro Hp1; irevert Hp1; dsimp only; iintro Hp1
      iexists callers ++ [caller_fr], callee_fr
      isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
      have heq0_1 : (fr1.next_stmt == bb0.statements.len) = true := by dsimp only [fr1]; rw [hns]; rfl
      iapply (lcfg_intrinsic_printStdout gcd_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr1 up bb0 [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) ⟨mkName 1⟩
        hbb0 heq0_1 rfl (hpc ▸ gcdUnit_wf) s
        iprop(output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
          live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗ RestPrint))
      · iintro ⟨Hout, Hun0, Hp1, Htok0, Htok1, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id1 .Stack ba1 gcdU64Sz gcdU64Al $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
        icases stackSlotTok_extract_info id0 .Stack ba0 gcdUnitSz gcdUnitAl $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
        ihave #Hlp1_fr1 := gcd_localPlace_of_allocInfo fr1 1 id1 ba1 gcdU64Ty gcdU64Sz gcdU64Al hfty1' hget1 $$ Hinfo1'
        ihave #Hlp0_fr1 := gcd_localPlace_of_allocInfo fr1 0 id0 ba0 MiniRust.unitTy gcdUnitSz gcdUnitAl hfty0' hget0 $$ Hinfo0'
        let th1 : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
        ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th1 fr1 0 id0 ba0
          MiniRust.unitTy gcdUnitSz gcdUnitAl (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp0_fr1
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hpl0
        iintro %rp %rt ⟨%hrp, %hrt⟩; subst hrp hrt
        ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
          (F := F) th1 fr1 1 id1 ba1 gcdU64Ty gcdU64Sz gcdU64Al (.own 1) (.Int (Int.ofNat x.toNat))
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) (hpc ▸ gcdU64_wf) gcdU64_noSafePtrs $$ Hlp1_fr1 Hp1
        iapply (LValTypedListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _
          iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th1 (.Load (.Local ⟨mkName 1⟩)) (fun mv mty =>
              iprop(⌜mv = .Int (Int.ofNat x.toNat) ∧ mty = gcdU64Ty⌝ ∗
                live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty)) ∗
            output_is pc.env.stdout s ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗ RestPrint) ?_)
        · iintro ⟨Hlv1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
          iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Htok0 Htok1 HdstU Hcont] Hlv1
          iintro %mv %mty ⟨⟨%hmv, %hmty⟩, Hp1⟩; subst hmv hmty
          ihave Hnil := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F := F) th1 $$ []; { itrivial }
          iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hnil
          iintro %evalArgs %heval; subst heval
          isplitr; { ipureintro; refine ⟨rfl, fun p hp => ?_⟩; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; subst hp; exact Or.inl ⟨Int.ofNat x.toNat, rfl⟩ }
          isplitl [Hout]; { iexact Hout }; isplitl [Hun0]; { iexact Hun0 }
          iintro %th4 %hjmp Hout' Hret_pts
          have hth4_eq : th4 = { stack := (callers ++ [caller_fr]) ++ [fr1.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := up } := by
            have h := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up ⟨mkName 1⟩; rw [h] at hjmp; exact ITree.ret.inj hjmp.symm
          subst hth4_eq; let fr2 := fr1.jumpToBlock ⟨mkName 1⟩
          have hbb1 : fr2.func.blocks.get fr2.next_block = some bb1 := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; rfl
          have hloc0_2 : fr2.locals.get fr2.func.ret = some ⟨ba0, some (id0, ())⟩ := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hget0
          have hperm2 : fr2.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := hperm
          obtain ⟨pref, suff, hentries2⟩ := List.append_of_mem (hperm2.mem_iff.mpr (List.mem_cons_self ..))
          have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] (pref ++ suff) := ((hperm2.symm.trans (by rw [hentries2])).trans List.perm_middle).cons_inv
          have hDeref : (emp : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
              langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
            iintro _; have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env unitValue MiniRust.unitTy) := by unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
            iapply IrisITree.wpi_wand; { iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy gcdUnit_noSafePtrs); istop; exact hvu }; iintro %u _; cases u; itrivial
          have hret_fr2 : fr2.func.ret = ⟨mkName 0⟩ := by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hret_print
          rw [← hret_fr2] at hentries2; rw [List.append_assoc]
          rw [show fr1.jumpToBlock ⟨mkName 1⟩ = fr2 from rfl, show ([caller_fr] ++ [fr2] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr2] from rfl]
          iapply (lcfg_return_live gcd_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F)
            caller_fr fr2 callers up bb1 nb ub caller_ret_ptr ⟨ba0, some (id0, ())⟩ MiniRust.unitTy unitValue pref suff iprop(emp) hbb1 rfl rfl hpop
            (by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; cbv) hloc0_2 hentries2 (hpc ▸ gcdUnit_wf) hDeref)
          isplitr; { itrivial }
          isplitl [Htok0]; { iexists id0, gcdUnitSz, gcdUnitAl; isplitr; { ipureintro; exact ⟨rfl, gcdUnit_layout⟩ }; iexact Htok0 }
          isplitl [Hret_pts]; { irevert Hret_pts; dsimp only [stackPlace]; iintro Hret_pts; iexact Hret_pts }
          isplitl [Htok1 Hp1]
          · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr2.func) hperm_rest).mp; dsimp only [listSep]; isplitl [Htok1 Hp1]
            · iunfold live_local_slot_res; iexists id1, gcdU64Sz, gcdU64Al, gcdU64Ty
              isplitr; { ipureintro; exact ⟨by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; cbv, gcdU64_layout, rfl⟩ }
              isplitl [Htok1]; { iexact Htok1 }
              iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty); dsimp only [stackPlace]; iexact Hp1
            · itrivial
          isplitl [HdstU]; { iexact HdstU }; iintro _ Hpool Hcaller_pts
          iapply Hcont $$ [] [Hout'] Hpool Hcaller_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
          iunfold printSpec; isplitr; { ipureintro; rfl }
          have hout : (output_is pc.env.stdout (s ++ evalPrintOutput [(.Int (Int.ofNat x.toNat), gcdU64Ty)]) : IProp GF) =
              output_is pc.env.stdout (s ++ toString x.toNat ++ "\n") := by simp [evalPrintOutput, String.append_assoc, Int.repr]
          rw [← hout]; iexact Hout'
        · dsimp only [RestPrint]; iframe Hlv1 Hout Hun0 Htok0 Htok1 HdstU Hcont
      · inext; dsimp only [RestPrint]; iframe Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont
    iapply Hval_step; dsimp only [RestPrint]; iframe Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont

end PrintShimSpec

/-! ## Section 2b: `AstWP` Instantiation & Expression Evaluation Helpers -/

section AstHelpers

private theorem g_ne {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))} {k k' : LocalName}
    {v : ThinPointer (BasicProvenance Unit)} (h : k ≠ k' := by decide) :
    (m.insertOnly k v).get k' = m.get k' :=
  LLBC.IrisExt.specMap_get_insertOnly_ne m h v

private theorem g_self (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (k : LocalName)
    (v : ThinPointer (BasicProvenance Unit)) :
    (m.insertOnly k v).get k = some v :=
  LLBC.IrisExt.specMap_get_insertOnly_self m k v

private theorem gcd_sameRuntime_frame
    {callers : SpecList (StackFrame (BasicMem X86_64))} {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {fr0 : StackFrame (BasicMem X86_64)} {th0 th1 : Thread (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th0 th1)
    (hth0 : th0 = { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up }) :
    ∃ fr1, th1 = { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } ∧
      fr1.func = fr0.func ∧ fr1.locals = fr0.locals := by
  rcases hsr with ⟨c', f1, f2, u', h1, h2, hfn, hloc, _⟩; rw [hth0] at h1
  have hst := congrArg Thread.stack h1; have hup := congrArg Thread.unwind_payloads h1; dsimp only at hst hup
  have hrev := congrArg List.reverse hst
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
  have hc : callers = c' := by simpa using congrArg List.reverse hrev.2
  subst hc hup; have hf1 : fr0 = f1 := hrev.1; subst hf1; exact ⟨f2, h2, hfn, hloc⟩

private theorem gcdU64_val_valid {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (n : UInt64) : ⊢@{IProp GF} val_valid X86_64 env (.Int (Int.ofNat n.toNat)) gcdU64Ty := by
  unfold val_valid; ipureintro; exact gcdU64_canRepresent_uint64 n

private theorem gcdBool_val_valid {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (b : Bool) : ⊢@{IProp GF} val_valid X86_64 env (.Bool b) MiniRust.Ty.Bool := by
  unfold val_valid; ipureintro; trivial

private theorem gcdU64_evalRelOp_zero (x : UInt64) (relOp : RelOp) (hrel : relOp = .Ne ∨ relOp = .Eq) :
    GlobalEnv.evalRelOp (Prov := BasicProvenance Unit) relOp (compare (Int.ofNat x.toNat) (0 : Int)) =
      (Value.Bool (if relOp = .Ne then decide (x ≠ 0) else decide (x = 0)), MiniRust.Ty.Bool) := by
  unfold GlobalEnv.evalRelOp
  rcases Nat.eq_zero_or_pos x.toNat with hx | hpos
  · have hx0 : x = 0 := by rw [← @UInt64.ofNat_toNat x, hx]; rfl
    subst hx0; rcases hrel with rfl | rfl <;> rfl
  · have hne : x ≠ 0 := fun h => by subst h; simp at hpos
    have hgt : compare (Int.ofNat x.toNat) (0 : Int) = .gt := by
      have h1 : ¬ ((x.toNat : Int) < 0) := by omega
      have h2 : x.toNat ≠ 0 := by omega
      change compareOfLessAndEq (x.toNat : Int) 0 = .gt; simp [compareOfLessAndEq, h1, h2]
    rw [hgt]; rcases hrel with rfl | rfl <;> simp [hne]

private theorem gcd_resolvePolyTy_4 (monoEnv : MonoEnv) : resolvePolyTy? X86_64 gcdBundle monoEnv 4 = .ok gcdU64Ty := by
  rw [resolvePolyTy?, resolvePoly?.eq_def]; dsimp only
  have h4 : getPolyTy? gcdBundle 4 = .ok (.Int gcdU64Int) := by unfold getPolyTy?; rw [gcdBundle_polyTypes_eq]; rfl
  rw [h4]; rfl

private theorem gcd_placeInst_local {monoEnv : MonoEnv} {n : Nat} {mmP : PlaceExpr}
    (h : PlaceInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv (.Local n) mmP) : mmP = .Local ⟨mkName n⟩ := by cases h; rfl

private theorem gcd_valueInst_loadLocal {monoEnv : MonoEnv} {n : Nat} {mmV : ValueExpr}
    (h : ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv (.Load (.Local n)) mmV) : mmV = .Load (.Local ⟨mkName n⟩) := by
  cases h; next mPlace hp => rw [gcd_placeInst_local hp]

private theorem gcd_valueInst_constU64 {monoEnv : MonoEnv} {v : Int} {mmV : ValueExpr}
    (h : ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv (.Constant (.Int v gcdU64Int) 4) mmV) : mmV = .Constant (.Int v) gcdU64Ty := by
  cases h
  · next a => rw [gcd_resolvePolyTy_4] at a; cases a
  · next a => rw [gcd_resolvePolyTy_4] at a; cases a
  · next a hci => rw [gcd_resolvePolyTy_4] at a; cases a; cases hci; rfl

private theorem gcd_valueInst_binOp_rel {monoEnv : MonoEnv} {rel : RelOp} {e1 e2 : PolyValueExpr} {mmV : ValueExpr}
    (h : ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv (.BinOp (.Rel rel) e1 e2) mmV) :
    ∃ m1 m2 : ValueExpr, mmV = .BinOp (.Rel rel) m1 m2 ∧
      ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv e1 m1 ∧ ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv e2 m2 := by
  cases h; next m1 m2 h1 h2 hlo => have hres : lowerBinOpExpr? X86_64 gcdBundle monoEnv (.Rel rel) m1 m2 = .ok (.BinOp (.Rel rel) m1 m2) := rfl; rw [hres] at hlo; cases hlo; exact ⟨m1, m2, rfl, h1, h2⟩

private theorem gcd_valueInst_binOp_int {monoEnv : MonoEnv} {iop : IntBinOp} {e1 e2 : PolyValueExpr} {mmV : ValueExpr}
    (h : ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv (.BinOp (.Int iop) e1 e2) mmV) :
    ∃ m1 m2 : ValueExpr, mmV = .BinOp (.Int iop) m1 m2 ∧
      ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv e1 m1 ∧ ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv e2 m2 := by
  cases h; next m1 m2 h1 h2 hlo => have hres : lowerBinOpExpr? X86_64 gcdBundle monoEnv (.Int iop) m1 m2 = .ok (.BinOp (.Int iop) m1 m2) := rfl; rw [hres] at hlo; cases hlo; exact ⟨m1, m2, rfl, h1, h2⟩

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]

private theorem gcd_eval_rel_zero
    {pc0 : ProgCtx X86_64} (hpc0 : pc0.env.prog = gcdMonoProg) {sem : SemCtx X86_64 GF pc0}
    (κ : InstCtx X86_64 GF pc0 sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (th : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (loc : Nat) (id : AllocId) (ba : Int) (x : UInt64) (relOp : RelOp) (hcur : th.curFrame = .ret fr) (hrel : relOp = .Ne ∨ relOp = .Eq) :
    (localPlace X86_64 fr loc id ba gcdU64Ty gcdU64Sz gcdU64Al ∗
      live_place_pts X86_64 pc0.env (stackPlace id ba) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty) ⊢@{IProp GF}
      LValWP κ γt γf (threadWP pc0.env TermPost) NoErrPost tid ⊤ F F th (.BinOp (.Rel relOp) (.Load (.Local ⟨mkName loc⟩)) (.Constant (.Int 0) gcdU64Ty))
        (fun mv mty => iprop(⌜mv = .Bool (if relOp = .Ne then decide (x ≠ 0) else decide (x = 0)) ∧ mty = MiniRust.Ty.Bool⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id ba) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty)) := by
  refine lval_binOp_rel_int κ γt γf (threadWP pc0.env TermPost) NoErrPost tid (F₂ := F) th relOp _ _ _ _ ?_
  iintro ⟨Hlp, Hpts⟩
  ihave Hlv := lval_load_local_noSafePtrs_live κ γt γf (threadWP pc0.env TermPost) NoErrPost tid (F := F) th fr loc id ba gcdU64Ty gcdU64Sz gcdU64Al (.own 1)
    (.Int (Int.ofNat x.toNat)) hcur (hpc0 ▸ gcdU64_wf) gcdU64_noSafePtrs $$ Hlp Hpts
  iapply (LValWP_wand κ γt γf (threadWP pc0.env TermPost) NoErrPost tid) $$ [] Hlv
  iintro %lv %lty ⟨⟨%hlv, %hlty⟩, Hpts⟩; subst hlv hlty
  ihave Hrc := lval_const_int κ γt γf (threadWP pc0.env TermPost) NoErrPost tid (F := F) th 0 gcdU64Ty $$ []; · itrivial
  iapply (LValWP_wand κ γt γf (threadWP pc0.env TermPost) NoErrPost tid) $$ [Hpts] Hrc
  iintro %rv %rty ⟨%hrv, %hrty⟩; subst hrv hrty
  iexists gcdU64Int, (Int.ofNat x.toNat), 0; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }
  rw [gcdU64_evalRelOp_zero x relOp hrel]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hpts

private theorem gcd_eval_rem_u64
    {pc0 : ProgCtx X86_64} (hpc0 : pc0.env.prog = gcdMonoProg) {sem : SemCtx X86_64 GF pc0}
    (κ : InstCtx X86_64 GF pc0 sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (th : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (l1 l2 : Nat) (id1 id2 : AllocId) (ba1 ba2 : Int) (x y : UInt64) (hcur : th.curFrame = .ret fr) (hy : y ≠ 0) :
    (localPlace X86_64 fr l1 id1 ba1 gcdU64Ty gcdU64Sz gcdU64Al ∗ localPlace X86_64 fr l2 id2 ba2 gcdU64Ty gcdU64Sz gcdU64Al ∗
      live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) gcdU64Ty) ⊢@{IProp GF}
      LValWP κ γt γf (threadWP pc0.env TermPost) NoErrPost tid ⊤ F F th (.BinOp (.Int .Rem) (.Load (.Local ⟨mkName l1⟩)) (.Load (.Local ⟨mkName l2⟩)))
        (fun mv mty => iprop(⌜mv = .Int (Int.ofNat (x.toNat % y.toNat)) ∧ mty = gcdU64Ty⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
          live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat y.toNat)) gcdU64Ty)) := by
  refine lval_binOp_int κ γt γf (threadWP pc0.env TermPost) NoErrPost tid (F₂ := F) th .Rem _ _ _ _ ?_
  iintro ⟨Hlp1, Hlp2, Hp1, Hp2⟩
  ihave Hlv1 := lval_load_local_noSafePtrs_live κ γt γf (threadWP pc0.env TermPost) NoErrPost tid (F := F) th fr l1 id1 ba1 gcdU64Ty gcdU64Sz gcdU64Al (.own 1)
    (.Int (Int.ofNat x.toNat)) hcur (hpc0 ▸ gcdU64_wf) gcdU64_noSafePtrs $$ Hlp1 Hp1
  iapply (LValWP_wand κ γt γf (threadWP pc0.env TermPost) NoErrPost tid) $$ [Hlp2 Hp2] Hlv1
  iintro %lv %lty ⟨⟨%hlv, %hlty⟩, Hp1⟩; subst hlv hlty
  ihave Hlv2 := lval_load_local_noSafePtrs_live κ γt γf (threadWP pc0.env TermPost) NoErrPost tid (F := F) th fr l2 id2 ba2 gcdU64Ty gcdU64Sz gcdU64Al (.own 1)
    (.Int (Int.ofNat y.toNat)) hcur (hpc0 ▸ gcdU64_wf) gcdU64_noSafePtrs $$ Hlp2 Hp2
  iapply (LValWP_wand κ γt γf (threadWP pc0.env TermPost) NoErrPost tid) $$ [Hp1] Hlv2
  iintro %rv %rty ⟨⟨%hrv, %hrty⟩, Hp2⟩; subst hrv hrty
  have hy_ne : y.toNat ≠ 0 := fun h0 => hy (by rw [← @UInt64.ofNat_toNat y, h0]; rfl)
  iexists (Int.ofNat x.toNat), (Int.ofNat y.toNat), (Int.ofNat (x.toNat % y.toNat)), gcdU64Int
  isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, gcdU64_rem_eval x y hy_ne⟩ }
  rw [gcdU64_bringInBounds_mod x y]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp1]; { iexact Hp1 }; iexact Hp2

private theorem stack_getLast? {α : Type} (xs : List α) (x : α) : (xs ++ [x]).getLast? = some x := by simp

private theorem gcd_locals_remove_insertOnly (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (k : LocalName) (v : ThinPointer (BasicProvenance Unit)) {m' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    (hnone : m.get k = none) (hrem : (m.insertOnly k v).remove k = (some v, m')) : m' = m := by
  have h := LLBC.IrisExt.specMap_insertOnly_remove_of_get_none m k v hnone; rw [hrem] at h; exact (Prod.mk.inj h).2

private theorem gcd_lplace_local_wand {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    (κ : InstCtx X86_64 GF pc0 sem) (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (k : Nat) (id : AllocId) (ba : Int) (ty : MiniRust.Ty) (sz : Size) (al : Align) (Φ : MrPlace → MiniRust.Ty → IProp GF)
    (hcur : self.curFrame = .ret fr) :
    (localPlace X86_64 fr k id ba ty sz al ∗ Φ (stackPlace id ba) ty) ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid ⊤ F F self (.Local ⟨mkName k⟩) Φ := by
  iintro ⟨Hlp, HΦ⟩
  ihave Hpl := lplace_local κ γt γf SpawnOblig TermPost tid self fr k id ba ty sz al hcur $$ Hlp
  iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HΦ] Hpl
  iintro %p %ty' %⟨hp, hty⟩; subst hp hty; iexact HΦ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem gcd_extract_ret_pts (env : GlobalEnv (BasicMem X86_64)) (fr0 : StackFrame (BasicMem X86_64))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ty expected_ty : MiniRust.Ty) (sz : Size) (al : Align)
    (heq : ty = expected_ty) (hlay : expected_ty.layout? X86_64 = some (.Sized sz al)) :
    live_frame_ret_pts X86_64 env fr0 ret_ptr ty ⊢@{IProp GF}
      ∃ ret_id ret_ba, ⌜fr0.locals.get fr0.func.ret = some ⟨ret_ba, some (ret_id, ())⟩ ∧ ret_ptr = ⟨ret_ba, some (ret_id, ())⟩⌝ ∗
        alloc_info (T := X86_64) ret_id .Stack ret_ba sz al ∗ stackSlotTok X86_64 ret_id .Stack ret_ba sz al ∗
        live_place_pts_uninit X86_64 env (stackPlace ret_id ret_ba) (.own 1) expected_ty := by
  subst heq; iunfold live_frame_ret_pts; iintro ⟨%id, %sz', %al', %⟨hloc, hprov, _, _, hlay', _⟩, Htok, Hun⟩
  rw [hlay] at hlay'; cases hlay'; rcases ret_ptr with ⟨ba, prov⟩; dsimp only at hprov; subst hprov
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok, #Hinfo⟩
  iexists id, ba; isplitr; { ipureintro; exact ⟨hloc, rfl⟩ }; isplitr; { iexact Hinfo }; isplitl [Htok]; { iexact Htok }
  have hsp : ({ ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = stackPlace id ba := rfl
  irevert Hun; rw [hsp]; iintro Hun; iexact Hun

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem gcd_extract_arg_u64 (env : GlobalEnv (BasicMem X86_64)) (fr0 : StackFrame (BasicMem X86_64))
    (loc : LocalName) (arg_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (ty : MiniRust.Ty) (x : UInt64)
    (hv : v = .Int (Int.ofNat x.toNat)) (hty : ty = gcdU64Ty) (hloc_ty : fr0.func.locals.get loc = some gcdU64Ty) :
    live_frame_arg_pts X86_64 env fr0 (loc, arg_ptr, v, ty) ⊢@{IProp GF}
      ∃ id ba, ⌜fr0.locals.get loc = some ⟨ba, some (id, ())⟩ ∧ arg_ptr = ⟨ba, some (id, ())⟩⌝ ∗
        alloc_info (T := X86_64) id .Stack ba gcdU64Sz gcdU64Al ∗ stackSlotTok X86_64 id .Stack ba gcdU64Sz gcdU64Al ∗
        live_place_pts X86_64 env (stackPlace id ba) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty := by
  subst hv hty; iunfold live_frame_arg_pts; iintro ⟨%id, %sz', %al', %cty, %⟨hloc, hfty, _, hprov, _, _, hlay', _⟩, Htok, Hp⟩
  have hcty : cty = gcdU64Ty := by dsimp only at hfty; rw [hloc_ty] at hfty; exact (Option.some.inj hfty).symm
  subst hcty; rw [gcdU64_layout] at hlay'; cases hlay'; rcases arg_ptr with ⟨ba, prov⟩; dsimp only at hprov; subst hprov
  icases stackSlotTok_extract_info id .Stack ba gcdU64Sz gcdU64Al $$ Htok with ⟨Htok, #Hinfo⟩
  iexists id, ba; isplitr; { ipureintro; exact ⟨hloc, rfl⟩ }; isplitr; { iexact Hinfo }; isplitl [Htok]; { iexact Htok }
  have hsp : ({ ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = stackPlace id ba := rfl
  irevert Hp; dsimp only; rw [hsp]; iintro Hp; iexact Hp

private structure GcdPC where
  g_ptrs : SpecMap GlobalName (ThinPointer (Memory.Provenance (BasicMem X86_64)))
  f_ptrs : SpecMap FnName (ThinPointer (Memory.Provenance (BasicMem X86_64)))
  v_ptrs : SpecMap VTableName (ThinPointer (Memory.Provenance (BasicMem X86_64)))
  out : DynWrite
  err : DynWrite
  ov : OracleValid X86_64 gcdMonoProg gcdBundle
  ptw : BundlePolyTysWf X86_64 gcdMonoProg gcdBundle
  oe : ∀ declId, OracleDeclExactNonLegacy X86_64 gcdMonoProg gcdBundle declId
  ncs : OracleNoCycleStubs gcdBundle

private abbrev gcdPc (P : GcdPC) : ProgCtx X86_64 :=
  { bundle := gcdBundle
    env := { prog := gcdMonoProg, global_ptrs := P.g_ptrs, fn_ptrs := P.f_ptrs, vtable_ptrs := P.v_ptrs, stdout := P.out, stderr := P.err }
    oracleValid := P.ov, polyTysWf := P.ptw, oracleExact := P.oe, noCycleStubs := P.ncs }

end AstHelpers

/-! ## Section 3: Structured AST Verification of `gcd(a, b)` -/

section GcdSpec

private theorem gcdMfn_local_0 : gcdMfn.locals.get ⟨mkName 0⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_1 : gcdMfn.locals.get ⟨mkName 1⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_2 : gcdMfn.locals.get ⟨mkName 2⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_3 : gcdMfn.locals.get ⟨mkName 3⟩ = some MiniRust.Ty.Bool := by cbv
private theorem gcdMfn_local_4 : gcdMfn.locals.get ⟨mkName 4⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_5 : gcdMfn.locals.get ⟨mkName 5⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_6 : gcdMfn.locals.get ⟨mkName 6⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_7 : gcdMfn.locals.get ⟨mkName 7⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_8 : gcdMfn.locals.get ⟨mkName 8⟩ = some MiniRust.Ty.Bool := by cbv
private theorem gcdMfn_local_9 : gcdMfn.locals.get ⟨mkName 9⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_local_10 : gcdMfn.locals.get ⟨mkName 10⟩ = some gcdU64Ty := by cbv

private theorem gcd_noRetag_u64 :
    tyDefinitelyNoRetag gcdCrate (.Scalar (.Integer (.Unsigned .U64))) = true := by cbv

private theorem gcd_noRetag_bool :
    tyDefinitelyNoRetag gcdCrate (.Scalar .Bool) = true := by cbv

private noncomputable def gcdFunCtx {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (P : GcdPC) : AstFunCtx X86_64 GF (gcdPc P) SemCtx.empty := by
  last_mk_ctx (InstCtx.empty : InstCtx X86_64 GF (gcdPc P) SemCtx.empty) gcdTbl gcdCrate 8 gcdFd gcdPf gcdMfn

private abbrev gcdLLBCU64Ty : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))

private abbrev gcdEpilogueStmts : List MiniRust.LLBC.Statement :=
  [LLBC.Statement.StorageDead 4, LLBC.Statement.StorageDead 3,
   LLBC.Statement.Assign { kind := .Local 0, ty := gcdLLBCU64Ty }
     (.Use (.Copy { kind := .Local 1, ty := gcdLLBCU64Ty }) true),
   LLBC.Statement.Return]

private abbrev gcdBranch0Part1Stmts : List MiniRust.LLBC.Statement :=
  [LLBC.Statement.StorageDead 4, LLBC.Statement.StorageLive 5, LLBC.Statement.StorageLive 6,
   LLBC.Statement.Assign { kind := .Local 6, ty := gcdLLBCU64Ty } (.Use (.Copy { kind := .Local 1, ty := gcdLLBCU64Ty }) true),
   LLBC.Statement.StorageLive 7,
   LLBC.Statement.Assign { kind := .Local 7, ty := gcdLLBCU64Ty } (.Use (.Copy { kind := .Local 2, ty := gcdLLBCU64Ty }) true),
   LLBC.Statement.Assign { kind := .Local 8, ty := .Scalar .Bool }
     (.BinaryOp .Eq (.Copy { kind := .Local 7, ty := gcdLLBCU64Ty })
       (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := gcdLLBCU64Ty })),
   LLBC.Statement.Assert { cond := .Move { kind := .Local 8, ty := .Scalar .Bool }, expected := false }
     { statements := [.UndefinedBehavior] },
   LLBC.Statement.Assign { kind := .Local 5, ty := gcdLLBCU64Ty }
     (.BinaryOp (.Rem .UB) (.Move { kind := .Local 6, ty := gcdLLBCU64Ty }) (.Move { kind := .Local 7, ty := gcdLLBCU64Ty })),
   LLBC.Statement.StorageDead 7, LLBC.Statement.StorageDead 6]

private abbrev gcdBranch0Part2Stmts : List MiniRust.LLBC.Statement :=
  [LLBC.Statement.StorageLive 9,
   LLBC.Statement.Assign { kind := .Local 9, ty := gcdLLBCU64Ty } (.Use (.Copy { kind := .Local 2, ty := gcdLLBCU64Ty }) true),
   LLBC.Statement.Assign { kind := .Local 1, ty := gcdLLBCU64Ty } (.Use (.Move { kind := .Local 9, ty := gcdLLBCU64Ty }) true),
   LLBC.Statement.StorageDead 9, LLBC.Statement.StorageLive 10,
   LLBC.Statement.Assign { kind := .Local 10, ty := gcdLLBCU64Ty } (.Use (.Copy { kind := .Local 5, ty := gcdLLBCU64Ty }) true),
   LLBC.Statement.Assign { kind := .Local 2, ty := gcdLLBCU64Ty } (.Use (.Move { kind := .Local 10, ty := gcdLLBCU64Ty }) true),
   LLBC.Statement.StorageDead 10, LLBC.Statement.StorageDead 5, LLBC.Statement.StorageDead 3]

private abbrev gcdBranch0Blk : MiniRust.LLBC.Block :=
  { statements := gcdBranch0Part1Stmts ++ gcdBranch0Part2Stmts }

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

private theorem gcd_sr {c : SpecList (StackFrame (BasicMem X86_64))}
    {fr : StackFrame (BasicMem X86_64)} {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {th : Thread (BasicMem X86_64)}
    (h : th = { stack := c ++ [fr], state := .Enabled, unwind_payloads := up }) :
    Thread.SameRuntime th th := h ▸ Thread.SameRuntime_refl

private theorem gcd_step_live {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {k : Nat} {ty : MiniRust.Ty} {sz : Size} {al : Align}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF} {st : AstState X86_64 ctx ci (.StorageLive k :: rest)}
    {th_prev : Thread (BasicMem X86_64)} (fr_prev : StackFrame (BasicMem X86_64))
    (hsr : Thread.SameRuntime th_prev st.th)
    (hst_prev : th_prev = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_prev], state := .Enabled, unwind_payloads := ci.up })
    (hns : Bool.or (k == 0) (decide (k ≤ ctx.sb.argCount)) = false) (hmfn_loc : ctx.mfn.locals.get ⟨mkName k⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog) (hnone : fr_prev.locals.get ⟨mkName k⟩ = none) :
    (∀ id ba fr' st', ⌜fr'.func = ctx.mfn ∧ fr'.locals = fr_prev.locals.insertOnly ⟨mkName k⟩ ⟨ba, some (id, ())⟩ ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      (alloc_info (T := X86_64) id .Stack ba sz al ∗ stackSlotTok X86_64 id .Stack ba sz al ∗
        live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageLive k :: rest) post st := by
  iintro Hk; iapply (last_storageLive_raw_fresh' hns hmfn_loc hlay hwf); iintro %fr_a %⟨hst_a, _, _⟩
  have hfr_a_locs : fr_a.locals = fr_prev.locals := by
    have hcl := Thread.SameRuntime.curFrame_locals_eq hsr
    rw [hst_prev, hst_a, stack_getLast?, stack_getLast?] at hcl; dsimp only [Option.map] at hcl; exact Option.some.inj hcl
  isplitr; { ipureintro; rw [hfr_a_locs]; exact hnone }
  iintro %id %ba %fr' %st' %⟨_, _, _, _, hfunc', hloc', _, hst'⟩ Htok Hun
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok, #Hinfo⟩
  have hsp : ({ ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = stackPlace id ba := rfl
  irevert Hun; rw [hsp]; iintro Hun
  iapply Hk; { ipureintro; exact ⟨hfunc', by rw [hloc', hfr_a_locs], hst'⟩ }
  isplitr; { iexact Hinfo }; isplitl [Htok]; { iexact Htok }; iexact Hun

private theorem gcd_step_dead_uninit {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {k : Nat} {ty : MiniRust.Ty} {sz : Size} {al : Align}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF} {st : AstState X86_64 ctx ci (.StorageDead k :: rest)}
    {th_prev : Thread (BasicMem X86_64)} {fr_prev : StackFrame (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th_prev st.th)
    (hst_prev : th_prev = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_prev], state := .Enabled, unwind_payloads := ci.up })
    (hns : Bool.or (k == 0) (decide (k ≤ ctx.sb.argCount)) = false) (hmfn_loc : ctx.mfn.locals.get ⟨mkName k⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Int) (expected_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfr_locs : fr_prev.locals = expected_locs.insertOnly ⟨mkName k⟩ ⟨ba, some (id, ())⟩)
    (hnone_exp : expected_locs.get ⟨mkName k⟩ = none) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ fr'.locals = expected_locs ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead k :: rest) post st := by
  iintro ⟨Htok, Hun, Hk⟩; iapply (last_storageDead_raw_uninit' hns hmfn_loc hlay hwf); iintro %fr_a %⟨hst_a, _, _⟩
  have hfr_a_locs : fr_a.locals = expected_locs.insertOnly ⟨mkName k⟩ ⟨ba, some (id, ())⟩ := by
    have hcl := Thread.SameRuntime.curFrame_locals_eq hsr
    rw [hst_prev, hst_a, stack_getLast?, stack_getLast?] at hcl; dsimp only [Option.map] at hcl; rw [Option.some.inj hcl, hfr_locs]
  have hget : fr_a.locals.get ⟨mkName k⟩ = some ⟨ba, some (id, ())⟩ := by rw [hfr_a_locs]; exact g_self _ _ _
  iexists id, ⟨ba, some (id, ())⟩; isplitr; { ipureintro; exact ⟨hget, rfl⟩ }
  isplitl [Htok]; { dsimp only; iexact Htok }; isplitl [Hun]; { dsimp only [stackPlace]; iexact Hun }
  iintro %locs' %fr' %st' %⟨hrem, _, _, _, hfunc', hloc', hst'⟩
  have hlocs' : fr'.locals = expected_locs := by
    rw [hloc']; rw [hfr_a_locs] at hrem; exact gcd_locals_remove_insertOnly expected_locs ⟨mkName k⟩ ⟨ba, some (id, ())⟩ hnone_exp hrem
  iapply Hk; ipureintro; exact ⟨hfunc', hlocs', hst'⟩

private theorem gcd_step_dead {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {k : Nat} {ty : MiniRust.Ty} {sz : Size} {al : Align}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF} {st : AstState X86_64 ctx ci (.StorageDead k :: rest)}
    {th_prev : Thread (BasicMem X86_64)} {fr_prev : StackFrame (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th_prev st.th)
    (hst_prev : th_prev = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_prev], state := .Enabled, unwind_payloads := ci.up })
    (hns : Bool.or (k == 0) (decide (k ≤ ctx.sb.argCount)) = false) (hmfn_loc : ctx.mfn.locals.get ⟨mkName k⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Int) (v : MrValue) (expected_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfr_locs : fr_prev.locals = expected_locs.insertOnly ⟨mkName k⟩ ⟨ba, some (id, ())⟩)
    (hnone_exp : expected_locs.get ⟨mkName k⟩ = none) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗ live_place_pts X86_64 pc0.env (stackPlace id ba) (.own 1) v ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ fr'.locals = expected_locs ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead k :: rest) post st := by
  iintro ⟨Htok, Hp, Hk⟩
  ihave Hun := live_place_pts_to_uninit pc0.env (stackPlace id ba) (.own 1) v ty $$ Hp
  iapply (gcd_step_dead_uninit hsr hst_prev hns hmfn_loc hlay hwf id ba expected_locs hfr_locs hnone_exp)
  isplitl [Htok]; · iexact Htok
  isplitl [Hun]; · iexact Hun
  iexact Hk

private theorem gcd_step_assign_u64 (isLive : Bool)
    {pc0 : ProgCtx X86_64} (hpc0 : pc0.env.prog = gcdMonoProg) (hbdl : pc0.bundle = gcdBundle)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (hkrate : ctx.krate = gcdCrate) (hptr : ctx.ptrSize = 8) (htbl : ctx.tbl = gcdTbl)
    {dst src : Nat} {op : MiniRust.LLBC.Operand}
    (hop : op = .Copy { kind := .Local src, ty := gcdLLBCU64Ty } ∨ op = .Move { kind := .Local src, ty := gcdLLBCU64Ty })
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := gcdLLBCU64Ty } (.Use op true) :: rest)}
    {fr : StackFrame (BasicMem X86_64)}
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_dst id_src : AllocId) (ba_dst ba_src : Int) (v_old : MrValue) (x : UInt64)
    (hfty_dst : fr.func.locals.get ⟨mkName dst⟩ = some gcdU64Ty) (hfty_src : fr.func.locals.get ⟨mkName src⟩ = some gcdU64Ty)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩)
    (hget_src : fr.locals.get ⟨mkName src⟩ = some ⟨ba_src, some (id_src, ())⟩) :
    (alloc_info (T := X86_64) id_dst .Stack ba_dst gcdU64Sz gcdU64Al ∗
      alloc_info (T := X86_64) id_src .Stack ba_src gcdU64Sz gcdU64Al ∗
      (cond isLive (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) v_old gcdU64Ty)
        (live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcdU64Ty)) ∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
      (∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗
        (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
          live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.Assign { kind := .Local dst, ty := gcdLLBCU64Ty } (.Use op true) :: rest) post st := by
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton (ci.callers ++ [ci.caller_fr]) fr .Enabled ci.up
  have hretag : (Bool.and (rvalueNeedsRetag (.Use op true)) (!tyDefinitelyNoRetag ctx.krate gcdLLBCU64Ty)) = false := by
    rw [hkrate, gcd_noRetag_u64]; simp
  iintro ⟨#Hi_dst, #Hi_src, Hdst, Hp_src, Hk⟩
  ihave #Hlp_dst := gcd_localPlace_of_allocInfo fr dst id_dst ba_dst gcdU64Ty gcdU64Sz gcdU64Al hfty_dst hget_dst $$ Hi_dst
  ihave #Hlp_src := gcd_localPlace_of_allocInfo fr src id_src ba_src gcdU64Ty gcdU64Sz gcdU64Al hfty_src hget_src $$ Hi_src
  have hlower : ∀ mDest mRval mmDest mmRval,
      (PlaceLowers ctx.krate ctx.ptrSize pc0.bundle { kind := .Local dst, ty := gcdLLBCU64Ty } mDest ∧
       RvalueLowers ctx.krate ctx.ptrSize pc0.bundle (.Use op true) gcdLLBCU64Ty mRval ∧
       PlaceInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
       ValueInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval) →
      mmDest = .Local ⟨mkName dst⟩ ∧ mmRval = .Load (.Local ⟨mkName src⟩) := by
    rintro mDest mRval mmDest mmRval ⟨hpl, hrl, hpi, hvi⟩
    rw [hkrate, hptr, hbdl] at hpl hrl; rw [hbdl, hpc0, htbl] at hpi hvi
    have hmd : mDest = .Local dst := gcd_placeLowers_local hpl; subst hmd
    have hmmd : mmDest = .Local ⟨mkName dst⟩ := gcd_placeInst_local hpi
    have hmr : mRval = .Load (.Local src) := by
      cases hop with | inl h => subst h; exact gcd_opLowers_copyLocal hrl | inr h => subst h; exact gcd_opLowers_moveLocal hrl
    subst hmr; exact ⟨hmmd, gcd_valueInst_loadLocal hvi⟩
  cases isLive
  · irevert Hdst; dsimp only [cond]; iintro Hdst
    iapply (last_assign_uninit' (ctx := ctx) (ci := ci) (F := ci.entryMask) ⟨(fun _ h => by cases h), Or.inl rfl⟩)
    iintro %mDest %mRval %mmDest %mmRval %hlow; rcases hlower _ _ _ _ hlow with ⟨rfl, rfl⟩
    iapply (gcd_lplace_local_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th fr dst id_dst ba_dst gcdU64Ty gcdU64Sz gcdU64Al _ hcur)
    isplitr; { iexact Hlp_dst }
    ihave Hlv := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th fr src id_src ba_src gcdU64Ty gcdU64Sz gcdU64Al (.own 1)
      (.Int (Int.ofNat x.toNat)) hcur (hpc0 ▸ gcdU64_wf) gcdU64_noSafePtrs $$ Hlp_src Hp_src
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hk] Hlv
    iintro %v_s %ty_s ⟨⟨%hv_s, %hty_s⟩, Hp_src⟩; subst hv_s hty_s
    isplitr; { ipureintro; exact ⟨rfl, gcd_widePtrWf, hpc0 ▸ gcdU64_wf⟩ }; isplitl [Hdst]; { dsimp only [stackPlace]; iexact Hdst }
    isplitr; { iapply (gcdU64_val_valid (GF := GF) pc0.env x) }
    rw [hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hp_dst %st' %hsr'; iapply Hk; { ipureintro; exact hsr' }; isplitl [Hp_dst]; { iexact Hp_dst }; iexact Hp_src
  · irevert Hdst; dsimp only [cond]; iintro Hdst
    iapply (last_assign_live' (ctx := ctx) (ci := ci) (F := ci.entryMask) ⟨(fun _ h => by cases h), Or.inl rfl⟩)
    iintro %mDest %mRval %mmDest %mmRval %hlow; rcases hlower _ _ _ _ hlow with ⟨rfl, rfl⟩
    iapply (gcd_lplace_local_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th fr dst id_dst ba_dst gcdU64Ty gcdU64Sz gcdU64Al _ hcur)
    isplitr; { iexact Hlp_dst }
    ihave Hlv := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th fr src id_src ba_src gcdU64Ty gcdU64Sz gcdU64Al (.own 1)
      (.Int (Int.ofNat x.toNat)) hcur (hpc0 ▸ gcdU64_wf) gcdU64_noSafePtrs $$ Hlp_src Hp_src
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hk] Hlv
    iintro %v_s %ty_s ⟨⟨%hv_s, %hty_s⟩, Hp_src⟩; subst hv_s hty_s
    iexists v_old; isplitr; { ipureintro; exact ⟨rfl, gcd_widePtrWf, hpc0 ▸ gcdU64_wf⟩ }; isplitl [Hdst]; { dsimp only [stackPlace]; iexact Hdst }
    isplitr; { iapply (gcdU64_val_valid (GF := GF) pc0.env x) }
    rw [hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hp_dst %st' %hsr'; iapply Hk; { ipureintro; exact hsr' }; isplitl [Hp_dst]; { iexact Hp_dst }; iexact Hp_src

private theorem gcd_step_assign_rel_zero
    {pc0 : ProgCtx X86_64} (hpc0 : pc0.env.prog = gcdMonoProg) (hbdl : pc0.bundle = gcdBundle)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    (hkrate : ctx.krate = gcdCrate) (hptr : ctx.ptrSize = 8) (htbl : ctx.tbl = gcdTbl)
    {dst src : Nat} {bop : MiniRust.LLBC.BinOp} {op1 : MiniRust.LLBC.Operand}
    (hbop : bop = .Ne ∨ bop = .Eq)
    (hop1 : op1 = .Copy { kind := .Local src, ty := gcdLLBCU64Ty } ∨ op1 = .Move { kind := .Local src, ty := gcdLLBCU64Ty })
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := .Scalar .Bool }
        (.BinaryOp bop op1 (.Const { kind := .Integer { value := 0, ty := .Unsigned .U64 }, ty := gcdLLBCU64Ty })) :: rest)}
    {fr : StackFrame (BasicMem X86_64)}
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_dst id_src : AllocId) (ba_dst ba_src : Int) (x : UInt64)
    (hfty_dst : fr.func.locals.get ⟨mkName dst⟩ = some MiniRust.Ty.Bool)
    (hfty_src : fr.func.locals.get ⟨mkName src⟩ = some gcdU64Ty)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩)
    (hget_src : fr.locals.get ⟨mkName src⟩ = some ⟨ba_src, some (id_src, ())⟩) :
    (alloc_info (T := X86_64) id_dst .Stack ba_dst gcdBoolSz gcdBoolAl ∗
      alloc_info (T := X86_64) id_src .Stack ba_src gcdU64Sz gcdU64Al ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) MiniRust.Ty.Bool ∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
      (∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗
        (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1)
            (.Bool (if bop = .Ne then decide (x ≠ 0) else decide (x = 0))) MiniRust.Ty.Bool ∗
          live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign { kind := .Local dst, ty := .Scalar .Bool }
          (.BinaryOp bop op1 (.Const { kind := .Integer { value := 0, ty := .Unsigned .U64 }, ty := gcdLLBCU64Ty })) :: rest)
        post st := by
  iintro ⟨#Hi_dst, #Hi_src, Hun_dst, Hp_src, Hk⟩
  iapply (last_assign_uninit' (ctx := ctx) (ci := ci) (F := ci.entryMask)
    ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mDest %mRval %mmDest %mmRval %⟨hpl, hrl, hpi, hvi⟩
  rw [hkrate, hptr, hbdl] at hpl hrl
  rw [hbdl, hpc0, htbl] at hpi hvi
  have hmDest_eq : mDest = .Local dst := gcd_placeLowers_local hpl; subst hmDest_eq
  have hmmDest_eq : mmDest = .Local ⟨mkName dst⟩ := gcd_placeInst_local hpi; subst hmmDest_eq
  have hnot : bop ≠ .Cmp := by rcases hbop with rfl | rfl <;> decide
  have hty1 : ∃ it, operandTy op1 = .Scalar (.Integer it) := by rcases hop1 with rfl | rfl <;> exact ⟨_, rfl⟩
  rcases gcd_rvalueLowers_binOp hnot hty1 ⟨_, rfl⟩ hrl with ⟨pbo, mop1, mop2, rfl, hop1_l, hop2_l, hne, heq, _⟩
  have hmop1_eq : mop1 = .Load (.Local src) := by rcases hop1 with rfl | rfl; exact gcd_opLowers_copyLocal hop1_l; exact gcd_opLowers_moveLocal hop1_l
  subst hmop1_eq
  rw [gcd_opLowers_constU64 hop2_l] at hvi
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton (ci.callers ++ [ci.caller_fr]) fr .Enabled ci.up
  ihave #Hlp_dst := gcd_localPlace_of_allocInfo fr dst id_dst ba_dst MiniRust.Ty.Bool gcdBoolSz gcdBoolAl hfty_dst hget_dst $$ Hi_dst
  ihave #Hlp_src := gcd_localPlace_of_allocInfo fr src id_src ba_src gcdU64Ty gcdU64Sz gcdU64Al hfty_src hget_src $$ Hi_src
  obtain ⟨rel, rfl, hrel_or, hrel_val⟩ : ∃ rel : RelOp, pbo = .Rel rel ∧ (rel = .Ne ∨ rel = .Eq) ∧
      (if rel = .Ne then decide (x ≠ 0) else decide (x = 0)) = (if bop = .Ne then decide (x ≠ 0) else decide (x = 0)) := by
    rcases hbop with rfl | rfl; exact ⟨.Ne, hne rfl, Or.inl rfl, rfl⟩; exact ⟨.Eq, heq rfl, Or.inr rfl, rfl⟩
  rcases gcd_valueInst_binOp_rel hvi with ⟨m1, m2, rfl, hm1, hm2⟩
  rw [gcd_valueInst_loadLocal hm1, gcd_valueInst_constU64 hm2]
  iapply (gcd_lplace_local_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th fr dst id_dst ba_dst MiniRust.Ty.Bool gcdBoolSz gcdBoolAl _ hcur)
  isplitr; { iexact Hlp_dst }
  ihave Hlv := gcd_eval_rel_zero hpc0 ctx.κ ci.γt ci.γf TermPost ci.tid (F := ci.entryMask) st.th fr src id_src ba_src x rel hcur hrel_or $$ [Hp_src]
  · isplitr; { iexact Hlp_src }; iexact Hp_src
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_dst Hk] Hlv
  iintro %v_s %ty_s ⟨⟨%hv_s, %hty_s⟩, Hp_src⟩; subst hv_s hty_s; rw [hrel_val]
  isplitr; { ipureintro; exact ⟨rfl, gcd_widePtrWf, hpc0 ▸ gcdBool_wf⟩ }
  isplitl [Hun_dst]; { dsimp only [stackPlace]; iexact Hun_dst }
  isplitr; { iapply (gcdBool_val_valid (GF := GF) pc0.env) }
  have hretag : (Bool.and (rvalueNeedsRetag (.BinaryOp bop op1 (.Const { kind := .Integer { value := 0, ty := .Unsigned .U64 }, ty := gcdLLBCU64Ty })))
      (!tyDefinitelyNoRetag ctx.krate (.Scalar .Bool))) = false := by rw [hkrate, gcd_noRetag_bool]; simp
  rw [hretag]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hp_dst %st' %hsr'
  iapply Hk; { ipureintro; exact hsr' }; isplitl [Hp_dst]; { iexact Hp_dst }; iexact Hp_src

private theorem gcd_step_live_copy_u64
    {pc0 : ProgCtx X86_64} (hpc0 : pc0.env.prog = gcdMonoProg) (hbdl : pc0.bundle = gcdBundle)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    (hkrate : ctx.krate = gcdCrate) (hptr : ctx.ptrSize = 8) (htbl : ctx.tbl = gcdTbl)
    {dst src : Nat} (hne : (⟨mkName dst⟩ : LocalName) ≠ ⟨mkName src⟩)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.StorageLive dst :: .Assign { kind := .Local dst, ty := gcdLLBCU64Ty }
        (.Use (.Copy { kind := .Local src, ty := gcdLLBCU64Ty }) true) :: rest)}
    {fr : StackFrame (BasicMem X86_64)}
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hns : Bool.or (dst == 0) (decide (dst ≤ ctx.sb.argCount)) = false)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some gcdU64Ty)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some gcdU64Ty)
    (hnone_dst : fr.locals.get ⟨mkName dst⟩ = none)
    (id_src : AllocId) (ba_src : Int) (x : UInt64)
    (hget_src : fr.locals.get ⟨mkName src⟩ = some ⟨ba_src, some (id_src, ())⟩) :
    (alloc_info (T := X86_64) id_src .Stack ba_src gcdU64Sz gcdU64Al ∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
      (∀ id_dst ba_dst fr' st',
        ⌜fr'.func = ctx.mfn ∧ fr'.locals = fr.locals.insertOnly ⟨mkName dst⟩ ⟨ba_dst, some (id_dst, ())⟩ ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        (alloc_info (T := X86_64) id_dst .Stack ba_dst gcdU64Sz gcdU64Al ∗
          stackSlotTok X86_64 id_dst .Stack ba_dst gcdU64Sz gcdU64Al ∗
          live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
          live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask
        (.StorageLive dst :: .Assign { kind := .Local dst, ty := gcdLLBCU64Ty }
          (.Use (.Copy { kind := .Local src, ty := gcdLLBCU64Ty }) true) :: rest) post st := by
  iintro ⟨#Hi_src, Hp_src, Hk⟩
  iapply (gcd_step_live fr (gcd_sr hst) hst hns hmfn_dst gcdU64_layout (hpc0 ▸ gcdU64_wf) hnone_dst)
  iintro %id_dst %ba_dst %fr1 %st1 %⟨hfr1_func, hfr1_loc, hst1⟩ ⟨#Hi_dst, Htok_dst, Hun_dst⟩
  iapply (gcd_step_assign_u64 false hpc0 hbdl hkrate hptr htbl (Or.inl rfl) hst1 id_dst id_src ba_dst ba_src unitValue x
    (by rw [hfr1_func]; exact hmfn_dst) (by rw [hfr1_func]; exact hmfn_src) (by rw [hfr1_loc]; exact g_self _ _ _) (by rw [hfr1_loc, g_ne (h := hne)]; exact hget_src))
  isplitr; { iexact Hi_dst }
  isplitr; { iexact Hi_src }
  isplitl [Hun_dst]; { dsimp only [cond]; iexact Hun_dst }
  isplitl [Hp_src]; { iexact Hp_src }
  iintro %st' %hsr' ⟨Hp_dst, Hp_src⟩; obtain ⟨fr', hst', hfr'_func, hfr'_locs⟩ := gcd_sameRuntime_frame hsr' hst1
  iapply Hk; { ipureintro; exact ⟨by rw [hfr'_func, hfr1_func], by rw [hfr'_locs, hfr1_loc], hst'⟩ }
  isplitr; { iexact Hi_dst }; isplitl [Htok_dst]; { iexact Htok_dst }; isplitl [Hp_dst]; { iexact Hp_dst }; iexact Hp_src

private theorem gcd_step_move_tmp_u64
    {pc0 : ProgCtx X86_64} (hpc0 : pc0.env.prog = gcdMonoProg) (hbdl : pc0.bundle = gcdBundle)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    (hkrate : ctx.krate = gcdCrate) (hptr : ctx.ptrSize = 8) (htbl : ctx.tbl = gcdTbl)
    {tmp dst src : Nat}
    (hne_ts : (⟨mkName tmp⟩ : LocalName) ≠ ⟨mkName src⟩) (hne_td : (⟨mkName tmp⟩ : LocalName) ≠ ⟨mkName dst⟩)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.StorageLive tmp ::
        .Assign { kind := .Local tmp, ty := gcdLLBCU64Ty } (.Use (.Copy { kind := .Local src, ty := gcdLLBCU64Ty }) true) ::
        .Assign { kind := .Local dst, ty := gcdLLBCU64Ty } (.Use (.Move { kind := .Local tmp, ty := gcdLLBCU64Ty }) true) ::
        .StorageDead tmp :: rest)}
    {fr : StackFrame (BasicMem X86_64)}
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hns : Bool.or (tmp == 0) (decide (tmp ≤ ctx.sb.argCount)) = false)
    (hmfn_tmp : ctx.mfn.locals.get ⟨mkName tmp⟩ = some gcdU64Ty)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some gcdU64Ty)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some gcdU64Ty)
    (hnone_tmp : fr.locals.get ⟨mkName tmp⟩ = none)
    (id_dst id_src : AllocId) (ba_dst ba_src : Int) (v_old : Value (BasicProvenance Unit)) (x : UInt64)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩)
    (hget_src : fr.locals.get ⟨mkName src⟩ = some ⟨ba_src, some (id_src, ())⟩) :
    (alloc_info (T := X86_64) id_dst .Stack ba_dst gcdU64Sz gcdU64Al ∗
      alloc_info (T := X86_64) id_src .Stack ba_src gcdU64Sz gcdU64Al ∗
      live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) v_old gcdU64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ fr'.locals = fr.locals ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty ∗
          live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat x.toNat)) gcdU64Ty) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask
        (.StorageLive tmp ::
          .Assign { kind := .Local tmp, ty := gcdLLBCU64Ty } (.Use (.Copy { kind := .Local src, ty := gcdLLBCU64Ty }) true) ::
          .Assign { kind := .Local dst, ty := gcdLLBCU64Ty } (.Use (.Move { kind := .Local tmp, ty := gcdLLBCU64Ty }) true) ::
          .StorageDead tmp :: rest) post st := by
  iintro ⟨#Hi_dst, #Hi_src, Hp_dst, Hp_src, Hk⟩
  iapply (gcd_step_live_copy_u64 hpc0 hbdl hkrate hptr htbl hne_ts hst hns hmfn_tmp hmfn_src hnone_tmp id_src ba_src x hget_src)
  isplitr; { iexact Hi_src }; isplitl [Hp_src]; { iexact Hp_src }
  iintro %id_t %ba_t %fr1 %st1 %⟨hfr1_func, hfr1_loc, hst1⟩ ⟨#Hi_t, Htok_t, Hp_t, Hp_src⟩
  iapply (gcd_step_assign_u64 true hpc0 hbdl hkrate hptr htbl (Or.inr rfl) hst1 id_dst id_t ba_dst ba_t v_old x
    (by rw [hfr1_func]; exact hmfn_dst) (by rw [hfr1_func]; exact hmfn_tmp) (by rw [hfr1_loc, g_ne (h := hne_td)]; exact hget_dst) (by rw [hfr1_loc]; exact g_self _ _ _))
  isplitr; { iexact Hi_dst }; isplitr; { iexact Hi_t }; isplitl [Hp_dst]; { dsimp only [cond]; iexact Hp_dst }; isplitl [Hp_t]; { iexact Hp_t }
  iintro %st2 %hsr2 ⟨Hp_dst, Hp_t⟩
  iapply (gcd_step_dead hsr2 hst1 hns hmfn_tmp gcdU64_layout (hpc0 ▸ gcdU64_wf) id_t ba_t (.Int (Int.ofNat x.toNat)) fr.locals hfr1_loc hnone_tmp)
  isplitl [Htok_t]; { iexact Htok_t }; isplitl [Hp_t]; { iexact Hp_t }; iintro %fr' %st' %hfr'
  iapply Hk; { ipureintro; exact hfr' }; isplitl [Hp_dst]; { iexact Hp_dst }; iexact Hp_src

def gcdSpec (a b : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat a.toNat), gcdU64Ty), (.Int (Int.ofNat b.toNat), gcdU64Ty)]⌝)
  Post := fun _ rv => iprop(⌜rv = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat))⌝)

private noncomputable def gcdInv {pc0 : ProgCtx X86_64} (ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty)
    (ci : AstCallerInfo X86_64 ctx) (TermPost : TerminationInfo → IProp GF)
    (a b : UInt64) (base_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_id id1 id2 id8 : AllocId) (ret_ba ba1 ba2 ba8 : Int) (th_l : Thread (BasicMem X86_64)) : IProp GF :=
  iprop(∃ (cur_a cur_b : UInt64) (fr_l : StackFrame (BasicMem X86_64)),
    ⌜th_l.stack = (ci.callers ++ [ci.caller_fr]) ++ [fr_l] ∧ th_l.state = .Enabled ∧ th_l.unwind_payloads = ci.up ∧
      fr_l.func = ctx.mfn ∧ fr_l.locals = base_locals ∧ LLBC.IrisExt.specMapSorted fr_l.locals ∧
      Nat.gcd cur_a.toNat cur_b.toNat = Nat.gcd a.toNat b.toNat⌝ ∗
    live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat cur_a.toNat)) gcdU64Ty ∗
    live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat cur_b.toNat)) gcdU64Ty ∗
    stackSlotTok X86_64 id8 .Stack ba8 gcdBoolSz gcdBoolAl ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id8 ba8) (.own 1) MiniRust.Ty.Bool ∗
    AstRetToken ctx ci TermPost ((gcdSpec a b).Post ci.γt) ∗
    stackSlotTok X86_64 ret_id .Stack ret_ba gcdU64Sz gcdU64Al ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace ret_id ret_ba) (.own 1) gcdU64Ty ∗
    stackSlotTok X86_64 id1 .Stack ba1 gcdU64Sz gcdU64Al ∗ stackSlotTok X86_64 id2 .Stack ba2 gcdU64Sz gcdU64Al)

private noncomputable def gcdQAfter {pc0 : ProgCtx X86_64} (ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty)
    (ci : AstCallerInfo X86_64 ctx) (TermPost : TerminationInfo → IProp GF)
    (a b : UInt64) (base_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_id id1 id2 id8 : AllocId) (ret_ba ba1 ba2 ba8 : Int) (th_a : Thread (BasicMem X86_64)) : IProp GF :=
  iprop(∃ (cur_a : UInt64) (id3 id4 : AllocId) (ba3 ba4 : Int) (fr_a : StackFrame (BasicMem X86_64)) (b3 : Bool) (v4 : UInt64),
    ⌜th_a.stack = (ci.callers ++ [ci.caller_fr]) ++ [fr_a] ∧ th_a.state = .Enabled ∧ th_a.unwind_payloads = ci.up ∧
      fr_a.func = ctx.mfn ∧ fr_a.locals = (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 4⟩ ⟨ba4, some (id4, ())⟩ ∧
      LLBC.IrisExt.specMapSorted fr_a.locals ∧ cur_a.toNat = Nat.gcd a.toNat b.toNat⌝ ∗
    live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat cur_a.toNat)) gcdU64Ty ∗
    live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int 0) gcdU64Ty ∗
    stackSlotTok X86_64 id3 .Stack ba3 gcdBoolSz gcdBoolAl ∗ live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Bool b3) MiniRust.Ty.Bool ∗
    stackSlotTok X86_64 id4 .Stack ba4 gcdU64Sz gcdU64Al ∗ live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Int (Int.ofNat v4.toNat)) gcdU64Ty ∗
    stackSlotTok X86_64 id8 .Stack ba8 gcdBoolSz gcdBoolAl ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id8 ba8) (.own 1) MiniRust.Ty.Bool ∗
    AstRetToken ctx ci TermPost ((gcdSpec a b).Post ci.γt) ∗
    stackSlotTok X86_64 ret_id .Stack ret_ba gcdU64Sz gcdU64Al ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace ret_id ret_ba) (.own 1) gcdU64Ty ∗
    stackSlotTok X86_64 id1 .Stack ba1 gcdU64Sz gcdU64Al ∗ stackSlotTok X86_64 id2 .Stack ba2 gcdU64Sz gcdU64Al)

private theorem gcd_continue_step {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {a b : UInt64} {base_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {ret_id id1 id2 id8 : AllocId} {ret_ba ba1 ba2 ba8 : Int}
    {cont : Thread (BasicMem X86_64) → IProp GF} {th_j : Thread (BasicMem X86_64)}
    (st_rest : AstState X86_64 ctx ci [.Continue 0]) (hsr_j : Thread.SameRuntime th_j st_rest.th) :
    (gcdInv ctx ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8 th_j ∗
      (▷ ∀ th_end, (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
          gcdInv ctx ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8 th_next) -∗ cont th_end)) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask [.Continue 0]
        (astLoopPost ci LAstPost.empty cont (gcdQAfter ctx ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8)) st_rest := by
  iintro ⟨Hinv_j, Hih⟩; last_continue; inext; iintro %th' %hsr'; iapply Hih; iintro %th_next %⟨hsr_next, _⟩
  iunfold gcdInv at Hinv_j
  icases Hinv_j with ⟨%ja, %jb, %fr_j, %⟨hth_j, hst_j_en, hup_j, hfr_j_func, hfr_j_locs, hfr_j_sort, hgcd_j⟩,
    Hp1j, Hp2j, Htok8j, Hun8j, Htokj, Htok_retj, Hret_uninitj, Htok1j, Htok2j⟩
  have hth_j_eq : th_j = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_j], state := .Enabled, unwind_payloads := ci.up } := by
    rcases th_j with ⟨stk, se, up⟩; dsimp only at hth_j hst_j_en hup_j; subst hth_j hst_j_en hup_j; rfl
  obtain ⟨fr_next, hst_next, hfr_next_func, hfr_next_locs⟩ := gcd_sameRuntime_frame ((hsr_j.trans hsr').trans hsr_next) hth_j_eq
  iunfold gcdInv; iexists ja, jb, fr_next
  isplitr; · (ipureintro; exact ⟨by rw [hst_next], by rw [hst_next], by rw [hst_next], by rw [hfr_next_func, hfr_j_func], by rw [hfr_next_locs, hfr_j_locs], by rw [hfr_next_locs]; exact hfr_j_sort, hgcd_j⟩)
  iframe

private theorem gcd_epilogue_wp (P : GcdPC)
    (ci : AstCallerInfo X86_64 (gcdFunCtx (GF := GF) P)) (TermPost : TerminationInfo → IProp GF) (a b : UInt64)
    (base_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_id id1 id2 id8 : AllocId) (ret_ba ba1 ba2 ba8 : Int)
    (hret_ty_eq : ci.callee_ret_ty = gcdU64Ty) (hret_fty : gcdMfn.locals.get gcdMfn.ret = some gcdU64Ty)
    (hbl_get0 : base_locals.get ⟨mkName 0⟩ = some ⟨ret_ba, some (ret_id, ())⟩)
    (hbl_get1 : base_locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩)
    (hbl_none : ∀ loc : LocalName, loc ≠ ⟨mkName 0⟩ → loc ≠ ⟨mkName 1⟩ → loc ≠ ⟨mkName 2⟩ → loc ≠ ⟨mkName 8⟩ → base_locals.get loc = none)
    (hperm_base : List.Perm base_locals.entries
      ((gcdMfn.ret, ⟨ret_ba, some (ret_id, ())⟩) :: [(⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]))
    {th_brk : Thread (BasicMem X86_64)} (st_rest : AstState X86_64 (gcdFunCtx (GF := GF) P) ci gcdEpilogueStmts)
    (hsr_brk : Thread.SameRuntime th_brk st_rest.th) :
    (alloc_info (T := X86_64) ret_id .Stack ret_ba gcdU64Sz gcdU64Al ∗ alloc_info (T := X86_64) id1 .Stack ba1 gcdU64Sz gcdU64Al ∗
      gcdQAfter (gcdFunCtx (GF := GF) P) ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8 th_brk) ⊢@{IProp GF}
      LAstWP (gcdFunCtx (GF := GF) P) ci TermPost ci.entryMask gcdEpilogueStmts LAstPost.empty st_rest := by
  let pc0 := gcdPc P; let ctx := gcdFunCtx (GF := GF) P
  iintro ⟨#Hinfo_ret, #Hinfo1, HQ⟩; iunfold gcdQAfter at HQ
  icases HQ with ⟨%cur_a, %id3, %id4, %ba3, %ba4, %fr_a, %b3, %v4, %⟨hth_a, hst_a_en, hup_a, hfunc_a, hlocs_a, hsort_a, hcur_a_eq⟩,
    Hp1, Hp2, Htok3, Hp3, Htok4, Hp4, Htok8, Hun8, Htok, Htok_ret, Hret_uninit, Htok1, Htok2⟩
  have hth_a_eq : th_brk = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_a], state := .Enabled, unwind_payloads := ci.up } := by
    rcases th_brk with ⟨stk, se, up⟩; dsimp only at hth_a hst_a_en hup_a; subst hth_a hst_a_en hup_a; rfl
  iapply (gcd_step_dead hsr_brk hth_a_eq rfl gcdMfn_local_4 gcdU64_layout gcdU64_wf id4 ba4 (.Int (Int.ofNat v4.toNat))
    (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩) hlocs_a (by rw [g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hp4]; { iexact Hp4 }; iintro %fr_sd3 %st_sd3 %⟨hfunc3, hlocs3, hst3⟩
  iapply (gcd_step_dead (gcd_sr hst3) hst3 rfl gcdMfn_local_3 gcdBool_layout gcdBool_wf id3 ba3 (.Bool b3)
    base_locals hlocs3 (hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }; iintro %fr_ass %st_ass %⟨hfunc_ass, hlocs_ass, hst_ass⟩
  iapply (gcd_step_assign_u64 false rfl rfl rfl rfl rfl (Or.inl rfl) hst_ass ret_id id1 ret_ba ba1 unitValue cur_a
    (by rw [hfunc_ass]; exact hret_fty) (by rw [hfunc_ass]; exact gcdMfn_local_1) (by rw [hlocs_ass]; exact hbl_get0) (by rw [hlocs_ass]; exact hbl_get1))
  isplitr; { iexact Hinfo_ret }; isplitr; { iexact Hinfo1 }; isplitl [Hret_uninit]; { dsimp only [cond]; iexact Hret_uninit }; isplitl [Hp1]; { iexact Hp1 }
  iintro %st_ret %hsr_ret ⟨Hret_pts, Hp1⟩; obtain ⟨fr_ret, hst_ret, _, hfr_ret_locs⟩ := gcd_sameRuntime_frame hsr_ret hst_ass
  let ret_ptr : ThinPointer (BasicProvenance Unit) := ⟨ret_ba, some (ret_id, ())⟩
  let ptr1 : ThinPointer (BasicProvenance Unit) := ⟨ba1, some (id1, ())⟩
  let ptr2 : ThinPointer (BasicProvenance Unit) := ⟨ba2, some (id2, ())⟩
  let ptr8 : ThinPointer (BasicProvenance Unit) := ⟨ba8, some (id8, ())⟩
  let rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit)) := [(⟨mkName 8⟩, ptr8), (⟨mkName 1⟩, ptr1), (⟨mkName 2⟩, ptr2)]
  have hperm_ret : List.Perm fr_ret.locals.entries ((ctx.mfn.ret, ret_ptr) :: rest_slots) := by rw [hfr_ret_locs, hlocs_ass]; exact hperm_base
  iapply (last_return_entry fr_ret (by rw [hst_ret, stack_getLast?]) ret_ptr (.Int (Int.ofNat cur_a.toNat)) ret_id gcdU64Sz gcdU64Al rest_slots hperm_ret rfl
    (by rw [hret_ty_eq]; exact gcdU64_layout) (by rw [hret_ty_eq]; exact gcdU64_wf) (by rw [hret_ty_eq]; exact gcdU64_noSafePtrs))
  isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hret_pts]; { rw [hret_ty_eq]; dsimp only [stackPlace]; iexact Hret_pts }
  isplitl [Htok8 Hun8 Htok1 Hp1 Htok2 Hp2]
  · dsimp only [listSep, rest_slots]
    isplitl [Htok8 Hun8]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 8⟩ ptr8 id8 gcdBoolSz gcdBoolAl MiniRust.Ty.Bool gcdMfn_local_8 gcdBool_layout rfl); isplitl [Htok8]; { iexact Htok8 }; dsimp only [stackPlace]; iexact Hun8 }
    isplitl [Htok1 Hp1]; { iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 1⟩ ptr1 id1 gcdU64Sz gcdU64Al (.Int (Int.ofNat cur_a.toNat)) gcdU64Ty gcdMfn_local_1 gcdU64_layout rfl); isplitl [Htok1]; { iexact Htok1 }; dsimp only [stackPlace]; iexact Hp1 }
    isplitl [Htok2 Hp2]; { iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 2⟩ ptr2 id2 gcdU64Sz gcdU64Al (.Int 0) gcdU64Ty gcdMfn_local_2 gcdU64_layout rfl); isplitl [Htok2]; { iexact Htok2 }; dsimp only [stackPlace]; iexact Hp2 }
    ipureintro; trivial
  isplitl [Htok]; · iexact Htok
  dsimp only [gcdSpec]; ipureintro; rw [hcur_a_eq]

private theorem gcd_branch0_part2 (P : GcdPC)
    (ci : AstCallerInfo X86_64 (gcdFunCtx (GF := GF) P)) (TermPost : TerminationInfo → IProp GF)
    (a b : UInt64) (base_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_id id1 id2 id8 : AllocId) (ret_ba ba1 ba2 ba8 : Int)
    (hbl_get1 : base_locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩)
    (hbl_get2 : base_locals.get ⟨mkName 2⟩ = some ⟨ba2, some (id2, ())⟩)
    (hbl_none : ∀ loc : LocalName, loc ≠ ⟨mkName 0⟩ → loc ≠ ⟨mkName 1⟩ → loc ≠ ⟨mkName 2⟩ → loc ≠ ⟨mkName 8⟩ → base_locals.get loc = none)
    (hbl_sort : LLBC.IrisExt.specMapSorted base_locals)
    (cur_a cur_b rem : UInt64) (id3 id5 : AllocId) (ba3 ba5 : Int) (b3 : Bool) (fr_p2 : StackFrame (BasicMem X86_64))
    (hlocs_p2 : fr_p2.locals = (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 5⟩ ⟨ba5, some (id5, ())⟩)
    (hgcd_next : Nat.gcd cur_b.toNat rem.toNat = Nat.gcd a.toNat b.toNat)
    {cont : Thread (BasicMem X86_64) → IProp GF} (st2 : AstState X86_64 (gcdFunCtx (GF := GF) P) ci gcdBranch0Part2Stmts)
    (hst2 : st2.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_p2], state := .Enabled, unwind_payloads := ci.up }) :
    (alloc_info (T := X86_64) ret_id .Stack ret_ba gcdU64Sz gcdU64Al ∗ alloc_info (T := X86_64) id1 .Stack ba1 gcdU64Sz gcdU64Al ∗
      alloc_info (T := X86_64) id2 .Stack ba2 gcdU64Sz gcdU64Al ∗ alloc_info (T := X86_64) id8 .Stack ba8 gcdBoolSz gcdBoolAl ∗
      alloc_info (T := X86_64) id3 .Stack ba3 gcdBoolSz gcdBoolAl ∗ alloc_info (T := X86_64) id5 .Stack ba5 gcdU64Sz gcdU64Al ∗
      live_place_pts X86_64 (gcdPc P).env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat cur_a.toNat)) gcdU64Ty ∗
      live_place_pts X86_64 (gcdPc P).env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat cur_b.toNat)) gcdU64Ty ∗
      stackSlotTok X86_64 id3 .Stack ba3 gcdBoolSz gcdBoolAl ∗ live_place_pts X86_64 (gcdPc P).env (stackPlace id3 ba3) (.own 1) (.Bool b3) MiniRust.Ty.Bool ∗
      stackSlotTok X86_64 id5 .Stack ba5 gcdU64Sz gcdU64Al ∗ live_place_pts X86_64 (gcdPc P).env (stackPlace id5 ba5) (.own 1) (.Int (Int.ofNat rem.toNat)) gcdU64Ty ∗
      stackSlotTok X86_64 id8 .Stack ba8 gcdBoolSz gcdBoolAl ∗ live_place_pts X86_64 (gcdPc P).env (stackPlace id8 ba8) (.own 1) (.Bool false) MiniRust.Ty.Bool ∗
      AstRetToken (gcdFunCtx (GF := GF) P) ci TermPost ((gcdSpec a b).Post ci.γt) ∗
      stackSlotTok X86_64 ret_id .Stack ret_ba gcdU64Sz gcdU64Al ∗ live_place_pts_uninit X86_64 (gcdPc P).env (stackPlace ret_id ret_ba) (.own 1) gcdU64Ty ∗
      stackSlotTok X86_64 id1 .Stack ba1 gcdU64Sz gcdU64Al ∗ stackSlotTok X86_64 id2 .Stack ba2 gcdU64Sz gcdU64Al) ⊢@{IProp GF}
      LAstWP (gcdFunCtx (GF := GF) P) ci TermPost ci.entryMask gcdBranch0Part2Stmts
        (LAstPost.switchBranch (gcdInv (gcdFunCtx (GF := GF) P) ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8)
          (astLoopPost ci LAstPost.empty cont (gcdQAfter (gcdFunCtx (GF := GF) P) ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8))) st2 := by
  let pc0 := gcdPc P; let ctx := gcdFunCtx (GF := GF) P
  iintro ⟨#Hinfo_ret, #Hinfo1, #Hinfo2, #Hinfo8, #Hinfo3, #Hinfo5,
    Hp1, Hp2, Htok3, Hp3, Htok5, Hp5, Htok8, Hp8, Htok, Htok_ret, Hret_uninit, Htok1, Htok2⟩
  iapply (gcd_step_move_tmp_u64 rfl rfl rfl rfl rfl (by decide) (by decide) hst2 rfl gcdMfn_local_9 gcdMfn_local_1 gcdMfn_local_2
    (by rw [hlocs_p2, g_ne, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)) id1 id2 ba1 ba2
    (.Int (Int.ofNat cur_a.toNat)) cur_b (by rw [hlocs_p2, g_ne, g_ne]; exact hbl_get1) (by rw [hlocs_p2, g_ne, g_ne]; exact hbl_get2))
  isplitr; { iexact Hinfo1 }; isplitr; { iexact Hinfo2 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hp2]; { iexact Hp2 }
  iintro %fr_p15 %st_p15 %⟨_, hlocs_15, hst_15⟩ ⟨Hp1, Hp2⟩
  iapply (gcd_step_move_tmp_u64 rfl rfl rfl rfl rfl (by decide) (by decide) hst_15 rfl gcdMfn_local_10 gcdMfn_local_2 gcdMfn_local_5
    (by rw [hlocs_15, hlocs_p2, g_ne, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)) id2 id5 ba2 ba5
    (.Int (Int.ofNat cur_b.toNat)) rem (by rw [hlocs_15, hlocs_p2, g_ne, g_ne]; exact hbl_get2) (by rw [hlocs_15, hlocs_p2]; exact g_self _ _ _))
  isplitr; { iexact Hinfo2 }; isplitr; { iexact Hinfo5 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hp5]; { iexact Hp5 }
  iintro %fr_p19 %st_p19 %⟨_, hlocs_19, hst_19⟩ ⟨Hp2, Hp5⟩
  iapply (gcd_step_dead (gcd_sr hst_19) hst_19 rfl gcdMfn_local_5 gcdU64_layout gcdU64_wf id5 ba5 (.Int (Int.ofNat rem.toNat))
    (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩) (by rw [hlocs_19, hlocs_15, hlocs_p2])
    (by rw [g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hp5]; { iexact Hp5 }; iintro %fr_p20 %st_p20 %⟨hfunc_20, hlocs_20, hst_20⟩
  iapply (gcd_step_dead (gcd_sr hst_20) hst_20 rfl gcdMfn_local_3 gcdBool_layout gcdBool_wf id3 ba3 (.Bool b3)
    base_locals hlocs_20 (hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }; iintro %fr_end %st_end %⟨hfunc_end, hlocs_end, hst_end⟩
  iapply last_nil; dsimp only [LAstPost.switchBranch]
  ihave Hun8 := live_place_pts_to_uninit pc0.env (stackPlace id8 ba8) (.own 1) (.Bool false) MiniRust.Ty.Bool $$ Hp8
  iunfold gcdInv; iexists cur_b, rem, fr_end
  isplitr; { ipureintro; exact ⟨by rw [hst_end], by rw [hst_end], by rw [hst_end], hfunc_end, hlocs_end, by rw [hlocs_end]; exact hbl_sort, hgcd_next⟩ }; iframe

private theorem gcd_branch0_part1 (P : GcdPC)
    (ci : AstCallerInfo X86_64 (gcdFunCtx (GF := GF) P)) (TermPost : TerminationInfo → IProp GF)
    (a b : UInt64) (base_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_id id1 id2 id8 : AllocId) (ret_ba ba1 ba2 ba8 : Int)
    (hbl_get1 : base_locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩)
    (hbl_get2 : base_locals.get ⟨mkName 2⟩ = some ⟨ba2, some (id2, ())⟩)
    (hbl_get8 : base_locals.get ⟨mkName 8⟩ = some ⟨ba8, some (id8, ())⟩)
    (hbl_none : ∀ loc : LocalName, loc ≠ ⟨mkName 0⟩ → loc ≠ ⟨mkName 1⟩ → loc ≠ ⟨mkName 2⟩ → loc ≠ ⟨mkName 8⟩ → base_locals.get loc = none)
    (hbl_sort : LLBC.IrisExt.specMapSorted base_locals)
    (cur_a cur_b : UInt64) (id3 id4 : AllocId) (ba3 ba4 : Int) (b3 : Bool) (v4 : UInt64) (fr4 : StackFrame (BasicMem X86_64))
    (hlocs4 : fr4.locals = (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 4⟩ ⟨ba4, some (id4, ())⟩)
    (hgcd_inv : Nat.gcd cur_a.toNat cur_b.toNat = Nat.gcd a.toNat b.toNat) (hcb : cur_b ≠ 0)
    {cont : Thread (BasicMem X86_64) → IProp GF} (st4 : Thread (BasicMem X86_64))
    (hst4 : st4 = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := ci.up })
    (st_br : AstState X86_64 (gcdFunCtx (GF := GF) P) ci gcdBranch0Blk.statements) (hsr_br : Thread.SameRuntime st4 st_br.th) :
    (alloc_info (T := X86_64) ret_id .Stack ret_ba gcdU64Sz gcdU64Al ∗ alloc_info (T := X86_64) id1 .Stack ba1 gcdU64Sz gcdU64Al ∗
      alloc_info (T := X86_64) id2 .Stack ba2 gcdU64Sz gcdU64Al ∗ alloc_info (T := X86_64) id8 .Stack ba8 gcdBoolSz gcdBoolAl ∗
      alloc_info (T := X86_64) id3 .Stack ba3 gcdBoolSz gcdBoolAl ∗
      live_place_pts X86_64 (gcdPc P).env (stackPlace id1 ba1) (.own 1) (.Int (Int.ofNat cur_a.toNat)) gcdU64Ty ∗
      live_place_pts X86_64 (gcdPc P).env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat cur_b.toNat)) gcdU64Ty ∗
      stackSlotTok X86_64 id3 .Stack ba3 gcdBoolSz gcdBoolAl ∗ live_place_pts X86_64 (gcdPc P).env (stackPlace id3 ba3) (.own 1) (.Bool b3) MiniRust.Ty.Bool ∗
      stackSlotTok X86_64 id4 .Stack ba4 gcdU64Sz gcdU64Al ∗ live_place_pts X86_64 (gcdPc P).env (stackPlace id4 ba4) (.own 1) (.Int (Int.ofNat v4.toNat)) gcdU64Ty ∗
      stackSlotTok X86_64 id8 .Stack ba8 gcdBoolSz gcdBoolAl ∗ live_place_pts_uninit X86_64 (gcdPc P).env (stackPlace id8 ba8) (.own 1) MiniRust.Ty.Bool ∗
      AstRetToken (gcdFunCtx (GF := GF) P) ci TermPost ((gcdSpec a b).Post ci.γt) ∗
      stackSlotTok X86_64 ret_id .Stack ret_ba gcdU64Sz gcdU64Al ∗ live_place_pts_uninit X86_64 (gcdPc P).env (stackPlace ret_id ret_ba) (.own 1) gcdU64Ty ∗
      stackSlotTok X86_64 id1 .Stack ba1 gcdU64Sz gcdU64Al ∗ stackSlotTok X86_64 id2 .Stack ba2 gcdU64Sz gcdU64Al) ⊢@{IProp GF}
      LAstWP (gcdFunCtx (GF := GF) P) ci TermPost ci.entryMask gcdBranch0Blk.statements
        (LAstPost.switchBranch (gcdInv (gcdFunCtx (GF := GF) P) ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8)
          (astLoopPost ci LAstPost.empty cont (gcdQAfter (gcdFunCtx (GF := GF) P) ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8))) st_br := by
  let pc0 := gcdPc P; let ctx := gcdFunCtx (GF := GF) P
  iintro ⟨#Hinfo_ret, #Hinfo1, #Hinfo2, #Hinfo8, #Hinfo3, Hp1, Hp2, Htok3, Hp3, Htok4, Hp4, Htok8, Hun8, Htok, Htok_ret, Hret_uninit, Htok1, Htok2⟩
  iapply (last_append (stmts₁ := gcdBranch0Part1Stmts) (stmts₂ := gcdBranch0Part2Stmts))
  iintro %st_p1 %hst_p1; have hsr_p1 : Thread.SameRuntime st4 st_p1.th := by rw [hst_p1]; exact hsr_br
  iapply (gcd_step_dead hsr_p1 hst4 rfl gcdMfn_local_4 gcdU64_layout gcdU64_wf id4 ba4 (.Int (Int.ofNat v4.toNat))
    (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩) hlocs4
    (by rw [g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hp4]; { iexact Hp4 }; iintro %fr_5a %st_5a %⟨hfunc_5a, hlocs_5a, hst_5a⟩
  iapply (gcd_step_live fr_5a (gcd_sr hst_5a) hst_5a rfl gcdMfn_local_5 gcdU64_layout gcdU64_wf
    (by rw [hlocs_5a, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  iintro %id5 %ba5 %fr_5 %st_5 %⟨hfr5_func, hfr5_loc, hst_5⟩ ⟨#Hinfo5, Htok5, Hun5⟩
  have hlocs5 : fr_5.locals = (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 5⟩ ⟨ba5, some (id5, ())⟩ := by rw [hfr5_loc, hlocs_5a]
  iapply (gcd_step_live_copy_u64 rfl rfl rfl rfl rfl (by decide) hst_5 rfl gcdMfn_local_6 gcdMfn_local_1
    (by rw [hlocs5, g_ne, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)) id1 ba1 cur_a
    (by rw [hlocs5, g_ne, g_ne]; exact hbl_get1))
  isplitr; { iexact Hinfo1 }; isplitl [Hp1]; { iexact Hp1 }
  iintro %id6 %ba6 %fr_6 %st_a6 %⟨hfr6_func, hfr6_loc, hst_a6⟩ ⟨#Hinfo6, Htok6, Hp6, Hp1⟩
  have hlocs6 : fr_6.locals = ((base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 5⟩ ⟨ba5, some (id5, ())⟩).insertOnly ⟨mkName 6⟩ ⟨ba6, some (id6, ())⟩ := by rw [hfr6_loc, hlocs5]
  iapply (gcd_step_live_copy_u64 rfl rfl rfl rfl rfl (by decide) hst_a6 rfl gcdMfn_local_7 gcdMfn_local_2
    (by rw [hlocs6, g_ne, g_ne, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)) id2 ba2 cur_b
    (by rw [hlocs6, g_ne, g_ne, g_ne]; exact hbl_get2))
  isplitr; { iexact Hinfo2 }; isplitl [Hp2]; { iexact Hp2 }
  iintro %id7 %ba7 %fr_a7 %st_a7 %⟨hfr_a7_func, hfr_a7_loc, hst_a7⟩ ⟨#Hinfo7, Htok7, Hp7, Hp2⟩
  have hlocs7 : fr_a7.locals = (((base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 5⟩ ⟨ba5, some (id5, ())⟩).insertOnly ⟨mkName 6⟩ ⟨ba6, some (id6, ())⟩).insertOnly ⟨mkName 7⟩ ⟨ba7, some (id7, ())⟩ := by rw [hfr_a7_loc, hlocs6]
  have hget8_a7 : fr_a7.locals.get ⟨mkName 8⟩ = some ⟨ba8, some (id8, ())⟩ := by rw [hlocs7, g_ne, g_ne, g_ne, g_ne]; exact hbl_get8
  iapply (gcd_step_assign_rel_zero rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) hst_a7 id8 id7 ba8 ba7 cur_b
    (by rw [hfr_a7_func]; exact gcdMfn_local_8) (by rw [hfr_a7_func]; exact gcdMfn_local_7) hget8_a7 (by rw [hlocs7]; exact g_self _ _ _))
  isplitr; { iexact Hinfo8 }; isplitr; { iexact Hinfo7 }; isplitl [Hun8]; { iexact Hun8 }; isplitl [Hp7]; { iexact Hp7 }
  iintro %st_a8 %hsr_a8 ⟨Hp8, Hp7⟩; irevert Hp8; simp [hcb]; iintro Hp8
  last_assert; iintro %mCond %mmCond %⟨hsl, hsi⟩
  rw [gcd_opLowers_moveLocal hsl] at hsi; rw [gcd_valueInst_loadLocal hsi]
  obtain ⟨fr_a8, hst_a8, hfr_a8_func, hfr_a8_locs⟩ := gcd_sameRuntime_frame hsr_a8 hst_a7
  have hcur_a8 : st_a8.th.curFrame = .ret fr_a8 := by rw [hst_a8]; exact Thread.curFrame_append_singleton (ci.callers ++ [ci.caller_fr]) fr_a8 .Enabled ci.up
  ihave #Hlp8_a8 := gcd_localPlace_of_allocInfo fr_a8 8 id8 ba8 MiniRust.Ty.Bool gcdBoolSz gcdBoolAl (by rw [hfr_a8_func, hfr_a7_func]; exact gcdMfn_local_8) (by rw [hfr_a8_locs]; exact hget8_a7) $$ Hinfo8
  ihave Hlv_as := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st_a8.th fr_a8 8 id8 ba8 MiniRust.Ty.Bool gcdBoolSz gcdBoolAl (.own 1) (.Bool false) hcur_a8 gcdBool_wf gcdBool_noSafePtrs $$ Hlp8_a8 Hp8
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp1 Hp2 Hp6 Hp7 Htok3 Hp3 Htok5 Hun5 Htok6 Htok7 Htok8 Htok Htok_ret Hret_uninit Htok1 Htok2] Hlv_as
  iintro %v_s %ty_s ⟨⟨%hv_s, %hty_s⟩, Hp8⟩; subst hv_s hty_s; iexists false; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }
  iintro %st_as %hsr_as
  let rem : UInt64 := UInt64.ofNat (cur_a.toNat % cur_b.toNat)
  have hcb_pos : 0 < cur_b.toNat := Nat.pos_of_ne_zero fun h0 => hcb (by rw [← @UInt64.ofNat_toNat cur_b, h0]; rfl)
  have hrem_nat : rem.toNat = cur_a.toNat % cur_b.toNat := by dsimp only [rem]; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hcb_pos) cur_b.toNat_lt_size)]
  have hgcd_next : Nat.gcd cur_b.toNat rem.toNat = Nat.gcd a.toNat b.toNat := by rw [hrem_nat, Nat.gcd_comm cur_b.toNat, ← Nat.gcd_rec, Nat.gcd_comm]; exact hgcd_inv
  last_assign_uninit; iintro %mDest %mRval %mmDest %mmRval %⟨hpl, hrl, hpi, hvi⟩
  rw [gcd_placeLowers_local hpl] at hpi; rw [gcd_placeInst_local hpi]
  rcases gcd_rvalueLowers_binOp (by decide) ⟨_, rfl⟩ ⟨_, rfl⟩ hrl with ⟨pbo, mop1, mop2, rfl, hop1, hop2, _, _, hrem⟩
  rw [hrem rfl, gcd_opLowers_moveLocal hop1, gcd_opLowers_moveLocal hop2] at hvi
  rcases gcd_valueInst_binOp_int hvi with ⟨m1, m2, rfl, hm1, hm2⟩; rw [gcd_valueInst_loadLocal hm1, gcd_valueInst_loadLocal hm2]
  obtain ⟨fr_as, hst_as, hfr_as_func, hfr_as_locs⟩ := gcd_sameRuntime_frame hsr_as hst_a8
  have hcur_as : st_as.th.curFrame = .ret fr_as := by rw [hst_as]; exact Thread.curFrame_append_singleton (ci.callers ++ [ci.caller_fr]) fr_as .Enabled ci.up
  have hlocs_as : fr_as.locals = fr_a7.locals := by rw [hfr_as_locs, hfr_a8_locs]
  have hget5_as : fr_as.locals.get ⟨mkName 5⟩ = some ⟨ba5, some (id5, ())⟩ := by rw [hlocs_as, hlocs7, g_ne, g_ne]; exact g_self _ _ _
  have hget6_as : fr_as.locals.get ⟨mkName 6⟩ = some ⟨ba6, some (id6, ())⟩ := by rw [hlocs_as, hlocs7, g_ne]; exact g_self _ _ _
  have hget7_as : fr_as.locals.get ⟨mkName 7⟩ = some ⟨ba7, some (id7, ())⟩ := by rw [hlocs_as, hlocs7]; exact g_self _ _ _
  ihave #Hlp5_as := gcd_localPlace_of_allocInfo fr_as 5 id5 ba5 gcdU64Ty gcdU64Sz gcdU64Al (by rw [hfr_as_func, hfr_a8_func, hfr_a7_func]; exact gcdMfn_local_5) hget5_as $$ Hinfo5
  ihave #Hlp6_as := gcd_localPlace_of_allocInfo fr_as 6 id6 ba6 gcdU64Ty gcdU64Sz gcdU64Al (by rw [hfr_as_func, hfr_a8_func, hfr_a7_func]; exact gcdMfn_local_6) hget6_as $$ Hinfo6
  ihave #Hlp7_as := gcd_localPlace_of_allocInfo fr_as 7 id7 ba7 gcdU64Ty gcdU64Sz gcdU64Al (by rw [hfr_as_func, hfr_a8_func, hfr_a7_func]; exact gcdMfn_local_7) hget7_as $$ Hinfo7
  iapply (gcd_lplace_local_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st_as.th fr_as 5 id5 ba5 gcdU64Ty gcdU64Sz gcdU64Al _ hcur_as)
  isplitr; · iexact Hlp5_as
  ihave Hlv_rem := gcd_eval_rem_u64 (hpc0 := rfl) ctx.κ ci.γt ci.γf TermPost ci.tid (F := ci.entryMask) st_as.th fr_as 6 7 id6 id7 ba6 ba7 cur_a cur_b hcur_as hcb $$ [Hp6 Hp7]
  · isplitr; { iexact Hlp6_as }; isplitr; { iexact Hlp7_as }; isplitl [Hp6]; { iexact Hp6 }; iexact Hp7
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun5 Hp1 Hp2 Hp8 Htok3 Hp3 Htok5 Htok6 Htok7 Htok8 Htok Htok_ret Hret_uninit Htok1 Htok2] Hlv_rem
  iintro %v_s %ty_s ⟨⟨%hv_s, %hty_s⟩, Hp6, Hp7⟩; subst hv_s hty_s; rw [← hrem_nat]
  isplitr; { ipureintro; exact ⟨rfl, gcd_widePtrWf, gcdU64_wf, gcdU64_noSafePtrs⟩ }
  isplitl [Hun5]; { iexact Hun5 }; isplitr; { iapply (gcdU64_val_valid (GF := GF) pc0.env rem) }
  have hretag5 : (Bool.and (rvalueNeedsRetag (.BinaryOp (.Rem .UB) (.Move { kind := .Local 6, ty := gcdLLBCU64Ty }) (.Move { kind := .Local 7, ty := gcdLLBCU64Ty })))
      (!tyDefinitelyNoRetag ctx.krate gcdLLBCU64Ty)) = false := by change Bool.and _ (!tyDefinitelyNoRetag gcdCrate _) = false; rw [gcd_noRetag_u64]; simp
  rw [hretag5]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hp5 %st_a5 %hsr_a5
  iapply (gcd_step_dead hsr_a5 hst_as rfl gcdMfn_local_7 gcdU64_layout gcdU64_wf id7 ba7 (.Int (Int.ofNat cur_b.toNat)) fr_6.locals (by rw [hlocs_as, hlocs7, hlocs6])
    (by rw [hlocs6, g_ne, g_ne, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hp7]; { iexact Hp7 }; iintro %fr_10p %st_10p %⟨hfunc_10p, hlocs_10p, hst_10p⟩
  iapply (gcd_step_dead (gcd_sr hst_10p) hst_10p rfl gcdMfn_local_6 gcdU64_layout gcdU64_wf id6 ba6 (.Int (Int.ofNat cur_a.toNat))
    ((base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 5⟩ ⟨ba5, some (id5, ())⟩) (by rw [hlocs_10p, hlocs6])
    (by rw [g_ne, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)))
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { iexact Hp6 }; iintro %fr_11p %st_11p %⟨hfunc_11p, hlocs_11p, hst_11p⟩
  iapply last_nil; dsimp only [LAstPost.withNormal]; iintro %st2 %hst2_eq
  have hst2_th : st2.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_11p], state := .Enabled, unwind_payloads := ci.up } := by rw [hst2_eq, hst_11p]
  iapply (gcd_branch0_part2 P ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8 hbl_get1 hbl_get2 hbl_none hbl_sort
    cur_a cur_b rem id3 id5 ba3 ba5 b3 fr_11p hlocs_11p hgcd_next st2 hst2_th)
  isplitr; { iexact Hinfo_ret }; isplitr; { iexact Hinfo1 }; isplitr; { iexact Hinfo2 }; isplitr; { iexact Hinfo8 }; isplitr; { iexact Hinfo3 }; isplitr; { iexact Hinfo5 }; iframe

/-- Structured LLBC AST verification of Euclidean `gcd(a, b)` for arbitrary `u64` inputs
    `a, b : UInt64`, returning `Int.ofNat (Nat.gcd a.toNat b.toNat)` with no UB/overflow. -/
theorem gcd_lfn_spec
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = gcdMonoProg) (hbdl : pc.bundle = gcdBundle)
    (TermPost : TerminationInfo → IProp GF) (a b : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost gcdMfn (gcdSpec (GF := GF) a b) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc; subst hpc hbdl
  let P : GcdPC := ⟨g_ptrs, f_ptrs, v_ptrs, out, err, ov, ptw, oe, ncs⟩
  let pc0 := gcdPc P; let ctx := gcdFunCtx (GF := GF) P
  change ⊢@{IProp GF} lfn_spec pc0 TermPost gcdMfn (gcdSpec (GF := GF) a b)
  last_enter_2arg ctx
  case hpre =>
    intro γt args; iunfold gcdSpec; iintro %hpre; isplitr; · (ipureintro; exact hpre)
    subst hpre; ipureintro; intro loc cval cty hmem
    have ha_eq : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := rfl; rw [ha_eq] at hmem
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact gcdMfn_local_1; exact gcdMfn_local_2
  intro ci ret_ptr arg_ptr₁ arg_ptr₂ v₁ v₂ ty₁ ty₂ fr0 st0
  iintro %hst Hpre Hret Ha1 Ha2 Htok
  iunfold gcdSpec at Hpre; icases Hpre with %hpre
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at hpre; rcases hpre with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hmfn_eq : ctx.mfn = gcdMfn := rfl
  have hret_ty_eq : ci.callee_ret_ty = gcdU64Ty := by have h := ci.hret_ty; rw [hmfn_eq] at h; erw [gcdMfn_local_0] at h; exact (Option.some.inj h).symm
  have hret_fty : gcdMfn.locals.get gcdMfn.ret = some gcdU64Ty := gcdMfn_local_0
  icases gcd_extract_ret_pts pc0.env fr0 ret_ptr ci.callee_ret_ty gcdU64Ty gcdU64Sz gcdU64Al hret_ty_eq gcdU64_layout $$ Hret
    with ⟨%ret_id, %ret_ba, %⟨hret_loc, hret_ptr_eq⟩, #Hinfo_ret, Htok_ret, Hret_uninit⟩
  icases gcd_extract_arg_u64 _ fr0 _ arg_ptr₁ (.Int (Int.ofNat a.toNat)) gcdU64Ty a rfl rfl (by rw [hst.2.1, hmfn_eq]; exact gcdMfn_local_1) $$ Ha1
    with ⟨%id1, %ba1, %⟨ha1_loc, ha1_ptr_eq⟩, #Hinfo1, Htok1, Hp1⟩
  icases gcd_extract_arg_u64 _ fr0 _ arg_ptr₂ (.Int (Int.ofNat b.toNat)) gcdU64Ty b rfl rfl (by rw [hst.2.1, hmfn_eq]; exact gcdMfn_local_2) $$ Ha2
    with ⟨%id2, %ba2, %⟨ha2_loc, ha2_ptr_eq⟩, #Hinfo2, Htok2, Hp2⟩
  subst hret_ptr_eq ha1_ptr_eq ha2_ptr_eq
  iapply (last_storageLive_skip (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) rfl)
  iintro %st_sl0 %hst_sl0
  have hget8_none : fr0.locals.get ⟨mkName 8⟩ = none := by
    apply localName_specMap_get_none_of_perm hst.2.2.2.2.1; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl | rfl <;> (dsimp only; (try rw [hmfn_eq]); decide)
  iapply (gcd_step_live fr0 (gcd_sr (hst_sl0.trans hst.1)) (hst_sl0.trans hst.1) rfl gcdMfn_local_8 gcdBool_layout gcdBool_wf hget8_none)
  iintro %id8 %ba8 %fr_pre %st_pre %⟨_, hfr_pre_loc, hst_pre_th⟩ ⟨#Hinfo8, Htok8, Hun8⟩
  let base_locals := fr_pre.locals
  have hbl_get0 : base_locals.get ⟨mkName 0⟩ = some ⟨ret_ba, some (ret_id, ())⟩ := by
    dsimp only [base_locals]; rw [hfr_pre_loc, g_ne]; have hret_n : ctx.mfn.ret = ⟨mkName 0⟩ := by rw [hmfn_eq]; rfl
    rw [← hret_n, ← hst.2.1]; exact hret_loc
  have hbl_get1 : base_locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ := by dsimp only [base_locals]; rw [hfr_pre_loc, g_ne]; exact ha1_loc
  have hbl_get2 : base_locals.get ⟨mkName 2⟩ = some ⟨ba2, some (id2, ())⟩ := by dsimp only [base_locals]; rw [hfr_pre_loc, g_ne]; exact ha2_loc
  have hbl_get8 : base_locals.get ⟨mkName 8⟩ = some ⟨ba8, some (id8, ())⟩ := by dsimp only [base_locals]; rw [hfr_pre_loc]; exact g_self _ _ _
  have hbl_none : ∀ loc : LocalName, loc ≠ ⟨mkName 0⟩ → loc ≠ ⟨mkName 1⟩ → loc ≠ ⟨mkName 2⟩ → loc ≠ ⟨mkName 8⟩ → base_locals.get loc = none := by
    intro loc hl0 hl1 hl2 hl8; dsimp only [base_locals]; rw [hfr_pre_loc, g_ne (h := hl8.symm)]
    apply localName_specMap_get_none_of_perm hst.2.2.2.2.1; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl | rfl; (rw [hmfn_eq]; exact hl0.symm); exact hl1.symm; exact hl2.symm
  have hperm_base : List.Perm base_locals.entries
      ((gcdMfn.ret, ⟨ret_ba, some (ret_id, ())⟩) :: [(⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]) := by
    have hperm0 : List.Perm fr0.locals.entries ((gcdMfn.ret, ⟨ret_ba, some (ret_id, ())⟩) :: [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]) := by
      rw [← hmfn_eq]; exact hst.2.2.2.2.1
    dsimp only [base_locals]; rw [hfr_pre_loc]
    exact (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr0.locals ⟨mkName 8⟩ ⟨ba8, some (id8, ())⟩ hget8_none).trans
      ((hperm0.cons (⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩)).trans (List.Perm.swap _ _ _))
  let Inv := gcdInv ctx ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8
  let Q_after := gcdQAfter ctx ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8
  last_loop_loeb Inv Q_after
  isplitl [Hp1 Hp2 Htok8 Hun8 Htok Htok_ret Hret_uninit Htok1 Htok2]
  · iintro %th0 %⟨hsr0, hat0⟩; rcases hat0 with ⟨fr_0, hth0, hfunc0, _, _, _, hsort0, _⟩
    have hlocs0 : fr_0.locals = base_locals := by have hcl := Thread.SameRuntime.curFrame_locals_eq hsr0; rw [hst_pre_th, hth0, stack_getLast?, stack_getLast?] at hcl; exact Option.some.inj hcl
    dsimp only [Inv]; iunfold gcdInv; iexists a, b, fr_0; isplitr; { ipureintro; exact ⟨by rw [hth0], by rw [hth0], by rw [hth0], hfunc0, hlocs0, hsort0, rfl⟩ }; iframe
  isplitr
  · iintro %st_body; imodintro; iintro %cont %hat_body Hinv Hih
    irevert Hinv; dsimp only [Inv]; iintro Hinv; iunfold gcdInv at Hinv
    icases Hinv with ⟨%cur_a, %cur_b, %fr_l, %⟨hth_l, hst_l_en, hup_l, hfr_l_func, hfr_l_locs, hfr_l_sort, hgcd_inv⟩, Hp1, Hp2, Htok8, Hun8, Htok, Htok_ret, Hret_uninit, Htok1, Htok2⟩
    have hth_l_eq : st_body.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_l], state := .Enabled, unwind_payloads := ci.up } := by
      cases h_th : st_body.th; rw [h_th] at hth_l hst_l_en hup_l; dsimp only at hth_l hst_l_en hup_l; subst hth_l hst_l_en hup_l; rfl
    iapply (gcd_step_live fr_l (gcd_sr hth_l_eq) hth_l_eq rfl gcdMfn_local_3 gcdBool_layout gcdBool_wf
      (by rw [hfr_l_locs]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)))
    iintro %id3 %ba3 %fr1 %st1 %⟨hfr1_func, hfr1_loc, hst1_th⟩ ⟨#Hinfo3, Htok3, Hun3⟩
    have hlocs1 : fr1.locals = base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩ := by rw [hfr1_loc, hfr_l_locs]
    iapply (gcd_step_live_copy_u64 rfl rfl rfl rfl rfl (by decide) hst1_th rfl gcdMfn_local_4 gcdMfn_local_2
      (by rw [hlocs1, g_ne]; exact hbl_none _ (by decide) (by decide) (by decide) (by decide)) id2 ba2 cur_b (by rw [hlocs1, g_ne]; exact hbl_get2))
    isplitr; { iexact Hinfo2 }; isplitl [Hp2]; { iexact Hp2 }
    iintro %id4 %ba4 %fr3 %st3 %⟨hfr3_func, hfr3_loc, hst3⟩ ⟨#Hinfo4, Htok4, Hp4, Hp2⟩
    have hlocs3 : fr3.locals = (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 4⟩ ⟨ba4, some (id4, ())⟩ := by rw [hfr3_loc, hlocs1]
    iapply (gcd_step_assign_rel_zero rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) hst3 id3 id4 ba3 ba4 cur_b
      (by rw [hfr3_func, hmfn_eq]; exact gcdMfn_local_3) (by rw [hfr3_func, hmfn_eq]; exact gcdMfn_local_4) (by rw [hlocs3, g_ne]; exact g_self _ _ _) (by rw [hlocs3]; exact g_self _ _ _))
    isplitr; { iexact Hinfo3 }; isplitr; { iexact Hinfo4 }; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp4]; { iexact Hp4 }
    iintro %st4 %hsr4 ⟨Hp3, Hp4⟩; irevert Hp3; simp; iintro Hp3
    last_if Inv; iintro %mScrut %mmScrut %⟨hsl, hsi⟩
    rw [gcd_opLowers_moveLocal hsl] at hsi; rw [gcd_valueInst_loadLocal hsi]
    obtain ⟨fr4, hst4, hfr4_func, hfr4_locs⟩ := gcd_sameRuntime_frame hsr4 hst3
    have hcur4 : st4.th.curFrame = .ret fr4 := by rw [hst4]; exact Thread.curFrame_append_singleton (ci.callers ++ [ci.caller_fr]) fr4 .Enabled ci.up
    have hlocs4 : fr4.locals = (base_locals.insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩).insertOnly ⟨mkName 4⟩ ⟨ba4, some (id4, ())⟩ := by rw [hfr4_locs, hlocs3]
    ihave #Hlp3_f4 := gcd_localPlace_of_allocInfo fr4 3 id3 ba3 MiniRust.Ty.Bool gcdBoolSz gcdBoolAl (by rw [hfr4_func, hfr3_func, hmfn_eq]; exact gcdMfn_local_3) (by rw [hlocs4, g_ne]; exact g_self _ _ _) $$ Hinfo3
    ihave Hlv_scr := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st4.th fr4 3 id3 ba3 MiniRust.Ty.Bool gcdBoolSz gcdBoolAl (.own 1) (.Bool (decide (cur_b ≠ 0))) hcur4 gcdBool_wf gcdBool_noSafePtrs $$ Hlp3_f4 Hp3
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp1 Hp2 Hp4 Htok3 Htok4 Htok8 Hun8 Htok Htok_ret Hret_uninit Htok1 Htok2 Hih] Hlv_scr
    iintro %v_s %ty_s ⟨⟨%hv_s, %hty_s⟩, Hp3⟩; subst hv_s hty_s; iexists (decide (cur_b ≠ 0))
    have hbl_sort : LLBC.IrisExt.specMapSorted base_locals := by rw [← hfr_l_locs]; exact hfr_l_sort
    by_cases hcb : cur_b = 0
    · iexists { statements := [Statement.Break 0] }; rw [show decide (cur_b ≠ 0) = false by simp [hcb]]
      isplitr; { ipureintro; refine ⟨rfl, rfl, ?_⟩; change ([_, { statements := [Statement.Break 0] }] : List MiniRust.LLBC.Block)[1]? = some { statements := [Statement.Break 0] }; rfl }
      isplitl [Hp1 Hp2 Hp3 Hp4 Htok3 Htok4 Htok8 Hun8 Htok Htok_ret Hret_uninit Htok1 Htok2]
      · iintro %st_br %hsr_br; last_break; iintro %th_brk %hsr_brk2
        obtain ⟨fr_brk, hst_brk, hfr_brk_func, hfr_brk_locs⟩ := gcd_sameRuntime_frame ((hsr4.trans hsr_br).trans hsr_brk2) hst3
        have hsort_brk : LLBC.IrisExt.specMapSorted fr_brk.locals := by rw [hfr_brk_locs, hlocs3]; exact LLBC.IrisExt.specMapSorted_insertOnly _ _ _ (LLBC.IrisExt.specMapSorted_insertOnly _ _ _ hbl_sort)
        have hca_gcd : cur_a.toNat = Nat.gcd a.toNat b.toNat := by simpa [hcb] using hgcd_inv
        dsimp only [Q_after]; iunfold gcdQAfter; iexists cur_a, id3, id4, ba3, ba4, fr_brk, false, 0
        isplitr; { ipureintro; exact ⟨by rw [hst_brk], by rw [hst_brk], by rw [hst_brk], by rw [hfr_brk_func, hfr3_func], by rw [hfr_brk_locs, hlocs3], hsort_brk, hca_gcd⟩ }
        irevert Hp2 Hp4; rw [hcb, show ((0 : UInt64).toNat : Int) = 0 from rfl, show Int.ofNat (0 : UInt64).toNat = 0 from rfl]; iintro Hp2 Hp4; iframe
      · iintro %th_j %st_rest %hsr_j Hinv_j; iapply (gcd_continue_step (GF := GF) st_rest hsr_j); iframe
    · rw [show decide (cur_b ≠ 0) = true by simp [hcb]]; iexists gcdBranch0Blk
      isplitr; { ipureintro; refine ⟨rfl, rfl, ?_⟩; change ([gcdBranch0Blk, { statements := [Statement.Break 0] }] : List MiniRust.LLBC.Block)[0]? = some gcdBranch0Blk; rfl }
      isplitl [Hp1 Hp2 Hp3 Hp4 Htok3 Htok4 Htok8 Hun8 Htok Htok_ret Hret_uninit Htok1 Htok2]
      · iintro %st_br %hsr_br
        iapply (gcd_branch0_part1 P ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8 hbl_get1 hbl_get2 hbl_get8 hbl_none hbl_sort cur_a cur_b id3 id4 ba3 ba4 true cur_b fr4 hlocs4 hgcd_inv hcb st4.th (by rw [hst4]) st_br hsr_br)
        isplitr; { iexact Hinfo_ret }; isplitr; { iexact Hinfo1 }; isplitr; { iexact Hinfo2 }; isplitr; { iexact Hinfo8 }; isplitr; { iexact Hinfo3 }; iframe
      · iintro %th_j %st_rest %hsr_j Hinv_j; iapply (gcd_continue_step (GF := GF) st_rest hsr_j); iframe
  · iintro %th_brk %st_rest %hsr_brk HQ
    iapply (gcd_epilogue_wp P ci TermPost a b base_locals ret_id id1 id2 id8 ret_ba ba1 ba2 ba8 hret_ty_eq hret_fty hbl_get0 hbl_get1 hbl_none hperm_base st_rest hsr_brk)
    isplitr; { iexact Hinfo_ret }; isplitr; { iexact Hinfo1 }; iexact HQ

end GcdSpec

/-! ## Section 4: Structured AST Verification of `main()` -/

section MainSpec

private theorem mainMfn_local_0 : mainMfn.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by cbv
private theorem mainMfn_local_1 : mainMfn.locals.get ⟨mkName 1⟩ = some gcdU64Ty := by cbv
private theorem mainMfn_local_2 : mainMfn.locals.get ⟨mkName 2⟩ = some MiniRust.unitTy := by cbv
private theorem mainMfn_local_3 : mainMfn.locals.get ⟨mkName 3⟩ = some gcdU64Ty := by cbv
private theorem gcdMfn_wf : Function.Wf X86_64 gcdMfn gcdMonoProg := by cbv
private theorem gcdMfn_localsValidSize : Function.localsValidSize X86_64 gcdMfn = true := by decide
private theorem printMfn_wf : Function.Wf X86_64 printMfn gcdMonoProg := by cbv
private theorem printMfn_localsValidSize : Function.localsValidSize X86_64 printMfn = true := by decide
private theorem gcdU64_abi : checkAbiCompatibility gcdU64Ty gcdU64Ty = .ret true := by cbv
private theorem gcdUnit_abi : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true :=
  checkAbiCompatibility_unitTy

private theorem gcd_noRetag_unit :
    tyDefinitelyNoRetag gcdCrate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }) = true := by cbv

private noncomputable def mainFunCtx {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (P : GcdPC) : AstFunCtx X86_64 GF (gcdPc P) SemCtx.empty := by
  last_mk_ctx (InstCtx.empty : InstCtx X86_64 GF (gcdPc P) SemCtx.empty) gcdTbl gcdCrate 8 mainFd mainPf mainMfn

private abbrev gcdEmptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }

private theorem gcd_calleeInst_fun {monoEnv : MonoEnv} {fid : MiniRust.LLBC.FunDeclId} {fnName : FnName}
    (h : CalleeInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv (.Fun { funId := fid, typeArgs := [], constArgs := [], traitRefs := [] }) (some fnName)) :
    gcdTbl.fnOfKey { funId := fid, env := gcdEmptyEnv } = some fnName := by
  have hres : resolveCalleeFull? X86_64 gcdBundle monoEnv (.Fun { funId := fid, typeArgs := [], constArgs := [], traitRefs := [] }) = .ok (.mono { funId := fid, env := gcdEmptyEnv }) := rfl
  cases h with | mono _ _ _ ha h1 _ => rw [hres] at ha; cases ha; exact h1 | _ => rw [hres] at *; simp at *

private theorem gcd_resolvePolyTy_3 (monoEnv : MonoEnv) : resolvePolyTy? X86_64 gcdBundle monoEnv 3 = .ok MiniRust.unitTy := by
  rw [resolvePolyTy?, resolvePoly?.eq_def]; dsimp only
  have h3 : getPolyTy? gcdBundle 3 = .ok (.Adt 0 [] [] []) := by unfold getPolyTy?; rw [gcdBundle_polyTypes_eq]; rfl
  rw [h3]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]; cbv

private theorem gcd_valueInst_unitTuple {monoEnv : MonoEnv} {mmV : ValueExpr}
    (h : ValueInst X86_64 gcdBundle gcdMonoProg gcdTbl monoEnv (.Tuple [] 3) mmV) : mmV = .Tuple [] MiniRust.unitTy := by
  cases h with | tuple _ _ _ _ hr hvl => rw [gcd_resolvePolyTy_3] at hr; cases hr; cases hvl; rfl

private theorem gcd_larg_const_u64 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} (κ : InstCtx X86_64 GF pc0 sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (tid : ThreadId) {F : CoPset}
    (th : Thread (BasicMem X86_64)) (v : Int) :
    ⊢@{IProp GF} LArgWP κ γt γf SpawnOblig NoErrPost tid ⊤ F F th (.ByValue (.Constant (.Int v) gcdU64Ty))
      (fun mv mty => iprop(⌜mv = .Int v ∧ mty = gcdU64Ty⌝)) := by
  istart; iapply larg_byValue
  ihave Hc := lval_const_int κ γt γf SpawnOblig NoErrPost tid (F := F) th v gcdU64Ty $$ []; · itrivial
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hc
  iintro %v1 %t1 ⟨%hv1, %ht1⟩; subst hv1 ht1; ipureintro; exact ⟨rfl, rfl⟩

def mainSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem X86_64)) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = []⌝ ∗ output_is env.stdout "" ∗ output_is env.stderr "")
  Post := fun _ rv => iprop(⌜rv = unitValue⌝ ∗ output_is env.stdout "6\n" ∗ output_is env.stderr "")

/-- Structured LLBC AST verification of `main()`, computing `gcd(48, 18) = 6` and printing `"6\n"`
    via `minirust_print` with empty `stderr`. -/
theorem main_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = gcdMonoProg) (hbdl : pc.bundle = gcdBundle) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) :
    ⊢@{IProp GF} lfn_spec pc TermPost mainMfn (mainSpec (GF := GF) pc.env) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc; subst hpc hbdl
  let P : GcdPC := ⟨g_ptrs, f_ptrs, v_ptrs, out, err, ov, ptw, oe, ncs⟩
  let pc0 := gcdPc P; let ctx := mainFunCtx (GF := GF) P
  change ⊢@{IProp GF} lfn_spec pc0 TermPost mainMfn (mainSpec (GF := GF) pc0.env)
  last_enter_0arg ctx
  intro ci ret_ptr fr0 st0
  iintro %hst Hpre Hret Htok
  iunfold mainSpec at Hpre; icases Hpre with ⟨_, Hout, Herr⟩
  have hret_ty_eq : ci.callee_ret_ty = MiniRust.unitTy := by
    have h := ci.hret_ty; change (mainMfn.locals.get mainMfn.ret = some ci.callee_ret_ty) at h
    erw [mainMfn_local_0] at h; exact (Option.some.inj h).symm
  icases gcd_extract_ret_pts pc0.env fr0 ret_ptr ci.callee_ret_ty MiniRust.unitTy gcdUnitSz gcdUnitAl
      hret_ty_eq gcdUnit_layout $$ Hret with ⟨%ret_id, %ret_ba, %⟨hret_loc, hret_ptr_eq⟩, #Hinfo_ret, Htok_ret, Hret_uninit⟩
  subst hret_ptr_eq
  let base0 := fr0.locals
  have hbase0_none : ∀ loc : LocalName, loc ≠ ⟨mkName 0⟩ → base0.get loc = none := by
    intro loc hne0; apply localName_specMap_get_none_of_perm (List.Perm.of_eq hst.2.2.2.2.1)
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; subst hp; exact hne0.symm
  -- Step 1: StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) rfl)
  iintro %st1 %hst1
  -- Step 2: StorageLive 1
  iapply (gcd_step_live fr0 (gcd_sr (hst1.trans hst.1)) (hst1.trans hst.1) rfl mainMfn_local_1 gcdU64_layout gcdU64_wf
    (hbase0_none _ (by decide)))
  iintro %id1 %ba1 %fr1 %st2 %⟨hfr1_func, hfr1_loc, hst2⟩ ⟨#Hinfo1, Htok1, Hun1⟩
  have hlocs1 : fr1.locals = base0.insertOnly ⟨mkName 1⟩ ⟨ba1, some (id1, ())⟩ := hfr1_loc
  have hget1_1 : fr1.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ := by rw [hlocs1]; exact g_self _ _ _
  -- Step 3: Call gcd(48, 18) -> Local 1
  let call2 : MiniRust.LLBC.Call :=
    { func := .Regular ⟨.Fun 2, { types := [], constGenerics := [], traitRefs := [] }⟩,
      args := [.Move { kind := .Local 3, ty := gcdLLBCU64Ty }] }
  let rest1 : List MiniRust.LLBC.Statement :=
    [LLBC.Statement.StorageLive 2, LLBC.Statement.StorageLive 3,
     LLBC.Statement.Assign { kind := .Local 3, ty := gcdLLBCU64Ty } (.Use (.Copy { kind := .Local 1, ty := gcdLLBCU64Ty }) true),
     LLBC.Statement.Call call2
       { kind := .Local 2, ty := .Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } }
       { statements := [.UndefinedBehavior] },
     LLBC.Statement.StorageDead 3, LLBC.Statement.StorageDead 2,
     LLBC.Statement.Assign { kind := .Local 0, ty := .Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } }
       (.Aggregate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } none none) []),
     LLBC.Statement.StorageDead 1, LLBC.Statement.Return]
  iapply (last_call_lfn_local_uninit (lid := 1) rfl rfl gcdU64Ty ⟨ba1, some (id1, ())⟩ mainMfn_local_1 gcdU64_wf
    gcdU64_noSafePtrs ⟨fr1, by rw [hst2, stack_getLast?], hget1_1⟩
    { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [] } } rfl (regularDirectCall_of_funId ctx)
    (fun callee fnName hfp hci => by rcases gcd_fnPtrLowers_fun hfp with rfl; have h := gcd_calleeInst_fun hci; have hk : gcdTbl.fnOfKey { funId := 0, env := gcdEmptyEnv } = some ⟨mkName 1⟩ := (by cbv); rw [hk] at h; rw [← Option.some.inj h]; exact hfn_dom _ _ (by cbv))
    (gcdSpec 48 18) iprop(live_place_pts_uninit X86_64 pc0.env (stackPlace id1 ba1) (.own 1) gcdU64Ty ∗
      (∀ ret_val, (gcdSpec (GF := GF) 48 18).Post ci.γt ret_val -∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) ret_val gcdU64Ty -∗
        ∀ st' : AstState X86_64 ctx ci rest1, ⌜Thread.SameRuntime st2.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest1 LAstPost.empty st')))
  · iintro ⟨Hun1, Hk1⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, abi, hcargs, hci, hfn_prog, hargs_inst⟩
    rcases gcd_fnPtrLowers_fun hfp with rfl
    have hfn_name : fnName = ⟨mkName 1⟩ := by have h := gcd_calleeInst_fun hci; have hk : gcdTbl.fnOfKey { funId := 0, env := gcdEmptyEnv } = some ⟨mkName 1⟩ := (by cbv); rw [hk] at h; exact (Option.some.inj h).symm
    subst hfn_name
    have hcallee_eq : callee_fn = gcdMfn := by have h : gcdMonoProg.functions.get ⟨mkName 1⟩ = some gcdMfn := (by cbv); rw [h] at hfn_prog; exact (Option.some.inj hfn_prog).symm
    subst hcallee_eq
    have hcc_eq : cc = .Rust := by cases cc with | Rust => rfl | C => exfalso; revert abi; dsimp only [checkCallRegularAbi]; cbv; intro abi; cases abi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩; simp [checkCallArgLowers] at hca1
    rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩; simp [checkCallArgLowers] at hca2
    · rw [gcd_opLowers_constU64 hca1, gcd_opLowers_constU64 hca2] at hargs_inst
      cases hargs_inst with | cons ha1 hrest => cases hrest with | cons ha2 hnil => cases hnil with | nil =>
      cases ha1 with | byValue _ mv1 hv1 => cases ha2 with | byValue _ mv2 hv2 =>
      rw [gcd_valueInst_constU64 hv1, gcd_valueInst_constU64 hv2]
      isplitr; { exact gcd_lfn_spec pc0 rfl rfl TermPost 48 18 }
      isplitl [Hun1]; { dsimp only [stackPlace]; iexact Hun1 }
      have Hargs1 : ⊢@{IProp GF} LArgListWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
          ci.entryMask ci.entryMask st2.th [.ByValue (.Constant (.Int 48) gcdU64Ty), .ByValue (.Constant (.Int 18) gcdU64Ty)]
          (fun evalArgs => iprop(⌜evalArgs = [(.Int 48, gcdU64Ty), (.Int 18, gcdU64Ty)]⌝)) := by
        istart
        iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st2.th _ _ _ iprop(emp) ?_)
        · iintro _
          ihave Hc1 := gcd_larg_const_u64 ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st2.th 48
          iapply (LArgWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hc1
          iintro %v1 %t1 ⟨%hv1', %ht1'⟩; subst hv1' ht1'
          iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st2.th _ _ _ iprop(emp) ?_)
          · iintro _
            ihave Hc2 := gcd_larg_const_u64 ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st2.th 18
            iapply (LArgWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hc2
            iintro %v2 %t2 ⟨%hv2', %ht2'⟩; subst hv2' ht2'
            ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st2.th $$ []; { itrivial }
            iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [] Hnil; iintro %vs %hvs; subst hvs; ipureintro; rfl
          · itrivial
        · itrivial
      ihave Hargs1' := Hargs1
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hk1] Hargs1'
      iintro %vs %hvs; subst hvs
      isplitr
      · ipureintro; refine ⟨gcdMfn_wf, gcdMfn_localsValidSize, rfl, gcdMfn_local_0, gcdU64_abi, rfl, ?_⟩
        intro loc cval cty hm
        change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Int 48, gcdU64Ty), (⟨mkName 2⟩, .Int 18, gcdU64Ty)] at hm
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨gcdU64Ty, by cbv, gcdU64_abi, gcdU64_wf⟩
      isplitr
      · dsimp only [listSep]; isplitr
        · have h48 : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 48) gcdU64Ty) := gcdU64_val_valid pc0.env 48
          iapply h48
        isplitr
        · have h18 : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 18) gcdU64Ty) := gcdU64_val_valid pc0.env 18
          iapply h18
        itrivial
      isplitr; { dsimp only [gcdSpec]; ipureintro; rfl }
      irevert Hk1; dsimp only [rest1, call2, gcdLLBCU64Ty, stackPlace, pc0]; iintro Hk1; iexact Hk1
    · cases hca2
    · cases hca1
  · inext; isplitl [Hun1]; · iexact Hun1
    iintro %rv1 Hpost1 Hp1 %st3 %hsr3
    iunfold gcdSpec at Hpost1; icases Hpost1 with %hrv1
    have hgcd_6 : Nat.gcd (48 : UInt64).toNat (18 : UInt64).toNat = (6 : UInt64).toNat := by decide
    irevert Hp1; rw [hrv1, hgcd_6]; iintro Hp1
    obtain ⟨fr3, hst3, hfr3_func, hfr3_locs⟩ := gcd_sameRuntime_frame hsr3 hst2
    -- Step 4: StorageLive 2
    have hnone2 : fr3.locals.get ⟨mkName 2⟩ = none := by
      rw [hfr3_locs, hlocs1, g_ne]; exact hbase0_none _ (by decide)
    iapply (gcd_step_live fr3 (gcd_sr hst3) hst3 rfl mainMfn_local_2 gcdUnit_layout gcdUnit_wf hnone2)
    iintro %id2 %ba2 %fr4 %st4 %⟨hfr4_func, hfr4_loc, hst4⟩ ⟨#Hinfo2, Htok2, Hun2⟩
    have hlocs4 : fr4.locals = (base0.insertOnly ⟨mkName 1⟩ ⟨ba1, some (id1, ())⟩).insertOnly ⟨mkName 2⟩ ⟨ba2, some (id2, ())⟩ := by
      rw [hfr4_loc, hfr3_locs, hlocs1]
    -- Steps 5-6: StorageLive 3; Assign 3 := Copy 1
    have hnone3 : fr4.locals.get ⟨mkName 3⟩ = none := by
      rw [hlocs4, g_ne, g_ne]; exact hbase0_none _ (by decide)
    iapply (gcd_step_live_copy_u64 rfl rfl rfl rfl rfl (by decide) hst4 rfl mainMfn_local_3 mainMfn_local_1 hnone3 id1 ba1 6
      (by rw [hlocs4, g_ne]; exact g_self _ _ _))
    isplitr; · iexact Hinfo1
    isplitl [Hp1]; · iexact Hp1
    iintro %id3 %ba3 %fr5 %st5 %⟨hfr5_func, hfr5_loc, hst5⟩ ⟨#Hinfo3, Htok3, Hp3, Hp1⟩
    have hlocs5 : fr5.locals = ((base0.insertOnly ⟨mkName 1⟩ ⟨ba1, some (id1, ())⟩).insertOnly ⟨mkName 2⟩ ⟨ba2, some (id2, ())⟩).insertOnly ⟨mkName 3⟩ ⟨ba3, some (id3, ())⟩ := by
      rw [hfr5_loc, hlocs4]
    have hget2_5 : fr5.locals.get ⟨mkName 2⟩ = some ⟨ba2, some (id2, ())⟩ := by
      rw [hlocs5, g_ne]; exact g_self _ _ _
    have hget3_5 : fr5.locals.get ⟨mkName 3⟩ = some ⟨ba3, some (id3, ())⟩ := by rw [hlocs5]; exact g_self _ _ _
    -- Step 7: Call minirust_print(Move 3) -> Local 2
    let rest2 : List MiniRust.LLBC.Statement :=
      [LLBC.Statement.StorageDead 3, LLBC.Statement.StorageDead 2,
       LLBC.Statement.Assign { kind := .Local 0, ty := .Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } }
         (.Aggregate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } none none) []),
       LLBC.Statement.StorageDead 1, LLBC.Statement.Return]
    iapply (last_call_lfn_local_uninit (lid := 2) rfl rfl MiniRust.unitTy ⟨ba2, some (id2, ())⟩ mainMfn_local_2 gcdUnit_wf
      gcdUnit_noSafePtrs ⟨fr5, by rw [hst5, stack_getLast?], hget2_5⟩
      { kind := .Fun 2, generics := { types := [], constGenerics := [], traitRefs := [] } } rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by rcases gcd_fnPtrLowers_fun hfp with rfl; have h := gcd_calleeInst_fun hci; have hk : gcdTbl.fnOfKey { funId := 2, env := gcdEmptyEnv } = some ⟨mkName 2⟩ := (by cbv); rw [hk] at h; rw [← Option.some.inj h]; exact hfn_dom _ _ (by cbv))
      (printSpec pc0.env 6 "") iprop(live_place_pts_uninit X86_64 pc0.env (stackPlace id2 ba2) (.own 1) MiniRust.unitTy ∗ output_is pc0.env.stdout "" ∗
        alloc_info (T := X86_64) id3 .Stack ba3 gcdU64Sz gcdU64Al ∗ live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat (6 : UInt64).toNat)) gcdU64Ty ∗
        (∀ ret_val, (printSpec pc0.env 6 "").Post ci.γt ret_val -∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) ret_val MiniRust.unitTy -∗
          ∀ st' : AstState X86_64 ctx ci rest2, ⌜Thread.SameRuntime st5.th st'.th⌝ -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id3 ba3) (.own 1) gcdU64Ty -∗ LAstWP ctx ci TermPost ci.entryMask rest2 LAstPost.empty st')))
    · iintro ⟨Hun2, Hout, #Hinfo3, Hp3, Hk2⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, abi, hcargs, hci, hfn_prog, hargs_inst⟩
      rcases gcd_fnPtrLowers_fun hfp with rfl
      have hfn_name : fnName = ⟨mkName 2⟩ := by have h := gcd_calleeInst_fun hci; have hk : gcdTbl.fnOfKey { funId := 2, env := gcdEmptyEnv } = some ⟨mkName 2⟩ := (by cbv); rw [hk] at h; exact (Option.some.inj h).symm
      subst hfn_name
      have hcallee_eq : callee_fn = printMfn := by have h : gcdMonoProg.functions.get ⟨mkName 2⟩ = some printMfn := (by cbv); rw [h] at hfn_prog; exact (Option.some.inj hfn_prog).symm
      subst hcallee_eq
      have hcc_eq : cc = .C := by cases cc with | C => rfl | Rust => exfalso; revert abi; dsimp only [checkCallRegularAbi]; cbv; intro abi; cases abi
      subst hcc_eq
      change CallArgsLowers gcdCrate 8 gcdBundle [.Move { kind := .Local 3, ty := gcdLLBCU64Ty }] cargs at hcargs
      have hnsub : (packedSubsliceInfoAny? gcdCrate { kind := .Local 3, ty := gcdLLBCU64Ty }).isSome = false := by cbv
      cases cargs with | nil => simp [CallArgsLowers, checkCallArgsLowers] at hcargs | cons ca rest =>
      cases rest with | cons _ _ => simp [CallArgsLowers, checkCallArgsLowers] at hcargs | nil =>
      cases ca with | ByValue _ => simp [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers, hnsub] at hcargs | InPlace pp =>
        simp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers, Bool.and_eq_true, Bool.and_true] at hcargs
        rw [gcd_placeLowers_local hcargs.2] at hargs_inst
        cases hargs_inst with | cons ha hnil => cases hnil with | nil =>
        cases ha with | inPlace _ mp hpi =>
        rw [gcd_placeInst_local hpi]
        isplitr; { iapply (printMfn_lfn_spec pc0 rfl TermPost 6 "") }; isplitl [Hun2]; { dsimp only [stackPlace]; iexact Hun2 }
        have hcur5 : st5.th.curFrame = .ret fr5 := by rw [hst5]; exact Thread.curFrame_append_singleton (ci.callers ++ [ci.caller_fr]) fr5 .Enabled ci.up
        ihave #Hlp3 := gcd_localPlace_of_allocInfo fr5 3 id3 ba3 gcdU64Ty gcdU64Sz gcdU64Al (by rw [hfr5_func]; exact mainMfn_local_3) hget3_5 $$ Hinfo3
        have Harg2 : iprop(localPlace X86_64 fr5 3 id3 ba3 gcdU64Ty gcdU64Sz gcdU64Al ∗
            live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat (6 : UInt64).toNat)) gcdU64Ty) ⊢@{IProp GF}
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid ci.entryMask ci.entryMask st5.th [.InPlace (.Local ⟨mkName 3⟩)]
              (fun evalArgs => iprop(⌜evalArgs = [(.Int (Int.ofNat (6 : UInt64).toNat), gcdU64Ty)]⌝ ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id3 ba3) (.own 1) gcdU64Ty)) := by
          iintro ⟨#Hlp3, Hp3⟩
          iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st5.th _ _ _
            iprop(localPlace X86_64 fr5 3 id3 ba3 gcdU64Ty gcdU64Sz gcdU64Al ∗ live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat (6 : UInt64).toNat)) gcdU64Ty) ?_)
          · iintro ⟨#Hlp3, Hp3⟩
            iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₁ := ci.entryMask) (F₂ := ci.entryMask) st5.th (.Local ⟨mkName 3⟩)
              (fun mv mty => LArgListWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid ci.entryMask ci.entryMask st5.th []
                (fun mvs => iprop(⌜(mv, mty) :: mvs = [(.Int (Int.ofNat (6 : UInt64).toNat), gcdU64Ty)]⌝ ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id3 ba3) (.own 1) gcdU64Ty)))
              iprop(localPlace X86_64 fr5 3 id3 ba3 gcdU64Ty gcdU64Sz gcdU64Al ∗ live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat (6 : UInt64).toNat)) gcdU64Ty) ?_)
            · istart; iintro ⟨#Hlp3, Hp3⟩
              iapply (gcd_lplace_local_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st5.th fr5 3 id3 ba3 gcdU64Ty gcdU64Sz gcdU64Al _ hcur5)
              isplitr; { iexact Hlp3 }; iexists (.Int (Int.ofNat (6 : UInt64).toNat)); isplitr; { ipureintro; exact ⟨gcdU64_wf, gcdU64_noSafePtrs⟩ }; isplitl [Hp3]; { dsimp only [stackPlace]; iexact Hp3 }
              iintro ⟨Hun3, Hvv3⟩; ihave Hnil' := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st5.th $$ []; { itrivial }
              iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun3] Hnil'
              iintro %vs %hvs; subst hvs; isplitr; { ipureintro; rfl }; dsimp only [stackPlace]; iexact Hun3
            isplitr; { iexact Hlp3 }; iexact Hp3
          · isplitr; { iexact Hlp3 }; iexact Hp3
        ihave Harg2' := Harg2 $$ [Hp3]; { isplitr; { iexact Hlp3 }; iexact Hp3 }
        iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hout Hk2] Harg2'
        iintro %vs ⟨%hvs, Hun3⟩; subst hvs
        isplitr
        · ipureintro; refine ⟨printMfn_wf, printMfn_localsValidSize, rfl, by cbv, gcdUnit_abi, rfl, ?_⟩
          intro loc cval cty hm; change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Int (Int.ofNat (6 : UInt64).toNat), gcdU64Ty)] at hm
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨gcdU64Ty, by cbv, gcdU64_abi, gcdU64_wf⟩
        isplitr; { dsimp only [listSep]; isplitr; { have h6 : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int (Int.ofNat (6 : UInt64).toNat)) gcdU64Ty) := gcdU64_val_valid pc0.env 6; iapply h6 }; itrivial }
        isplitl [Hout]; { iunfold printSpec; isplitr; { ipureintro; rfl }; iexact Hout }
        iintro %rv2 Hpost2 Hp2 %st6 %hsr6; irevert Hp2; dsimp only [stackPlace]; iintro Hp2; irevert Hk2; dsimp only [rest2, stackPlace]; iintro Hk2
        iapply Hk2 $$ Hpost2 Hp2 [] Hun3; ipureintro; exact hsr6
    · inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hout]; { iexact Hout }; isplitr; { iexact Hinfo3 }; isplitl [Hp3]; { iexact Hp3 }
      iintro %rv2 Hpost2 Hp2 %st6 %hsr6 Hun3; iunfold printSpec at Hpost2; icases Hpost2 with ⟨_, Hout6⟩
      obtain ⟨fr6, hst6, hfr6_func, hfr6_locs⟩ := gcd_sameRuntime_frame hsr6 hst5
      iapply (gcd_step_dead_uninit (gcd_sr hst6) hst6 rfl mainMfn_local_3 gcdU64_layout gcdU64_wf id3 ba3
        ((base0.insertOnly ⟨mkName 1⟩ ⟨ba1, some (id1, ())⟩).insertOnly ⟨mkName 2⟩ ⟨ba2, some (id2, ())⟩) (by rw [hfr6_locs, hlocs5])
        (by rw [g_ne, g_ne]; exact hbase0_none _ (by decide)))
      isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }; iintro %fr7 %st7 %⟨hfunc7, hlocs7, hst7⟩
      iapply (gcd_step_dead (gcd_sr hst7) hst7 rfl mainMfn_local_2 gcdUnit_layout gcdUnit_wf id2 ba2 rv2
        (base0.insertOnly ⟨mkName 1⟩ ⟨ba1, some (id1, ())⟩) hlocs7 (by rw [g_ne]; exact hbase0_none _ (by decide)))
      isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; iintro %fr8 %st8 %⟨hfunc8, hlocs8, hst8⟩
      last_assign_uninit; iintro %mDest %mRval %mmDest %mmRval %⟨hpl, hrl, hpi, hvi⟩
      rw [gcd_placeLowers_local hpl] at hpi; rw [gcd_placeInst_local hpi, gcd_rvalueLowers_unitTuple hrl] at *; rw [gcd_valueInst_unitTuple hvi]
      have hcur8 : st8.th.curFrame = .ret fr8 := by rw [hst8]; exact Thread.curFrame_append_singleton (ci.callers ++ [ci.caller_fr]) fr8 .Enabled ci.up
      have hget0_8 : fr8.locals.get ⟨mkName 0⟩ = some ⟨ret_ba, some (ret_id, ())⟩ := by
        rw [hlocs8, g_ne]; have hret_m : fr0.func.ret = ⟨mkName 0⟩ := by rw [hst.2.1]; rfl
        dsimp only [base0]; rw [← hret_m]; exact hret_loc
      ihave #Hlp0_8 := gcd_localPlace_of_allocInfo fr8 0 ret_id ret_ba MiniRust.unitTy gcdUnitSz gcdUnitAl (by rw [hfunc8]; exact mainMfn_local_0) hget0_8 $$ Hinfo_ret
      iapply (gcd_lplace_local_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st8.th fr8 0 ret_id ret_ba MiniRust.unitTy gcdUnitSz gcdUnitAl _ hcur8)
      isplitr; { iexact Hlp0_8 }
      have Hvt : ⊢@{IProp GF} LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st8.th (.Tuple [] MiniRust.unitTy) (fun mv mty => iprop(⌜mv = unitValue ∧ mty = MiniRust.unitTy⌝)) := by
        refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st8.th [] MiniRust.unitTy _ emp ?_
        istart; iintro _; ihave Hnil' := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st8.th $$ []; { itrivial }
        iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hnil'; iintro %vs %hvs; subst hvs; ipureintro; exact ⟨rfl, rfl⟩
      ihave Hvt' := Hvt; iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hret_uninit Htok1 Hp1 Htok_ret Htok Hout6 Herr] Hvt'
      iintro %mv0 %mty0 ⟨%hmv0, %hmty0⟩; subst hmv0 hmty0
      isplitr; { ipureintro; exact ⟨rfl, gcd_widePtrWf, gcdUnit_wf, gcdUnit_noSafePtrs⟩ }
      isplitl [Hret_uninit]; { dsimp only [stackPlace]; iexact Hret_uninit }
      isplitr; { unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩ }
      have hretag0 : (Bool.and (rvalueNeedsRetag (.Aggregate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } none none) []))
          (!tyDefinitelyNoRetag ctx.krate (.Adt { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }))) = false := by
        change Bool.and _ (!tyDefinitelyNoRetag gcdCrate _) = false; rw [gcd_noRetag_unit]; simp
      rw [hretag0]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hret_pts %st9 %hsr9
      iapply (gcd_step_dead hsr9 hst8 rfl mainMfn_local_1 gcdU64_layout gcdU64_wf id1 ba1 (.Int (Int.ofNat (6 : UInt64).toNat)) base0 hlocs8 (hbase0_none _ (by decide)))
      isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }; iintro %fr10 %st10 %⟨hfunc10, hlocs10, hst10⟩
      have hperm10 : List.Perm fr10.locals.entries ((ctx.mfn.ret, ⟨ret_ba, some (ret_id, ())⟩) :: []) := by
        rw [hlocs10]; change List.Perm fr0.locals.entries ((mainMfn.ret, ⟨ret_ba, some (ret_id, ())⟩) :: []); rw [hst.2.2.2.2.1]; rfl
      have hlayout_ret : Ty.layout? X86_64 ci.callee_ret_ty = some (LayoutStrategy.Sized gcdUnitSz gcdUnitAl) := by rw [hret_ty_eq]; exact gcdUnit_layout
      iapply (last_return_entry fr10 (by rw [hst10, stack_getLast?]) ⟨ret_ba, some (ret_id, ())⟩ unitValue ret_id gcdUnitSz gcdUnitAl [] hperm10 rfl
        hlayout_ret (by rw [hret_ty_eq]; exact gcdUnit_wf) (by rw [hret_ty_eq]; exact gcdUnit_noSafePtrs))
      isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hret_pts]; { dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hret_pts }
      isplitr; { dsimp only [listSep]; itrivial }; isplitl [Htok]; { iexact Htok }; iunfold mainSpec; isplitr; { ipureintro; rfl }
      isplitl [Hout6]; { have h6 : ("" ++ toString (6 : UInt64).toNat ++ "\n" : String) = "6\n" := (by decide); rw [← h6]; iexact Hout6 }; iexact Herr

end MainSpec

/-! ## Section 5: Closed Machine Adequacy (`gcd_verified_no_ub_panic_abort`) -/

section Adequacy

private noncomputable def gcdTermPost [InvGS LLBCGF] [OutputGS LLBCGF]
    [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF] (info : TerminationInfo) : IProp LLBCGF :=
  iprop(⌜info = .MachineStop ∨ info = .MemoryLeak⌝ ∗ output_is .Stdout "6\n" ∗ output_is .Stderr "")

private theorem gcd_start_fn_eq :
    gcdMonoProg.functions.get gcdMonoProg.start = some (makeStartFunction ⟨mkName 0⟩) := by cbv

private theorem gcd_main_fn_eq :
    gcdMonoProg.functions.get ⟨mkName 0⟩ = some mainMfn := rfl

/-- Closed Iris-free machine adequacy theorem for `gcdMonoProg` on `X86_64`:
    zero panic, zero UB/abort/ill-formed states, and normal termination guarantees `out = "6\n" ∧ err = ""`. -/
theorem gcd_verified_no_ub_panic_abort :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) gcdMonoProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "6\n" ∧ err = "") ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out' = "6\n" ∧ err' = "") ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine llbc_verified_program_no_ub_panic_abort gcdMonoProg gcdMonoProg_initOk
    (fun [InvGS LLBCGF] [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF] => gcdTermPost)
    (fun info out err => (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "6\n" ∧ err = "")
    ?_ (fun _ _ _ h => by rcases h with ⟨rfl | rfl, _⟩ <;> simp) ?_
  · intro _ _ _ _ info out err; iintro ⟨Ha, Htp⟩; iunfold gcdTermPost at Htp; icases Htp with ⟨%hinfo, Hout, Herr⟩
    ihave %h1 := output_agree .Stdout out err "6\n" $$ Ha Hout; ihave %h2 := output_agree .Stderr out err "" $$ Ha Herr
    imodintro; ipureintro; exact ⟨hinfo, h1.symm, h2.symm⟩
  · intro _ _ _ _ _ γt m₀ start_fn ret_ty t₀ retPtr retId; iintro Hpool %hpost Hinit _ _ Hout Herr
    have hstart : start_fn = makeStartFunction ⟨mkName 0⟩ := by have h := hpost.start_fn_eq; rw [gcd_start_fn_eq] at h; exact (Option.some.inj h).symm
    let pc : ProgCtx X86_64 :=
      { bundle := gcdBundle, env := m₀.toGlobalEnv,
        oracleValid := by change OracleValid X86_64 m₀.prog gcdBundle; rw [hpost.prog_eq]; exact gcdBundle_oracleValid,
        polyTysWf := by change BundlePolyTysWf X86_64 m₀.prog gcdBundle; rw [hpost.prog_eq]; exact gcdBundle_polyTysWf,
        oracleExact := by intro d; change OracleDeclExactNonLegacy X86_64 m₀.prog gcdBundle d; rw [hpost.prog_eq]; exact gcdBundle_oracleExact d,
        noCycleStubs := gcdBundle_oracleNoCycle }
    ihave Hwp := threadWP_makeStartFunction_of_main_spec pc (fun info => gcdTermPost info) gcdMonoProg m₀ start_fn ret_ty t₀ retPtr retId
      ⟨mkName 0⟩ mainMfn γt gcdMonoProg_initOk gcd_widePtrWf hpost.prog_eq rfl hpost hstart gcd_main_fn_eq $$ Hpool Hinit
    iapply Hwp; iintro Hpool _ Hfns _
    icases fn_init_res_extract_all_dom hpost $$ Hfns with ⟨%hdom, _⟩
    imodintro; iexists mainSpec (GF := LLBCGF) m₀.toGlobalEnv
    isplitr; { ipureintro; exact MainFnAbiOk.of_unit rfl rfl mainMfn_local_0 }
    isplitl [Hpool]; { iexact Hpool }
    isplitr; { exact main_lfn_spec pc hpost.prog_eq rfl (fun info => gcdTermPost info) (fun fnName func hfn => hdom fnName func (hpost.prog_eq ▸ hfn)) }
    isplitl [Hout Herr]
    · iunfold mainSpec; isplitr; { ipureintro; rfl }; dsimp only [Machine.toGlobalEnv]; rw [hpost.stdout_eq, hpost.stderr_eq]; isplitl [Hout]; { iexact Hout }; iexact Herr
    · iintro %_ Hpost; iunfold mainSpec at Hpost; icases Hpost with ⟨_, Hout', Herr'⟩
      irevert Hout' Herr'; dsimp only [Machine.toGlobalEnv]; rw [hpost.stdout_eq, hpost.stderr_eq]; iintro Hout' Herr'
      imodintro; isplit
      · iunfold gcdTermPost; isplitr; { ipureintro; exact Or.inl rfl }; isplitl [Hout']; { iexact Hout' }; iexact Herr'
      · iunfold gcdTermPost; isplitr; { ipureintro; exact Or.inr rfl }; isplitl [Hout']; { iexact Hout' }; iexact Herr'

end Adequacy

end LLBC.Showcases.Gcd
