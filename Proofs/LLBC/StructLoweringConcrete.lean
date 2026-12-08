import Proofs.LLBC.StructLowering
import LLBC.Import.Lower

/-!
# Concrete Non-Vacuous Lowering Oracle (`concreteDecLoweringOracle`)

Pure, total, kernel-reducible implementation of `DecLoweringOracle` (and its propositional lift
`concreteLoweringOracle`) parameterized by `(krate : MiniRust.LLBC.Crate)`,
`(bundle : MiniRust.Poly.PolyBundle)`, and `(fd : MiniRust.LLBC.FunDecl)`.

Every predicate in `concreteDecLoweringOracle` genuinely validates the lowered `PolyStatement`s
and `PolyTerminator`s against the source `MiniRust.LLBC` AST and `bundle.polyTypes` /
`bundle.traitRefs` / `bundle.functions` / `krate` (checking local IDs, projection paths,
binop/unop/cast/const opcodes, callee `funId`s and calling conventions, switch discriminants and
case targets, assert conditions, and packed/supertrait/hoist wrappers). Nothing returns blind
`true`.

## Main Definitions & Theorems

1. **Section 1**: Total structural `BEq` helpers on `PolyPlaceExpr`, `PolyValueExpr`,
   `PolyArgumentExpr`, `PolyStatement`, and `PolyTerminator`.
2. **Section 2**: Total, fuel-bounded LLBC-to-Poly matchers mirroring `MiniRust.LLBC.Lower`
   (`tyMatchesPolyTyId`, `traitRefMatchesId`, `constMatchesPolyConst`, `placeMatchesPoly`,
   `operandMatchesPoly`, `rvalueMatchesPoly`, `fnPtrMatchesPolyCallee`).
3. **Section 3**: `concreteDecLoweringOracle`, `concreteLoweringOracle`, `checkConcreteLowersToFun`,
   and `checkConcreteLowersToFun_sound`.
4. **Section 4**: Extraction lemmas from `concreteLoweringOracle` for `StructBridge` WP proofs.
5. **Section 5**: Kernel-checked (`decide`) positive & negative unit tests, including verbatim
   `gcd::gcd` and `gcd::main` from `gcd.llbc`, plus negative non-vacuity tests and packed/drop/call
   tests.
-/

namespace LLBC

open MiniRust (CallingConvention BbKind IntUnOp IntBinOp IntBinOpWithOverflow RelOp IntType)
open MiniRust.Poly
open MiniRust.LLBC

/-! ## Section 1: Structural Equality Helpers on `Poly` AST -/

mutual
  /-- Kernel-reducible structural equality on `PolyPlaceExpr`. -/
  def polyPlaceEqb : PolyPlaceExpr → PolyPlaceExpr → Bool
    | .Local a, .Local b => a == b
    | .Global id1 ts1 cs1, .Global id2 ts2 cs2 =>
      id1 == id2 && ts1 == ts2 && polyConstListEqb cs1 cs2
    | .Deref v1 t1, .Deref v2 t2 => t1 == t2 && polyValueEqb v1 v2
    | .Field b1 f1, .Field b2 f2 => f1 == f2 && polyPlaceEqb b1 b2
    | .Index b1 i1, .Index b2 i2 => polyPlaceEqb b1 b2 && polyValueEqb i1 i2
    | .Downcast b1 a1 v1, .Downcast b2 a2 v2 => a1 == a2 && v1 == v2 && polyPlaceEqb b1 b2
    | _, _ => false

  /-- Kernel-reducible structural equality on `PolyValueExpr`. -/
  def polyValueEqb : PolyValueExpr → PolyValueExpr → Bool
    | .Constant c1 t1, .Constant c2 t2 => polyConstEqb c1 c2 && t1 == t2
    | .Tuple es1 t1, .Tuple es2 t2 => t1 == t2 && polyValueListEqb es1 es2
    | .Repeat v1 c1 t1, .Repeat v2 c2 t2 =>
      polyConstEqb c1 c2 && t1 == t2 && polyValueEqb v1 v2
    | .Union f1 e1 t1, .Union f2 e2 t2 => f1 == f2 && t1 == t2 && polyValueEqb e1 e2
    | .Variant a1 v1 d1 t1, .Variant a2 v2 d2 t2 =>
      a1 == a2 && v1 == v2 && t1 == t2 && polyValueEqb d1 d2
    | .GetDiscriminant p1 t1, .GetDiscriminant p2 t2 => t1 == t2 && polyPlaceEqb p1 p2
    | .Load p1, .Load p2 => polyPlaceEqb p1 p2
    | .AddrOf p1 t1, .AddrOf p2 t2 => t1 == t2 && polyPlaceEqb p1 p2
    | .UnOp op1 e1, .UnOp op2 e2 => op1 == op2 && polyValueEqb e1 e2
    | .BinOp op1 l1 r1, .BinOp op2 l2 r2 =>
      op1 == op2 && polyValueEqb l1 l2 && polyValueEqb r1 r2
    | .SizeOf t1, .SizeOf t2 => t1 == t2
    | .AlignOf t1, .AlignOf t2 => t1 == t2
    | _, _ => false

  /-- Kernel-reducible structural equality on `List PolyValueExpr`. -/
  def polyValueListEqb : List PolyValueExpr → List PolyValueExpr → Bool
    | [], [] => true
    | x :: xs, y :: ys => polyValueEqb x y && polyValueListEqb xs ys
    | _, _ => false
end

private theorem intUnOp_beq_eq {a b : IntUnOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first | rfl | (simp only [BEq.beq, MiniRust.instBEqIntUnOp.beq] at h; cases h)

private theorem intBinOp_beq_eq {a b : IntBinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first | rfl | (simp only [BEq.beq, MiniRust.instBEqIntBinOp.beq] at h; cases h)

private theorem intBinOpWithOverflow_beq_eq {a b : IntBinOpWithOverflow}
    (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first | rfl | (simp only [BEq.beq, MiniRust.instBEqIntBinOpWithOverflow.beq] at h; cases h)

private theorem relOp_beq_eq {a b : RelOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first | rfl | (simp only [BEq.beq, MiniRust.instBEqRelOp.beq] at h; cases h)

private theorem polyCastOp_beq_eq {a b : PolyCastOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    simp only [BEq.beq, MiniRust.Poly.instBEqPolyCastOp.beq, Bool.and_eq_true] at h <;>
    try exact False.elim (Bool.false_ne_true h)
  · rw [intType_beq_eq h]
  · rw [of_decide_eq_true h]
  · rw [of_decide_eq_true h.1, of_decide_eq_true h.2]

private theorem polyUnOp_beq_eq {a b : PolyUnOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    simp only [BEq.beq, MiniRust.Poly.instBEqPolyUnOp.beq] at h <;>
    try exact False.elim (Bool.false_ne_true h)
  · rw [intUnOp_beq_eq h]
  · rfl
  · rw [polyCastOp_beq_eq h]
  · rfl
  · rfl
  · rw [of_decide_eq_true h]
  · rw [of_decide_eq_true h]
  · rw [of_decide_eq_true h]
  · rw [of_decide_eq_true h]

private theorem polyBinOp_beq_eq {a b : PolyBinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    simp only [BEq.beq, MiniRust.Poly.instBEqPolyBinOp.beq, Bool.and_eq_true] at h <;>
    try exact False.elim (Bool.false_ne_true h)
  · rw [intBinOp_beq_eq h]
  · rw [intBinOpWithOverflow_beq_eq h]
  · rfl
  · rfl
  · rfl
  · rw [relOp_beq_eq h]
  · rw [of_decide_eq_true h]
  · rw [of_decide_eq_true h.1, of_decide_eq_true h.2]
  · rw [of_decide_eq_true h.1, of_decide_eq_true h.2]

mutual
  /-- Soundness of `polyPlaceEqb`: boolean equality implies propositional equality. -/
  theorem polyPlaceEqb_eq : ∀ {p1 p2 : PolyPlaceExpr}, polyPlaceEqb p1 p2 = true → p1 = p2
    | .Local a, .Local b, h => by
      simp only [polyPlaceEqb, beq_iff_eq] at h; subst h; rfl
    | .Global id1 ts1 cs1, .Global id2 ts2 cs2, h => by
      simp only [polyPlaceEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hcs⟩
      rw [polyConstListEqb_eq hcs]
    | .Deref v1 t1, .Deref v2 t2, h => by
      simp only [polyPlaceEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hv⟩
      rw [polyValueEqb_eq hv]
    | .Field b1 f1, .Field b2 f2, h => by
      simp only [polyPlaceEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hb⟩
      rw [polyPlaceEqb_eq hb]
    | .Index b1 i1, .Index b2 i2, h => by
      simp only [polyPlaceEqb, Bool.and_eq_true] at h
      rw [polyPlaceEqb_eq h.1, polyValueEqb_eq h.2]
    | .Downcast b1 a1 v1, .Downcast b2 a2 v2, h => by
      simp only [polyPlaceEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hb⟩
      rw [polyPlaceEqb_eq hb]
    | .Local _, .Global _ _ _, h | .Local _, .Deref _ _, h | .Local _, .Field _ _, h
    | .Local _, .Index _ _, h | .Local _, .Downcast _ _ _, h
    | .Global _ _ _, .Local _, h | .Global _ _ _, .Deref _ _, h | .Global _ _ _, .Field _ _, h
    | .Global _ _ _, .Index _ _, h | .Global _ _ _, .Downcast _ _ _, h
    | .Deref _ _, .Local _, h | .Deref _ _, .Global _ _ _, h | .Deref _ _, .Field _ _, h
    | .Deref _ _, .Index _ _, h | .Deref _ _, .Downcast _ _ _, h
    | .Field _ _, .Local _, h | .Field _ _, .Global _ _ _, h | .Field _ _, .Deref _ _, h
    | .Field _ _, .Index _ _, h | .Field _ _, .Downcast _ _ _, h
    | .Index _ _, .Local _, h | .Index _ _, .Global _ _ _, h | .Index _ _, .Deref _ _, h
    | .Index _ _, .Field _ _, h | .Index _ _, .Downcast _ _ _, h
    | .Downcast _ _ _, .Local _, h | .Downcast _ _ _, .Global _ _ _, h
    | .Downcast _ _ _, .Deref _ _, h | .Downcast _ _ _, .Field _ _, h
    | .Downcast _ _ _, .Index _ _, h => by cases h

  /-- Soundness of `polyValueEqb`: boolean equality implies propositional equality. -/
  theorem polyValueEqb_eq : ∀ {v1 v2 : PolyValueExpr}, polyValueEqb v1 v2 = true → v1 = v2
    | .Constant c1 t1, .Constant c2 t2, h => by
      simp only [polyValueEqb, Bool.and_eq_true, beq_iff_eq] at h
      rw [polyConstEqb_eq h.1, h.2]
    | .Tuple es1 t1, .Tuple es2 t2, h => by
      simp only [polyValueEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hes⟩
      rw [polyValueListEqb_eq hes]
    | .Repeat v1 c1 t1, .Repeat v2 c2 t2, h => by
      simp only [polyValueEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hc, rfl⟩, hv⟩
      rw [polyConstEqb_eq hc, polyValueEqb_eq hv]
    | .Union f1 e1 t1, .Union f2 e2 t2, h => by
      simp only [polyValueEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, he⟩
      rw [polyValueEqb_eq he]
    | .Variant a1 v1 d1 t1, .Variant a2 v2 d2 t2, h => by
      simp only [polyValueEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hd⟩
      rw [polyValueEqb_eq hd]
    | .GetDiscriminant p1 t1, .GetDiscriminant p2 t2, h => by
      simp only [polyValueEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hp⟩
      rw [polyPlaceEqb_eq hp]
    | .Load p1, .Load p2, h => by
      simp only [polyValueEqb] at h
      rw [polyPlaceEqb_eq h]
    | .AddrOf p1 t1, .AddrOf p2 t2, h => by
      simp only [polyValueEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hp⟩
      rw [polyPlaceEqb_eq hp]
    | .UnOp op1 e1, .UnOp op2 e2, h => by
      simp only [polyValueEqb, Bool.and_eq_true] at h
      rw [polyUnOp_beq_eq h.1, polyValueEqb_eq h.2]
    | .BinOp op1 l1 r1, .BinOp op2 l2 r2, h => by
      simp only [polyValueEqb, Bool.and_eq_true] at h
      rw [polyBinOp_beq_eq h.1.1, polyValueEqb_eq h.1.2, polyValueEqb_eq h.2]
    | .SizeOf t1, .SizeOf t2, h => by
      simp only [polyValueEqb, beq_iff_eq] at h; subst h; rfl
    | .AlignOf t1, .AlignOf t2, h => by
      simp only [polyValueEqb, beq_iff_eq] at h; subst h; rfl
    | .Constant _ _, .Tuple _ _, h | .Constant _ _, .Repeat _ _ _, h
    | .Constant _ _, .Union _ _ _, h | .Constant _ _, .Variant _ _ _ _, h
    | .Constant _ _, .GetDiscriminant _ _, h | .Constant _ _, .Load _, h
    | .Constant _ _, .AddrOf _ _, h | .Constant _ _, .UnOp _ _, h
    | .Constant _ _, .BinOp _ _ _, h | .Constant _ _, .SizeOf _, h
    | .Constant _ _, .AlignOf _, h
    | .Tuple _ _, .Constant _ _, h | .Tuple _ _, .Repeat _ _ _, h
    | .Tuple _ _, .Union _ _ _, h | .Tuple _ _, .Variant _ _ _ _, h
    | .Tuple _ _, .GetDiscriminant _ _, h | .Tuple _ _, .Load _, h
    | .Tuple _ _, .AddrOf _ _, h | .Tuple _ _, .UnOp _ _, h
    | .Tuple _ _, .BinOp _ _ _, h | .Tuple _ _, .SizeOf _, h
    | .Tuple _ _, .AlignOf _, h
    | .Repeat _ _ _, .Constant _ _, h | .Repeat _ _ _, .Tuple _ _, h
    | .Repeat _ _ _, .Union _ _ _, h | .Repeat _ _ _, .Variant _ _ _ _, h
    | .Repeat _ _ _, .GetDiscriminant _ _, h | .Repeat _ _ _, .Load _, h
    | .Repeat _ _ _, .AddrOf _ _, h | .Repeat _ _ _, .UnOp _ _, h
    | .Repeat _ _ _, .BinOp _ _ _, h | .Repeat _ _ _, .SizeOf _, h
    | .Repeat _ _ _, .AlignOf _, h
    | .Union _ _ _, .Constant _ _, h | .Union _ _ _, .Tuple _ _, h
    | .Union _ _ _, .Repeat _ _ _, h | .Union _ _ _, .Variant _ _ _ _, h
    | .Union _ _ _, .GetDiscriminant _ _, h | .Union _ _ _, .Load _, h
    | .Union _ _ _, .AddrOf _ _, h | .Union _ _ _, .UnOp _ _, h
    | .Union _ _ _, .BinOp _ _ _, h | .Union _ _ _, .SizeOf _, h
    | .Union _ _ _, .AlignOf _, h
    | .Variant _ _ _ _, .Constant _ _, h | .Variant _ _ _ _, .Tuple _ _, h
    | .Variant _ _ _ _, .Repeat _ _ _, h | .Variant _ _ _ _, .Union _ _ _, h
    | .Variant _ _ _ _, .GetDiscriminant _ _, h | .Variant _ _ _ _, .Load _, h
    | .Variant _ _ _ _, .AddrOf _ _, h | .Variant _ _ _ _, .UnOp _ _, h
    | .Variant _ _ _ _, .BinOp _ _ _, h | .Variant _ _ _ _, .SizeOf _, h
    | .Variant _ _ _ _, .AlignOf _, h
    | .GetDiscriminant _ _, .Constant _ _, h | .GetDiscriminant _ _, .Tuple _ _, h
    | .GetDiscriminant _ _, .Repeat _ _ _, h | .GetDiscriminant _ _, .Union _ _ _, h
    | .GetDiscriminant _ _, .Variant _ _ _ _, h | .GetDiscriminant _ _, .Load _, h
    | .GetDiscriminant _ _, .AddrOf _ _, h | .GetDiscriminant _ _, .UnOp _ _, h
    | .GetDiscriminant _ _, .BinOp _ _ _, h | .GetDiscriminant _ _, .SizeOf _, h
    | .GetDiscriminant _ _, .AlignOf _, h
    | .Load _, .Constant _ _, h | .Load _, .Tuple _ _, h
    | .Load _, .Repeat _ _ _, h | .Load _, .Union _ _ _, h
    | .Load _, .Variant _ _ _ _, h | .Load _, .GetDiscriminant _ _, h
    | .Load _, .AddrOf _ _, h | .Load _, .UnOp _ _, h
    | .Load _, .BinOp _ _ _, h | .Load _, .SizeOf _, h
    | .Load _, .AlignOf _, h
    | .AddrOf _ _, .Constant _ _, h | .AddrOf _ _, .Tuple _ _, h
    | .AddrOf _ _, .Repeat _ _ _, h | .AddrOf _ _, .Union _ _ _, h
    | .AddrOf _ _, .Variant _ _ _ _, h | .AddrOf _ _, .GetDiscriminant _ _, h
    | .AddrOf _ _, .Load _, h | .AddrOf _ _, .UnOp _ _, h
    | .AddrOf _ _, .BinOp _ _ _, h | .AddrOf _ _, .SizeOf _, h
    | .AddrOf _ _, .AlignOf _, h
    | .UnOp _ _, .Constant _ _, h | .UnOp _ _, .Tuple _ _, h
    | .UnOp _ _, .Repeat _ _ _, h | .UnOp _ _, .Union _ _ _, h
    | .UnOp _ _, .Variant _ _ _ _, h | .UnOp _ _, .GetDiscriminant _ _, h
    | .UnOp _ _, .Load _, h | .UnOp _ _, .AddrOf _ _, h
    | .UnOp _ _, .BinOp _ _ _, h | .UnOp _ _, .SizeOf _, h
    | .UnOp _ _, .AlignOf _, h
    | .BinOp _ _ _, .Constant _ _, h | .BinOp _ _ _, .Tuple _ _, h
    | .BinOp _ _ _, .Repeat _ _ _, h | .BinOp _ _ _, .Union _ _ _, h
    | .BinOp _ _ _, .Variant _ _ _ _, h | .BinOp _ _ _, .GetDiscriminant _ _, h
    | .BinOp _ _ _, .Load _, h | .BinOp _ _ _, .AddrOf _ _, h
    | .BinOp _ _ _, .UnOp _ _, h | .BinOp _ _ _, .SizeOf _, h
    | .BinOp _ _ _, .AlignOf _, h
    | .SizeOf _, .Constant _ _, h | .SizeOf _, .Tuple _ _, h
    | .SizeOf _, .Repeat _ _ _, h | .SizeOf _, .Union _ _ _, h
    | .SizeOf _, .Variant _ _ _ _, h | .SizeOf _, .GetDiscriminant _ _, h
    | .SizeOf _, .Load _, h | .SizeOf _, .AddrOf _ _, h
    | .SizeOf _, .UnOp _ _, h | .SizeOf _, .BinOp _ _ _, h
    | .SizeOf _, .AlignOf _, h
    | .AlignOf _, .Constant _ _, h | .AlignOf _, .Tuple _ _, h
    | .AlignOf _, .Repeat _ _ _, h | .AlignOf _, .Union _ _ _, h
    | .AlignOf _, .Variant _ _ _ _, h | .AlignOf _, .GetDiscriminant _ _, h
    | .AlignOf _, .Load _, h | .AlignOf _, .AddrOf _ _, h
    | .AlignOf _, .UnOp _ _, h | .AlignOf _, .BinOp _ _ _, h
    | .AlignOf _, .SizeOf _, h => by cases h

  /-- Soundness of `polyValueListEqb`: boolean equality implies propositional equality. -/
  theorem polyValueListEqb_eq : ∀ {xs ys : List PolyValueExpr},
      polyValueListEqb xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [polyValueListEqb, Bool.and_eq_true] at h
      rw [polyValueEqb_eq h.1, polyValueListEqb_eq h.2]
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
end

/-- Kernel-reducible structural equality on `PolyArgumentExpr`. -/
def polyArgEqb : PolyArgumentExpr → PolyArgumentExpr → Bool
  | .ByValue v1, .ByValue v2 => polyValueEqb v1 v2
  | .InPlace p1, .InPlace p2 => polyPlaceEqb p1 p2
  | _, _ => false

/-- Kernel-reducible structural equality on `List PolyArgumentExpr`. -/
def polyArgListEqb : List PolyArgumentExpr → List PolyArgumentExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => polyArgEqb x y && polyArgListEqb xs ys
  | _, _ => false

/-- Kernel-reducible structural equality on `PolyStatement`. -/
def polyStmtEqb : PolyStatement → PolyStatement → Bool
  | .Assign d1 s1, .Assign d2 s2 => polyPlaceEqb d1 d2 && polyValueEqb s1 s2
  | .PlaceMention p1, .PlaceMention p2 => polyPlaceEqb p1 p2
  | .SetDiscriminant d1 a1 v1, .SetDiscriminant d2 a2 v2 =>
    a1 == a2 && v1 == v2 && polyPlaceEqb d1 d2
  | .Validate p1 b1, .Validate p2 b2 => b1 == b2 && polyPlaceEqb p1 p2
  | .Deinit p1, .Deinit p2 => polyPlaceEqb p1 p2
  | .StorageLive l1, .StorageLive l2 => l1 == l2
  | .StorageDead l1, .StorageDead l2 => l1 == l2
  | _, _ => false

/-- Kernel-reducible structural equality on `List PolyStatement`. -/
def polyStmtListEqb : List PolyStatement → List PolyStatement → Bool
  | [], [] => true
  | x :: xs, y :: ys => polyStmtEqb x y && polyStmtListEqb xs ys
  | _, _ => false

/-- Kernel-reducible structural equality on `PolyTerminator`. -/
def polyTermEqb : PolyTerminator → PolyTerminator → Bool
  | .Goto t1, .Goto t2 => t1 == t2
  | .Switch v1 cs1 fb1, .Switch v2 cs2 fb2 =>
    cs1 == cs2 && fb1 == fb2 && polyValueEqb v1 v2
  | .Unreachable, .Unreachable => true
  | .Intrinsic op1 as1 r1 n1, .Intrinsic op2 as2 r2 n2 =>
    op1 == op2 && n1 == n2 && polyValueListEqb as1 as2 && polyPlaceEqb r1 r2
  | .Call c1 cc1 as1 r1 n1 u1, .Call c2 cc2 as2 r2 n2 u2 =>
    polyCalleeEqb c1 c2 && cc1 == cc2 && n1 == n2 && u1 == u2 &&
    polyArgListEqb as1 as2 && polyPlaceEqb r1 r2
  | .CallIndirect v1 cc1 as1 r1 n1 u1, .CallIndirect v2 cc2 as2 r2 n2 u2 =>
    cc1 == cc2 && n1 == n2 && u1 == u2 && polyValueEqb v1 v2 &&
    polyArgListEqb as1 as2 && polyPlaceEqb r1 r2
  | .Return, .Return => true
  | .StartUnwind v1 b1, .StartUnwind v2 b2 => b1 == b2 && polyValueEqb v1 v2
  | .StopUnwind b1, .StopUnwind b2 => b1 == b2
  | .ResumeUnwind, .ResumeUnwind => true
  | _, _ => false

/-! ## Section 2: Total LLBC → Poly Matchers (Mirroring `MiniRust.LLBC.Lower`) -/

def cU8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
def cU32IntTy : IntType := { signed := .Unsigned, size := ⟨4⟩ }

def cGetTypeDecl? (krate : Crate) (id : TypeDeclId) : Option TypeDecl :=
  (krate.typeDecls[id]?).join

def cGetFunDecl? (krate : Crate) (id : FunDeclId) : Option FunDecl :=
  (krate.funDecls[id]?).join

def cGetTraitDecl? (krate : Crate) (id : TraitDeclId) : Option TraitDecl :=
  (krate.traitDecls[id]?).join

def cGetTraitImpl? (krate : Crate) (id : TraitImplId) : Option TraitImpl :=
  (krate.traitImpls[id]?).join

def cGetGlobalDecl? (krate : Crate) (id : GlobalDeclId) : Option GlobalDecl :=
  (krate.globalDecls[id]?).join

def cOperandTy : Operand → Ty
  | .Copy p | .Move p => p.ty
  | .Const c => c.ty

def cUnwrapPatternTy : Ty → Ty
  | .Pattern inner _ => cUnwrapPatternTy inner
  | t => t

def cUnwrapConstCast : ConstExpr → ConstExpr
  | { kind := .Cast inner, .. } => cUnwrapConstCast inner
  | c => c

def cIsNonNullRef (krate : Crate) (ref : TypeDeclRef) : Bool :=
  ((cGetTypeDecl? krate ref.id).map TypeDecl.isNonNull |>.getD false) &&
    ref.generics.types.head?.isSome

def cIsNonNullTy (krate : Crate) : Ty → Bool
  | .Adt ref => cIsNonNullRef krate ref
  | _ => false

def cIsDynMetadataRef (krate : Crate) (ref : TypeDeclRef) : Bool :=
  ((cGetTypeDecl? krate ref.id).map TypeDecl.isDynMetadata |>.getD false) &&
    ref.generics.types.head?.isSome

def cIsDynMetadataTy (krate : Crate) : Ty → Bool
  | .Adt ref => cIsDynMetadataRef krate ref
  | _ => false

def cIsLoweredBoxTy (krate : Crate) : Ty → Bool
  | .Adt ref =>
    let isBox := ref.builtin == some .Box ||
      ((cGetTypeDecl? krate ref.id).map TypeDecl.isBox |>.getD false)
    isBox && ref.generics.types.head?.isSome
  | _ => false

def cDerefPointeeTy? (krate : Crate) : Ty → Option Ty
  | .Ref pt _ | .RawPtr pt _ => some pt
  | .Pattern inner _ => cDerefPointeeTy? krate inner
  | ty@(.Adt ref) =>
    if cIsLoweredBoxTy krate ty || cIsNonNullTy krate ty then ref.generics.types.head? else none
  | _ => none

def cNeedsRawPtrWrap (krate : Crate) : Ty → Bool
  | .Ref _ _ | .RawPtr _ _ => false
  | ty@(.Adt _) => !cIsLoweredBoxTy krate ty
  | _ => true

/-- Total fuel-bounded counterpart of `MiniRust.LLBC.isLeafPtrTy`. -/
def cIsLeafPtrTy (krate : Crate) : Ty → Bool
  | .Ref _ _ | .RawPtr _ _ => true
  | .Pattern inner _ => cIsLeafPtrTy krate inner
  | ty@(.Adt _) => cIsLoweredBoxTy krate ty || cIsNonNullTy krate ty
  | _ => false

def cPointeeVTableTraitId? (krate : Crate) (pt : Ty) : Nat → Option TraitDeclId
  | 0 => none
  | fuel' + 1 =>
    match pt with
    | .DynTrait tid? _ _ _ => tid?
    | .Pattern inner _ => cPointeeVTableTraitId? krate inner fuel'
    | .Adt ref =>
      match cGetTypeDecl? krate ref.id with
      | some td =>
        match td.ptrMetadata with
        | .VTable vtId => (cGetTypeDecl? krate vtId).bind (·.vtableTraitId)
        | .InheritFrom inner =>
          cPointeeVTableTraitId? krate (substTy ref.generics inner) fuel'
        | _ => none
      | none => none
    | _ => none

def cVtablePointeeTraitId? (krate : Crate) (pt : Ty) : Option TraitDeclId :=
  match pt with
  | .Adt ref => (cGetTypeDecl? krate ref.id).bind (·.vtableTraitId)
  | _ => none

def cTyDefinitelyNoRetag (krate : Crate) (ty : Ty) : Nat → Bool
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Scalar _ | .FnDef _ | .FnPtr _ _ | .RawPtr _ _ | .Never | .PtrMetadata _ => true
    | .Array e _ | .Slice e | .Pattern e _ => cTyDefinitelyNoRetag krate e fuel'
    | .Adt ref =>
      if ref.builtin == some .Str then true
      else if ref.builtin == some .Box then false
      else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
        ref.generics.types.all fun t => cTyDefinitelyNoRetag krate t fuel'
      else match cGetTypeDecl? krate ref.id with
        | none => false
        | some td =>
          if td.isBox then false
          else if td.isPhantomData || td.isNonNull || td.isDynMetadata then true
          else if td.isUnsafeCell then
            match ref.generics.types.head? with
            | some inner => cTyDefinitelyNoRetag krate inner fuel'
            | none => false
          else match td.kind with
            | .Struct fs =>
              fs.all fun f => cTyDefinitelyNoRetag krate (substTy ref.generics f.ty) fuel'
            | .Enum vs =>
              vs.all fun v => v.fields.all fun f =>
                cTyDefinitelyNoRetag krate (substTy ref.generics f.ty) fuel'
            | .Union _ => true
            | .Alias inner => cTyDefinitelyNoRetag krate (substTy ref.generics inner) fuel'
            | .Opaque | .Error _ => false
    | _ => false

def cRvalueNeedsRetag : Rvalue → Bool
  | .Use _ b => b
  | .UnaryOp (.Cast (.Transmute _)) _
  | .UnaryOp (.Cast (.Unsize ..)) _
  | .UnaryOp (.Cast (.Concretize ..)) _
  | .UnaryOp (.Cast (.Other "Subtype")) _
  | .Aggregate ..
  | .Repeat .. => true
  | _ => false

def cIsUnitPolyTy (krate : Crate) (bundle : PolyBundle) (tid : PolyTyId) : Bool :=
  match bundle.polyTypes[tid]? with
  | some (.Adt 0 [] [] []) =>
    match cGetTypeDecl? krate 0 with
    | some td =>
      match td.kind with
      | .Struct [] =>
        td.generics.numTypes == 0 && td.generics.numConsts == 0 &&
        (td.itemMeta.name == "()" || td.itemMeta.shortName == "Tuple0") &&
        !td.isBox && !td.isUnsafeCell
      | _ => false
    | none => false
  | some .FnDef => true
  | _ => false

theorem cIsUnitPolyTy_spec {krate : Crate} {bundle : PolyBundle} {tid : PolyTyId}
    (h : cIsUnitPolyTy krate bundle tid = true) :
    (bundle.polyTypes[tid]? = some (.Adt 0 [] [] []) ∧
      ∃ td, cGetTypeDecl? krate 0 = some td ∧
        td.kind = .Struct [] ∧
        td.generics.numTypes = 0 ∧ td.generics.numConsts = 0 ∧
        (td.itemMeta.name = "()" ∨ td.itemMeta.shortName = "Tuple0") ∧
        td.isBox = false ∧ td.isUnsafeCell = false) ∨
    bundle.polyTypes[tid]? = some .FnDef := by
  unfold cIsUnitPolyTy at h
  cases ho : bundle.polyTypes[tid]? with
  | none => simp [ho] at h
  | some d =>
    cases d with
    | FnDef => exact Or.inr rfl
    | Adt did ts cs trs =>
      cases did with
      | succ _ => simp [ho] at h
      | zero =>
        cases ts with
        | cons _ _ => simp [ho] at h
        | nil =>
          cases cs with
          | cons _ _ => simp [ho] at h
          | nil =>
            cases trs with
            | cons _ _ => simp [ho] at h
            | nil =>
              simp only [ho] at h
              cases htd : cGetTypeDecl? krate 0 with
              | none => simp [htd] at h
              | some td =>
                rw [htd] at h
                cases hk : td.kind with
                | Struct fs =>
                  cases fs with
                  | cons _ _ => simp [hk] at h
                  | nil =>
                    simp only [hk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                      Bool.not_eq_true'] at h
                    rcases h with ⟨⟨⟨⟨hnt, hnc⟩, hnm⟩, hbox⟩, huc⟩
                    exact Or.inl ⟨rfl, td, rfl, hk, hnt, hnc, hnm, hbox, huc⟩
                | _ => simp [hk] at h
    | _ => simp [ho] at h

def cIsU8PolyTy (bundle : PolyBundle) (tid : PolyTyId) : Bool :=
  match bundle.polyTypes[tid]? with
  | some (.Int ⟨.Unsigned, ⟨1⟩⟩) => true
  | _ => false

theorem cIsU8PolyTy_eq {bundle : PolyBundle} {tid : PolyTyId}
    (h : cIsU8PolyTy bundle tid = true) :
    bundle.polyTypes[tid]? = some (.Int cU8IntTy) := by
  unfold cIsU8PolyTy at h
  cases ho : bundle.polyTypes[tid]? with
  | none => simp [ho] at h
  | some d =>
    cases d with
    | Int it =>
      rcases it with ⟨sg, ⟨sz⟩⟩
      cases sg <;> simp [ho] at h
      cases sz with
      | zero => simp at h
      | succ sz' =>
        cases sz' with
        | zero => simp [cU8IntTy]
        | succ _ => simp at h
    | _ => simp [ho] at h

def cIsU32PolyTy (bundle : PolyBundle) (tid : PolyTyId) : Bool :=
  bundle.polyTypes[tid]? == some (.Int cU32IntTy)

def cIsUsizePolyTy (bundle : PolyBundle) (tid : PolyTyId) : Bool :=
  bundle.polyTypes[tid]? == some (.Int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ })

theorem cIsUsizePolyTy_eq {bundle : PolyBundle} {tid : PolyTyId}
    (h : cIsUsizePolyTy bundle tid = true) :
    bundle.polyTypes[tid]? = some (.Int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) := by
  unfold cIsUsizePolyTy at h
  cases ho : bundle.polyTypes[tid]? with
  | none => simp [ho] at h
  | some d =>
    cases d with
    | Int it =>
      simp only [ho] at h
      have hit : it = { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } :=
        intType_beq_eq (by
          change (it == { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) = true
          exact h)
      subst hit
      rfl
    | _ =>
      simp only [ho] at h
      exact absurd h Bool.false_ne_true

def cConstSwitchInt? (krate : Crate) (c : ConstExpr) : Option Int :=
  match c.kind with
  | .Integer iv => some iv.value
  | .Bool b => some (if b then 1 else 0)
  | .Char ch => some ch.val.toNat
  | .Discriminant tref vid =>
    match cGetTypeDecl? krate tref.id with
    | some td =>
      match td.kind with
      | .Enum vs => (vs[vid]?).map (·.discriminant.value)
      | _ => none
    | none => none
  | _ => none

def cAdtPackAlign? (krate : Crate) (triple : String) (ty : Ty) : Nat → Option Nat
  | 0 => none
  | fuel' + 1 =>
    match cUnwrapPatternTy ty with
    | .Adt ref =>
      match cGetTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => cAdtPackAlign? krate triple (substTy ref.generics inner) fuel'
        | _ =>
          let fromRepr : Option Nat := match (td.reprOptions triple).alignModif with
            | some (.Pack n) => some n
            | _ => none
          match fromRepr with
          | some n => some n
          | none =>
            let fromLays := td.layouts.findSome? fun (_, l) =>
              match l.repr.alignModif with | some (.Pack n) => some n | _ => none
            match fromLays with
            | some n => some n
            | none =>
              td.monoLayouts.findSome? fun (_, ls) =>
                ls.findSome? fun (_, l) =>
                  match l.repr.alignModif with | some (.Pack n) => some n | _ => none
      | none => none
    | _ => none

/-- Total counterpart of `MiniRust.LLBC.Lower.placePackedMinAlign?`. -/
def placePackedMinAlignTotal? (krate : Crate) (triple : String) : Place → Option Nat
  | { kind := .Local _, .. } | { kind := .Global _ _, .. } => none
  | { kind := .Projection base elem, .. } =>
    match elem with
    | .Deref => none
    | .Field _ _ =>
      let outer := placePackedMinAlignTotal? krate triple base
      let here := cAdtPackAlign? krate triple base.ty 16
      match outer, here with
      | some a, some b => some (Nat.min a b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    | .Index _ _ | .Subslice _ _ _ | .Offset _ _ | .PtrMetadata =>
      placePackedMinAlignTotal? krate triple base

def cConstNatVal? (c : ConstExpr) : Option Nat :=
  match (cUnwrapConstCast c).kind with
  | .Integer iv => if iv.value ≥ 0 then some iv.value.toNat else none
  | _ => none

def cOperandNatVal? : Operand → Option Nat
  | .Const c => cConstNatVal? c
  | _ => none

def cPackedSubsliceInfo? (krate : Crate) (triple : String) (p : Place) :
    Option (Place × Nat × Nat) :=
  match p.kind with
  | .Projection base (.Subslice fromOp _ _) =>
    if (placePackedMinAlignTotal? krate triple base).isSome then
      match cUnwrapPatternTy p.ty with
      | .Array _ lenConst =>
        match cOperandNatVal? fromOp, cConstNatVal? lenConst with
        | some fromIdx, some count => some (base, fromIdx, count)
        | _, _ => none
      | _ => none
    else none
  | _ => none

def allPairwise {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => p x y && allPairwise xr yr p
  | _, _ => false

/-- Total BFS counterpart of `MiniRust.LLBC.dynTraitFreezeUnpin` (avoiding `Std.HashSet` for `decide`). -/
private def cDynTraitFreezeUnpin (krate : Crate) (clauseTids : List TraitDeclId) : Bool × Bool :=
  let init := clauseTids.foldl (fun (vis, q) cid =>
    if vis.contains cid then (vis, q) else (cid :: vis, cid :: q)) ([], [])
  let rec loop : Nat → List TraitDeclId → List TraitDeclId → Bool → Bool → Bool × Bool
    | 0, _, _, isF, isU => (isF, isU)
    | _, _, [], isF, isU => (isF, isU)
    | steps' + 1, vis, cid :: rest, isF, isU =>
      match cGetTraitDecl? krate cid with
      | none => loop steps' vis rest isF isU
      | some td =>
        let isF' := isF || td.itemMeta.langItem == some "Freeze" ||
          td.itemMeta.name == "core::marker::Freeze" || td.itemMeta.name == "std::marker::Freeze"
        let isU' := isU || td.itemMeta.langItem == some "Unpin" ||
          td.itemMeta.name == "core::marker::Unpin" || td.itemMeta.name == "std::marker::Unpin"
        let (vis', q') := td.impliedSelfClauses.foldl (fun (v, q) (_, supId) =>
          if v.contains supId then (v, q) else (supId :: v, supId :: q)) (vis, rest)
        loop steps' vis' q' isF' isU'
  loop (krate.traitDecls.size + clauseTids.length + 1) init.1 init.2 false false

private def cInsertRangeSorted (r : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [r]
  | x :: xs =>
    if r.1 < x.1 || (r.1 == x.1 && r.2 ≤ x.2) then r :: x :: xs
    else x :: cInsertRangeSorted r xs

mutual
  private def cCollectValidIntRangesList (minV maxV : Int) :
      List TypePattern → Option (List (Int × Int))
    | [] => some []
    | p :: ps => do
      let rs ← cCollectValidIntRanges minV maxV p
      let rest ← cCollectValidIntRangesList minV maxV ps
      return rs ++ rest

  private def cCollectValidIntRanges (minV maxV : Int) : TypePattern → Option (List (Int × Int))
    | .Range lo hi => do
      let l ← match lo with
        | none => some minV
        | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
      let h ← match hi with
        | none => some maxV
        | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
      return [(l, h)]
    | .OrPattern ps => cCollectValidIntRangesList minV maxV ps
    | _ => none
end

private def cBuildPatternNiches (maxV upper : Int) (cur : Int) (done : Bool)
    (niches : List (Int × Int)) : List (Int × Int) → List (Int × Int)
  | [] => if !done then niches ++ [(cur, upper)] else niches
  | (lo, hi) :: rest =>
    if done then niches
    else
      let niches' := if lo > cur then niches ++ [(cur, lo)] else niches
      let done' := hi ≥ maxV
      let cur' := if !done' && hi + 1 > cur then hi + 1 else cur
      cBuildPatternNiches maxV upper cur' done' niches' rest

/-- Total counterpart of `MiniRust.LLBC.computePrimPattern` (`Oracle.lean`). -/
private def cComputePrimPattern (ptrSize : Nat) (base : Ty) (pat : TypePattern) :
    Option (Option MiniRust.PrimPattern) :=
  match pat with
  | .NotNull =>
    match base with
    | .Ref _ _ | .RawPtr _ _ | .FnPtr _ _ => some (some .PatternedPtrNonNull)
    | _ => none
  | .Range _ _ | .OrPattern _ =>
    match base with
    | .Scalar (.Integer it) =>
      let bits := it.byteSize ptrSize * 8
      let (minV, maxV) : Int × Int := match it with
        | .Unsigned _ => (0, (2 ^ bits : Nat) - 1)
        | .Signed _ => (-((2 ^ (bits - 1) : Nat) : Int), ((2 ^ (bits - 1) : Nat) : Int) - 1)
      let upper := maxV + 1
      match cCollectValidIntRanges minV maxV pat with
      | none => none
      | some raw =>
        let clamped := raw.filter fun (lo, hi) => lo ≤ hi && hi ≥ minV && lo ≤ maxV
        let sorted := clamped.foldr cInsertRangeSorted []
        let niches := cBuildPatternNiches maxV upper minV false [] sorted
        if niches.isEmpty then some none else some (some (.PatternedInt niches))
    | _ => none
  | .Other _ => none

/-- Total counterpart of `MiniRust.LLBC.isProvablyBitwiseCloneTy` (`Oracle.lean`). -/
private def cIsProvablyBitwiseCloneTy (krate : Crate) (ty : Ty) : Nat → Bool
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Scalar (.Integer _) | .Scalar .Bool | .Scalar .Char => true
    | .Ref _ .Shared => true
    | .RawPtr _ _ => true
    | .FnDef _ | .FnPtr _ _ | .Never | .PtrMetadata _ => true
    | .Pattern base _ => cIsProvablyBitwiseCloneTy krate base fuel'
    | .Array elem _ => cIsProvablyBitwiseCloneTy krate elem fuel'
    | .Adt ref =>
      match ref.builtin with
      | some (.Tuple _) =>
        ref.generics.types.all (cIsProvablyBitwiseCloneTy krate · fuel')
      | some _ => false
      | none =>
        match cGetTypeDecl? krate ref.id with
        | none => false
        | some td =>
          match td.kind with
          | .Alias inner =>
            cIsProvablyBitwiseCloneTy krate (substTy ref.generics inner) fuel'
          | _ =>
            if td.isNonNull || td.isDynMetadata || td.isPhantomData then true
            else if td.isClosure then
              match td.kind with
              | .Struct fs =>
                fs.all fun f => cIsProvablyBitwiseCloneTy krate (substTy ref.generics f.ty) fuel'
              | _ => false
            else false
    | _ => false

mutual
  /-- Kernel-reducible matcher verifying `ty` lowers to `tid` in `bundle.polyTypes`. -/
  def tyMatchesPolyTyId (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (ty : Ty) (tid : PolyTyId) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.polyTypes[tid]? with
      | none => false
      | some pdef =>
        match ty, pdef with
        | .Scalar (.Integer it), .Int mt => mt == it.toMini bundle.targetPtrBytes
        | .Scalar .Bool, .Bool => true
        | .Scalar .Char, .Char => true
        | .Array e c, .Array eId pc =>
          tyMatchesPolyTyId krate bundle fuel' e eId &&
          constMatchesPolyConst krate bundle fuel' c pc
        | .Slice e, .Slice eId =>
          tyMatchesPolyTyId krate bundle fuel' e eId
        | .Ref pt rk, _ =>
          match cVtablePointeeTraitId? krate pt with
          | some vtTid =>
            match pdef with
            | .VTablePtr vtTid' => vtTid == vtTid'
            | _ => false
          | none =>
            match pdef with
            | .Ref mutbl ptId => mutbl == rk.toMini && tyMatchesPolyTyId krate bundle fuel' pt ptId
            | _ => false
        | .RawPtr pt _, _ =>
          match cVtablePointeeTraitId? krate pt with
          | some vtTid =>
            match pdef with
            | .VTablePtr vtTid' => vtTid == vtTid'
            | _ => false
          | none =>
            match pdef with
            | .RawPtr ptId => tyMatchesPolyTyId krate bundle fuel' pt ptId
            | _ => false
        | .FnDef _, .FnDef => true
        | .FnPtr _ _, .FnPtr => true
        | .Never, .Never => true
        | .DynTrait (some dtid) assocs clauseTids assocTraitArgs,
          .DynTrait ptid pAssocs pFreeze pUnpin pAssocTraitArgs =>
          dtid == ptid &&
          (pFreeze, pUnpin) == cDynTraitFreezeUnpin krate clauseTids &&
          allPairwise assocs pAssocs (fun (trTid, aid, sp, ty?) (ptrTid, paid, psp, pty?) =>
            trTid == ptrTid && aid == paid && sp == psp &&
            match ty?, pty? with
            | none, none => true
            | some t, some pt => tyMatchesPolyTyId krate bundle fuel' t pt
            | _, _ => false) &&
          allPairwise assocTraitArgs pAssocTraitArgs fun entry? pentry? =>
            match entry?, pentry? with
            | none, none => true
            | some (tys, cs), some (ptys, pcs) =>
              allPairwise tys ptys (tyMatchesPolyTyId krate bundle fuel') &&
              allPairwise cs pcs (constMatchesPolyConst krate bundle fuel')
            | _, _ => false
        | .PtrMetadata pt, .PtrMetadata ptId =>
          tyMatchesPolyTyId krate bundle fuel' pt ptId
        | .Pattern base pat, .Pattern bId pPat =>
          tyMatchesPolyTyId krate bundle fuel' base bId &&
          cComputePrimPattern bundle.targetPtrBytes base pat == some pPat
        | .TypeVar v, .TypeVar d i => v.depth == d && v.id == i
        | .TraitType tr aid g, .TraitType trId paid ts cs trs =>
          aid == paid &&
          traitRefMatchesId krate bundle fuel' tr trId &&
          allPairwise g.types ts (tyMatchesPolyTyId krate bundle fuel') &&
          allPairwise g.constGenerics cs (constMatchesPolyConst krate bundle fuel') &&
          allPairwise g.traitRefs trs (traitRefMatchesId krate bundle fuel')
        | .Adt ref, _ =>
          let isBox := ref.builtin == some .Box ||
            ((cGetTypeDecl? krate ref.id).map TypeDecl.isBox |>.getD false)
          match isBox, ref.generics.types.head? with
          | true, some pt =>
            match pdef with
            | .Box ptId alloc? =>
              tyMatchesPolyTyId krate bundle fuel' pt ptId &&
              (match ref.generics.types[1]?, alloc? with
               | none, none => true
               | some allocTy, none =>
                 match allocTy with
                 | .Adt aref => ((cGetTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
                 | _ => false
               | some allocTy, some aId => tyMatchesPolyTyId krate bundle fuel' allocTy aId
               | none, some _ => false)
            | _ => false
          | _, _ =>
            if cIsNonNullRef krate ref then
              match ref.generics.types.head?, pdef with
              | some pt, .Pattern rawPtrId (some .PatternedPtrNonNull) =>
                match bundle.polyTypes[rawPtrId]? with
                | some (.RawPtr ptId) => tyMatchesPolyTyId krate bundle fuel' pt ptId
                | _ => false
              | _, _ => false
            else if cIsDynMetadataRef krate ref then
              match ref.generics.types.head?, pdef with
              | some pt, .DynMetadata ptId => tyMatchesPolyTyId krate bundle fuel' pt ptId
              | _, _ => false
            else if ref.builtin == some .Str then
              match pdef with
              | .Slice u8Id => cIsU8PolyTy bundle u8Id
              | _ => false
            else
              match pdef with
              | .Adt did ts cs trs =>
                did == ref.id &&
                allPairwise ref.generics.types ts (tyMatchesPolyTyId krate bundle fuel') &&
                allPairwise ref.generics.constGenerics cs (constMatchesPolyConst krate bundle fuel') &&
                allPairwise ref.generics.traitRefs trs (traitRefMatchesId krate bundle fuel')
              | _ => false
        | _, _ => false

  /-- Kernel-reducible matcher verifying `tr` lowers to `trId` in `bundle.traitRefs`. -/
  def traitRefMatchesId (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (tr : TraitRef) (trId : TraitRefId) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.traitRefs[trId]? with
      | none => false
      | some pdef =>
        match tr.kind, pdef with
        | .TraitImpl iref, .TraitImpl iid tid ts cs trs =>
          iid == iref.id && tid == tr.traitDeclId &&
          allPairwise iref.generics.types ts (tyMatchesPolyTyId krate bundle fuel') &&
          allPairwise iref.generics.constGenerics cs (constMatchesPolyConst krate bundle fuel') &&
          allPairwise iref.generics.traitRefs trs (traitRefMatchesId krate bundle fuel')
        | .Clause v, .Clause d i tid =>
          v.depth == d && v.id == i && tid == tr.traitDeclId
        | .ParentClause base cid, .ParentClause bId pcid tid ts cs =>
          cid == pcid && tid == tr.traitDeclId &&
          traitRefMatchesId krate bundle fuel' base bId &&
          allPairwise tr.traitGenerics.types ts (tyMatchesPolyTyId krate bundle fuel') &&
          allPairwise tr.traitGenerics.constGenerics cs (constMatchesPolyConst krate bundle fuel')
        | .SelfId, .SelfId tid => tid == tr.traitDeclId
        | .BuiltinOrAuto isNoop ps assocs isBuiltinClone,
          .BuiltinOrAuto tid pNoop pIds aIds pPointeeSelf? pIsCopyClone =>
          tid == tr.traitDeclId && isNoop == pNoop &&
          allPairwise ps pIds (traitRefMatchesId krate bundle fuel') &&
          (allPairwise assocs aIds fun (a1, t1) (a2, t2) =>
            a1 == a2 && tyMatchesPolyTyId krate bundle fuel' t1 t2) &&
          (if assocs.isEmpty &&
              ((cGetTraitDecl? krate tr.traitDeclId).map (·.itemMeta.name)) ==
                some "core::ptr::metadata::Pointee" then
             match tr.traitGenerics.types[0]?, pPointeeSelf? with
             | some st, some pst => tyMatchesPolyTyId krate bundle fuel' st pst
             | none, none => true
             | _, _ => false
           else pPointeeSelf?.isNone) &&
          pIsCopyClone == (isBuiltinClone &&
            match tr.traitGenerics.types.head? with
            | some selfTy => cIsProvablyBitwiseCloneTy krate selfTy 32
            | none => false)
        | .Dyn, .Dyn tid ts cs =>
          tid == tr.traitDeclId &&
          allPairwise tr.traitGenerics.types ts (tyMatchesPolyTyId krate bundle fuel') &&
          allPairwise tr.traitGenerics.constGenerics cs (constMatchesPolyConst krate bundle fuel')
        | .ItemClause base aid cid gatArgs,
          .ItemClause bId paid pcid tid ts cs trs trTs trCs =>
          aid == paid && cid == pcid && tid == tr.traitDeclId &&
          traitRefMatchesId krate bundle fuel' base bId &&
          allPairwise gatArgs.types ts (tyMatchesPolyTyId krate bundle fuel') &&
          allPairwise gatArgs.constGenerics cs (constMatchesPolyConst krate bundle fuel') &&
          allPairwise gatArgs.traitRefs trs (traitRefMatchesId krate bundle fuel') &&
          allPairwise tr.traitGenerics.types trTs (tyMatchesPolyTyId krate bundle fuel') &&
          allPairwise tr.traitGenerics.constGenerics trCs (constMatchesPolyConst krate bundle fuel')
        | _, _ => false

  /-- Kernel-reducible matcher verifying `fp` lowers to `callee`. -/
  def fnPtrMatchesPolyCallee (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (fp : FnPtr) (callee : PolyCallee) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match fp.kind, callee with
      | .Fun fid, .Fun fr =>
        fid == fr.funId &&
        allPairwise fp.generics.types fr.typeArgs (tyMatchesPolyTyId krate bundle fuel') &&
        allPairwise fp.generics.constGenerics fr.constArgs (constMatchesPolyConst krate bundle fuel') &&
        allPairwise fp.generics.traitRefs fr.traitRefs (traitRefMatchesId krate bundle fuel')
      | .Trait tr mid, .Trait trId pmid ts cs trs selfTy? =>
        mid == pmid &&
        traitRefMatchesId krate bundle fuel' tr trId &&
        allPairwise fp.generics.types ts (tyMatchesPolyTyId krate bundle fuel') &&
        allPairwise fp.generics.constGenerics cs (constMatchesPolyConst krate bundle fuel') &&
        allPairwise fp.generics.traitRefs trs (traitRefMatchesId krate bundle fuel') &&
        (match tr.traitGenerics.types[0]?, selfTy? with
         | none, none => true
         | some st, some stId => tyMatchesPolyTyId krate bundle fuel' st stId
         | _, _ => false)
      | _, _ => false

  /-- Kernel-reducible matcher verifying `c` lowers to `pc`. -/
  def constMatchesPolyConst (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (c : ConstExpr) (pc : PolyConst) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match c.kind, pc with
      | .Bool b, .Bool b' => b == b'
      | .Integer iv, .Int v mt => iv.value == v && mt == iv.ty.toMini bundle.targetPtrBytes
      | .Char ch, .Int v mt => Int.ofNat ch.val.toNat == v && mt == cU32IntTy
      | .Var v, .Var d i => v.depth == d && v.id == i
      | .SizeOf ty, .SizeOf tid => tyMatchesPolyTyId krate bundle fuel' ty tid
      | .AlignOf ty, .AlignOf tid => tyMatchesPolyTyId krate bundle fuel' ty tid
      | .TypeId ty, .TypeId tid => tyMatchesPolyTyId krate bundle fuel' ty tid
      | .OffsetOf tref vid? fid, .OffsetOf adtTid pvid? pfid =>
        vid? == pvid? && fid == pfid &&
        tyMatchesPolyTyId krate bundle fuel' (.Adt tref) adtTid
      | .PtrNoProvenance a, .PtrNoProvenance a' => a == a'
      | .FnDef fp, .FnPtr fid ts cs trs | .FnPtr fp, .FnPtr fid ts cs trs =>
        fnPtrMatchesPolyCallee krate bundle fuel' fp
          (.Fun { funId := fid, typeArgs := ts, constArgs := cs, traitRefs := trs })
      | .FnDef fp, .TraitFnPtr trId mid ts cs trs selfTy?
      | .FnPtr fp, .TraitFnPtr trId mid ts cs trs selfTy? =>
        fnPtrMatchesPolyCallee krate bundle fuel' fp (.Trait trId mid ts cs trs selfTy?)
      | .Global gid g, .GlobalRef pgid ts cs =>
        gid == pgid &&
        allPairwise g.types ts (tyMatchesPolyTyId krate bundle fuel') &&
        allPairwise g.constGenerics cs (constMatchesPolyConst krate bundle fuel')
      | .Discriminant tref vid, .Int v mt =>
        match cGetTypeDecl? krate tref.id with
        | some td =>
          match td.kind with
          | .Enum vs =>
            match vs[vid]? with
            | some var =>
              v == var.discriminant.value &&
              mt == var.discriminant.ty.toMini bundle.targetPtrBytes
            | none => false
          | _ => false
        | none => false
      | .Adt (some vid) [], .Int v mt =>
        match c.ty with
        | .Adt tref =>
          match cGetTypeDecl? krate tref.id with
          | some td =>
            match td.kind with
            | .Enum vs =>
              match vs[vid]? with
              | some var =>
                v == var.discriminant.value &&
                mt == var.discriminant.ty.toMini bundle.targetPtrBytes
              | none => false
            | _ => false
          | none => false
        | _ => false
      | .TraitConst tr cid, .TraitConst trId pcid =>
        cid == pcid && traitRefMatchesId krate bundle fuel' tr trId
      | _, _ => false
end

/-- Structural compatibility of two `PolyTyId`s in `bundle.polyTypes`, handling
    duplicate `PolyTyDef` entries across different indices (`P2-3`). -/
def cPolyTyIdCompat (bundle : PolyBundle) (fuel : Nat) (id1 id2 : PolyTyId) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match bundle.polyTypes[id1]?, bundle.polyTypes[id2]? with
    | none, _ | _, none => false
    | some d1, some d2 =>
      if id1 == id2 then true
      else match d1, d2 with
        | .Int it1, .Int it2 => it1 == it2
        | .Bool, .Bool | .Char, .Char | .RawByte, .RawByte
        | .FnDef, .FnDef | .FnPtr, .FnPtr | .Never, .Never => true
        | .Ref m1 p1, .Ref m2 p2 => m1 == m2 && cPolyTyIdCompat bundle fuel' p1 p2
        | .Box p1 a1?, .Box p2 a2? =>
          cPolyTyIdCompat bundle fuel' p1 p2 &&
          (match a1?, a2? with
           | none, none => true
           | some a1, some a2 => cPolyTyIdCompat bundle fuel' a1 a2
           | _, _ => false)
        | .RawPtr p1, .RawPtr p2
        | .PtrMetadata p1, .PtrMetadata p2
        | .DynMetadata p1, .DynMetadata p2
        | .Slice p1, .Slice p2 => cPolyTyIdCompat bundle fuel' p1 p2
        | .Array e1 c1, .Array e2 c2 =>
          cPolyTyIdCompat bundle fuel' e1 e2 && polyConstEqb c1 c2
        | .Adt did1 ts1 cs1 trs1, .Adt did2 ts2 cs2 trs2 =>
          did1 == did2 && trs1 == trs2 && polyConstListEqb cs1 cs2 &&
          allPairwise ts1 ts2 (cPolyTyIdCompat bundle fuel')
        | .VTablePtr t1, .VTablePtr t2 => t1 == t2
        | .Pattern b1 p1?, .Pattern b2 p2? =>
          p1? == p2? && cPolyTyIdCompat bundle fuel' b1 b2
        | .TypeVar d1 i1, .TypeVar d2 i2 => d1 == d2 && i1 == i2
        | .TraitType tr1 aid1 ts1 cs1 trs1, .TraitType tr2 aid2 ts2 cs2 trs2 =>
          tr1 == tr2 && aid1 == aid2 && trs1 == trs2 && polyConstListEqb cs1 cs2 &&
          allPairwise ts1 ts2 (cPolyTyIdCompat bundle fuel')
        | .DynTrait t1 a1 f1 u1 ata1, .DynTrait t2 a2 f2 u2 ata2 =>
          t1 == t2 && f1 == f2 && u1 == u2 &&
          allPairwise a1 a2 (fun (tr1, ai1, sp1, ty1?) (tr2, ai2, sp2, ty2?) =>
            tr1 == tr2 && ai1 == ai2 && sp1 == sp2 &&
            match ty1?, ty2? with
            | none, none => true
            | some x1, some x2 => cPolyTyIdCompat bundle fuel' x1 x2
            | _, _ => false) &&
          allPairwise ata1 ata2 (fun e1? e2? =>
            match e1?, e2? with
            | none, none => true
            | some (ts1, cs1), some (ts2, cs2) =>
              polyConstListEqb cs1 cs2 && allPairwise ts1 ts2 (cPolyTyIdCompat bundle fuel')
            | _, _ => false)
        | .Unsupported m1, .Unsupported m2 => m1 == m2
        | _, _ => false

def cLookupPfLocalTy? (pfLocals : List (Nat × PolyTyId)) (loc : Nat) : Option PolyTyId :=
  (pfLocals.find? (·.1 == loc)).map Prod.snd

def cCheckSynthLocalMatchesTy (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (pfLocals? : Option (List (Nat × PolyTyId))) (loc : Nat) (llbcTy : Ty) : Bool :=
  match pfLocals? with
  | none => true
  | some pfLocals =>
    match cLookupPfLocalTy? pfLocals loc with
    | some tyId => tyMatchesPolyTyId krate bundle fuel llbcTy tyId
    | none => false

def cCheckSynthLocalCompat (bundle : PolyBundle) (fuel : Nat)
    (pfLocals? : Option (List (Nat × PolyTyId))) (loc : Nat) (expectedTyId : PolyTyId) : Bool :=
  match pfLocals? with
  | none => true
  | some pfLocals =>
    match cLookupPfLocalTy? pfLocals loc with
    | some tyId => cPolyTyIdCompat bundle fuel tyId expectedTyId
    | none => false

def cCheckSynthLocalDef (bundle : PolyBundle)
    (pfLocals? : Option (List (Nat × PolyTyId))) (loc : Nat) (pred : PolyTyDef → Bool) : Bool :=
  match pfLocals? with
  | none => true
  | some pfLocals =>
    match cLookupPfLocalTy? pfLocals loc with
    | some tyId =>
      match bundle.polyTypes[tyId]? with
      | some pdef => pred pdef
      | none => false
    | none => false

private def cCoerceNeedsTransmute (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (ty : Ty) : Option (PolyTyId → Bool) :=
  match ty with
  | .Ref _ _ | .RawPtr _ _ => none
  | .Pattern _ _ =>
    let un := cUnwrapPatternTy ty
    some fun ptrTy =>
      match un with
      | .Ref _ _ | .RawPtr _ _ => tyMatchesPolyTyId krate bundle fuel un ptrTy
      | _ =>
        if cIsLoweredBoxTy krate un || cIsNonNullTy krate un then
          tyMatchesPolyTyId krate bundle fuel un ptrTy
        else
          let pt := (cDerefPointeeTy? krate un).getD un
          match bundle.polyTypes[ptrTy]? with
          | some (.RawPtr ptId) => tyMatchesPolyTyId krate bundle fuel pt ptId
          | _ => false
  | _ =>
    if cIsLoweredBoxTy krate ty || cIsNonNullTy krate ty then none
    else match cDerefPointeeTy? krate ty with
      | some pt =>
        some fun ptrTy =>
          match bundle.polyTypes[ptrTy]? with
          | some (.RawPtr ptId) => tyMatchesPolyTyId krate bundle fuel pt ptId
          | _ => false
      | none => none

private def cCoerceMetadataPtrMatches (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (ty : Ty) (inner pv : PolyValueExpr) : Bool :=
  match cCoerceNeedsTransmute krate bundle fuel ty with
  | some checkTy =>
    match pv with
    | .UnOp (.Cast (.Transmute ptrTy)) inner' =>
      checkTy ptrTy && polyValueEqb inner' inner
    | _ => false
  | none => polyValueEqb pv inner

private def cLenValMatchesPoly (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (baseTy : Ty) (baseExpr : PolyPlaceExpr) (lenVal : PolyValueExpr) : Bool :=
  match baseTy with
  | .Array _ len =>
    match lenVal with
    | .Constant pc usizeId =>
      cIsUsizePolyTy bundle usizeId &&
      constMatchesPolyConst krate bundle fuel len pc
    | _ => false
  | _ =>
    match lenVal with
    | .UnOp .GetMetadata (.AddrOf baseExpr' basePtrTy) =>
      polyPlaceEqb baseExpr baseExpr' &&
      match bundle.polyTypes[basePtrTy]? with
      | some (.RawPtr bPt) => tyMatchesPolyTyId krate bundle fuel baseTy bPt
      | _ => false
    | _ => false

/-- Provenance of a hoisted temporary local produced by `hoistConstOp` / `hoistPlaceConstGlobal`. -/
inductive HoistOrigin where
  | staticPtr (gid : GlobalDeclId)
  | refGlobal (gid : GlobalDeclId) (refTyId : PolyTyId)
  | initCall (callee : PolyCallee) (cc : CallingConvention) (tyId? : Option PolyTyId := none)
  | compound (rhs : PolyValueExpr) (env : List (Nat × HoistOrigin))

def cLookupHoistEnv (env : List (Nat × HoistOrigin)) (tmp : Nat) : Option HoistOrigin :=
  (env.find? (·.1 == tmp)).map Prod.snd

def cHoistEnvHas (env : List (Nat × HoistOrigin)) (tmp : Nat) : Bool :=
  env.any (·.1 == tmp)

def cHoistEnvErase (env : List (Nat × HoistOrigin)) (tmp : Nat) :
    List (Nat × HoistOrigin) :=
  env.filter (·.1 != tmp)

def cHoistEnvLocals (env : List (Nat × HoistOrigin)) : List Nat :=
  env.map Prod.fst

def cCalleeAbiMatches (krate : Crate) (bundle : PolyBundle) (fp : FnPtr)
    (cc : CallingConvention) : Bool :=
  match fp.kind with
  | .Fun fid =>
    match cGetFunDecl? krate fid with
    | some f => abiMatchesCc f.signature.abi cc
    | none =>
      match bundle.functions.find? (·.id == fid) with
      | some pf => pf.callingConvention == cc
      | none => cc == .Rust
  | .Trait tr mid =>
    match (cGetTraitDecl? krate tr.traitDeclId).bind (fun td => (td.methodSigs[mid]?).join) with
    | some msig => abiMatchesCc msig.abi cc
    | none => cc == .Rust
  | .Builtin _ => false

def cIsHoistableFnConst (krate : Crate) (c : ConstExpr) : Bool :=
  match (cUnwrapConstCast c).kind with
  | .Global gid g =>
    match cGetGlobalDecl? krate gid with
    | some gd =>
      (gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome &&
       g.types.isEmpty && g.constGenerics.isEmpty && g.traitRefs.isEmpty) ||
      (!gd.isStatic && gd.bytes.isNone && gd.initFun?.isSome)
    | none => false
  | .RefGlobal gid g =>
    match cGetGlobalDecl? krate gid with
    | some gd =>
      gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome &&
      g.types.isEmpty && g.constGenerics.isEmpty && g.traitRefs.isEmpty
    | none => false
  | .TraitConst tr cid =>
    let isSizedProp :=
      ((cGetTraitDecl? krate tr.traitDeclId).map (·.itemMeta.name)) == some "core::mem::SizedTypeProperties"
    let isScalarTy := match c.ty with | .Scalar .Bool | .Scalar (.Integer _) => true | _ => false
    if isSizedProp && isScalarTy then false
    else match tr.kind with
      | .TraitImpl iref =>
        match cGetTraitImpl? krate iref.id with
        | some timpl =>
          match timpl.consts.find? (·.1 == cid) with
          | some (_, gid, _) =>
            match cGetGlobalDecl? krate gid with
            | some gd => !gd.bytes.isSome
            | none => true
          | none => true
        | none => true
      | _ => true
  | _ => false

def cMatchesGlobalInitFun (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (gid : GlobalDeclId) (g : GenericArgs) (fr : PolyFunRef) (cc : CallingConvention) : Bool :=
  match cGetGlobalDecl? krate gid with
  | some gd =>
    !gd.isStatic && gd.bytes.isNone &&
    match gd.initFun? with
    | some initFid =>
      initFid == fr.funId &&
      let callGens := match gd.initGenerics? with
        | some fg => substGenericArgs g fg
        | none => g
      fnPtrMatchesPolyCallee krate bundle fuel { kind := .Fun initFid, generics := callGens } (.Fun fr) &&
      cCalleeAbiMatches krate bundle { kind := .Fun initFid, generics := callGens } cc
    | none => false
  | none => false

def cMatchesConstGlobalInitCallee (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (op : Operand) (callee : PolyCallee) (cc : CallingConvention) : Bool :=
  match op, callee with
  | .Const c, _ =>
    match (cUnwrapConstCast c).kind, callee with
    | .Global gid g, .Fun fr => cMatchesGlobalInitFun krate bundle fuel gid g fr cc
    | .TraitConst tr cid, .TraitConstInit trId pcid =>
      cIsHoistableFnConst krate c &&
      cid == pcid && cc == .Rust && traitRefMatchesId krate bundle fuel tr trId
    | _, _ => false
  | .Copy { kind := .Global gid g, .. }, .Fun fr
  | .Move { kind := .Global gid g, .. }, .Fun fr =>
    cMatchesGlobalInitFun krate bundle fuel gid g fr cc
  | _, _ => false

mutual
  /-- Kernel-reducible matcher verifying LLBC `Place` lowers to `PolyPlaceExpr`,
      parameterized by live hoisted temporary bindings `hoistEnv`. -/
  def placeMatchesPolyH (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (hoistEnv : List (Nat × HoistOrigin)) (p : Place) (pp : PolyPlaceExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match p.kind with
      | .Local id =>
        match pp with
        | .Local pid => id == pid
        | _ => false
      | .Global gid g =>
        match pp with
        | .Global pgid ts cs =>
          gid == pgid &&
          allPairwise g.types ts (tyMatchesPolyTyId krate bundle fuel') &&
          allPairwise g.constGenerics cs (constMatchesPolyConst krate bundle fuel')
        | .Local tmp =>
          match cLookupHoistEnv hoistEnv tmp with
          | some (.initCall (.Fun fr) cc tyId?) =>
            cMatchesGlobalInitFun krate bundle fuel' gid g fr cc &&
            (match tyId? with
             | some tyId => tyMatchesPolyTyId krate bundle fuel' p.ty tyId
             | none => true)
          | _ => false
        | .Deref (.Load (.Local tmpPtr)) ptId =>
          match cLookupHoistEnv hoistEnv tmpPtr with
          | some (.staticPtr sgid) =>
            gid == sgid && g.types.isEmpty && g.constGenerics.isEmpty && g.traitRefs.isEmpty &&
            (match cGetGlobalDecl? krate gid with
             | some gd => gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome
             | none => false) &&
            tyMatchesPolyTyId krate bundle fuel' p.ty ptId
          | _ => false
        | _ => false
      | .Projection base elem =>
        let isPackedSubIdx := match base.kind, elem with
          | .Projection innerBase (.Subslice _ _ _), .Index _ false =>
            (placePackedMinAlignTotal? krate bundle.targetTriple innerBase).isSome
          | _, _ => false
        if isPackedSubIdx then
          match base.kind, elem, pp with
          | .Projection innerBase (.Subslice fromOp _ _), .Index idxOp false,
            .Index innerExpr (.BinOp (.Int .Add) fromVal idxVal) =>
            placeMatchesPolyH krate bundle fuel' hoistEnv innerBase innerExpr &&
            operandMatchesPolyH krate bundle fuel' hoistEnv fromOp fromVal &&
            operandMatchesPolyH krate bundle fuel' hoistEnv idxOp idxVal
          | _, _, _ => false
        else
          match elem, pp with
        | .Deref, .Deref (.Load baseExpr) ptId =>
          placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr &&
          tyMatchesPolyTyId krate bundle fuel' p.ty ptId
        | .Field none fid, _ =>
          if fid == 0 && cIsNonNullTy krate base.ty then
            placeMatchesPolyH krate bundle fuel' hoistEnv base pp
          else if (fid == 0 || fid == 1) &&
              (cIsLoweredBoxTy krate base.ty || cIsDynMetadataTy krate base.ty) then
            match pp with
            | .Deref (.UnOp (.Cast (.Transmute fieldPtrTy))
                (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))) fieldTy =>
              placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr &&
              tyMatchesPolyTyId krate bundle fuel' p.ty fieldTy &&
              (match bundle.polyTypes[basePtrTy]?, bundle.polyTypes[fieldPtrTy]? with
               | some (.RawPtr bPt), some (.RawPtr fPt) =>
                 tyMatchesPolyTyId krate bundle fuel' base.ty bPt && fPt == fieldTy
               | _, _ => false)
            | _ => false
          else
            match pp with
            | .Field baseExpr pfid =>
              fid == pfid && placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr
            | _ => false
        | .Field (some vid) fid, .Field (.Downcast baseExpr adtId pvid) pfid =>
          match base.ty with
          | .Adt ref =>
            adtId == ref.id && vid == pvid && fid == pfid &&
            placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr
          | _ => false
        | .Index off false, .Index baseExpr offVal =>
          placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr &&
          operandMatchesPolyH krate bundle fuel' hoistEnv off offVal
        | .Index off true, .Index baseExpr (.BinOp (.Int .Sub) lenVal offVal) =>
          placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr &&
          operandMatchesPolyH krate bundle fuel' hoistEnv off offVal &&
          cLenValMatchesPoly krate bundle fuel' base.ty baseExpr lenVal
        | .Subslice fromOp toOp fromEnd, .Deref ptrVal resPt =>
          match base.ty with
          | .Array e _ | .Slice e =>
            tyMatchesPolyTyId krate bundle fuel' p.ty resPt &&
            match p.ty with
            | .Slice _ =>
              match ptrVal with
              | .BinOp (.ConstructWidePointer resPtrTy false)
                  (.BinOp (.PtrOffset true) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))
                    (.BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId)))
                  (.BinOp (.Int .Sub) endIdx fromVal') =>
                placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr &&
                operandMatchesPolyH krate bundle fuel' hoistEnv fromOp fromVal &&
                polyValueEqb fromVal fromVal' &&
                tyMatchesPolyTyId krate bundle fuel' e elemPolyId &&
                (match bundle.polyTypes[basePtrTy]?, bundle.polyTypes[resPtrTy]? with
                 | some (.RawPtr bPt), some (.RawPtr rPt) =>
                   tyMatchesPolyTyId krate bundle fuel' base.ty bPt && rPt == resPt
                 | _, _ => false) &&
                (if fromEnd then
                  match endIdx with
                  | .BinOp (.Int .Sub) lenVal toVal =>
                    cLenValMatchesPoly krate bundle fuel' base.ty baseExpr lenVal &&
                    operandMatchesPolyH krate bundle fuel' hoistEnv toOp toVal
                  | _ => false
                 else operandMatchesPolyH krate bundle fuel' hoistEnv toOp endIdx)
              | _ => false
            | _ =>
              match ptrVal with
              | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))
                  (.BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId)) =>
                placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr &&
                operandMatchesPolyH krate bundle fuel' hoistEnv fromOp fromVal &&
                tyMatchesPolyTyId krate bundle fuel' e elemPolyId &&
                (match bundle.polyTypes[basePtrTy]? with
                 | some (.RawPtr bPt) => tyMatchesPolyTyId krate bundle fuel' base.ty bPt
                 | _ => false)
              | _ => false
          | _ => false
        | .Offset bytes inBounds,
          .Deref (.BinOp (.PtrOffset inB') (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))
            byteVal) resPt =>
          inBounds == inB' &&
          placeMatchesPolyH krate bundle fuel' hoistEnv base baseExpr &&
          operandMatchesPolyH krate bundle fuel' hoistEnv bytes byteVal &&
          tyMatchesPolyTyId krate bundle fuel' p.ty resPt &&
          (match bundle.polyTypes[basePtrTy]? with
           | some (.RawPtr bPt) => tyMatchesPolyTyId krate bundle fuel' base.ty bPt
           | _ => false)
        | _, _ => false

  /-- Kernel-reducible matcher verifying LLBC `Operand` lowers to `PolyValueExpr`,
      parameterized by live hoisted temporary bindings `hoistEnv`. -/
  def operandMatchesPolyH (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (hoistEnv : List (Nat × HoistOrigin)) (op : Operand) (pv : PolyValueExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match op with
      | .Copy p | .Move p =>
        match cPackedSubsliceInfo? krate bundle.targetTriple p with
        | some (base, fromIdx, count) =>
          match pv with
          | .Tuple elemLoads resPt =>
            tyMatchesPolyTyId krate bundle fuel' p.ty resPt &&
            elemLoads.length == count &&
            (elemLoads.zipIdx).all fun (e, i) =>
              match e with
              | .Load (.Index mBase (.Constant (.Int iv usizeInt) usizeId)) =>
                iv == Int.ofNat (fromIdx + i) &&
                usizeInt == { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } &&
                cIsUsizePolyTy bundle usizeId &&
                placeMatchesPolyH krate bundle fuel' hoistEnv base mBase
              | _ => false
          | _ => false
        | none =>
          match p.kind with
          | .Projection base .PtrMetadata =>
            match pv with
            | .UnOp (.GetUserMetadata destPolyTy) ptrVal =>
              tyMatchesPolyTyId krate bundle fuel' p.ty destPolyTy &&
              match cCoerceNeedsTransmute krate bundle fuel' base.ty with
              | some _ =>
                match ptrVal with
                | .UnOp (.Cast (.Transmute _)) (.Load pp) =>
                  placeMatchesPolyH krate bundle fuel' hoistEnv base pp &&
                  cCoerceMetadataPtrMatches krate bundle fuel' base.ty (.Load pp) ptrVal
                | _ => false
              | none =>
                match ptrVal with
                | .Load pp =>
                  placeMatchesPolyH krate bundle fuel' hoistEnv base pp &&
                  cCoerceMetadataPtrMatches krate bundle fuel' base.ty (.Load pp) ptrVal
                | _ => false
            | _ => false
          | _ =>
            match pv with
            | .Load pp => placeMatchesPolyH krate bundle fuel' hoistEnv p pp
            | _ => false
      | .Const c =>
        let directMatch : Bool := match c.kind with
          | .Char _ =>
            match pv with
            | .UnOp (.Cast (.Transmute tyId)) (.Constant pc u32Id) =>
              tyMatchesPolyTyId krate bundle fuel' c.ty tyId &&
              cIsU32PolyTy bundle u32Id &&
              constMatchesPolyConst krate bundle fuel' c pc
            | _ => false
          | .FnDef _ =>
            match pv with
            | .Tuple [] uid => cIsUnitPolyTy krate bundle uid
            | _ => false
          | .Repeat val cnt =>
            match cnt.kind with
            | .Integer iv =>
              match pv with
              | .Tuple elems tyId =>
                iv.value ≥ 0 &&
                tyMatchesPolyTyId krate bundle fuel' c.ty tyId &&
                elems.length == iv.value.toNat &&
                elems.all fun e => operandMatchesPolyH krate bundle fuel' hoistEnv (.Const val) e
              | _ => false
            | _ =>
              match pv with
              | .Repeat mv mCnt tyId =>
                tyMatchesPolyTyId krate bundle fuel' c.ty tyId &&
                operandMatchesPolyH krate bundle fuel' hoistEnv (.Const val) mv &&
                constMatchesPolyConst krate bundle fuel' cnt mCnt
              | _ => false
          | .Adt (some vid) fields =>
            match c.ty, pv with
            | .Adt ref, .Variant adtId pvid (.Tuple vals tyId) tyId' =>
              adtId == ref.id && vid == pvid && tyId == tyId' &&
              tyMatchesPolyTyId krate bundle fuel' c.ty tyId &&
              allPairwise fields vals fun f v => operandMatchesPolyH krate bundle fuel' hoistEnv (.Const f) v
            | _, _ => false
          | .Adt none fields =>
            if cIsNonNullTy krate c.ty then
              match fields, pv with
              | [f], .UnOp (.Cast (.Transmute tyId)) v =>
                tyMatchesPolyTyId krate bundle fuel' c.ty tyId &&
                operandMatchesPolyH krate bundle fuel' hoistEnv (.Const f) v
              | _, _ => false
            else if cIsLoweredBoxTy krate c.ty || cIsDynMetadataTy krate c.ty then
              match fields, pv with
              | f :: _, .UnOp (.Cast (.Transmute tyId)) v =>
                tyMatchesPolyTyId krate bundle fuel' c.ty tyId &&
                operandMatchesPolyH krate bundle fuel' hoistEnv (.Const f) v
              | _, _ => false
            else
              match pv with
              | .Tuple vals tyId =>
                tyMatchesPolyTyId krate bundle fuel' c.ty tyId &&
                allPairwise fields vals fun f v => operandMatchesPolyH krate bundle fuel' hoistEnv (.Const f) v
              | _ => false
          | .RawMemory bs rels =>
            match pv with
            | .Load (.Global gid [] []) =>
              match bundle.globals.find? (·.id == gid) with
              | some gd =>
                gd.bytes == some bs &&
                tyMatchesPolyTyId krate bundle fuel' c.ty gd.ty &&
                gd.relocations == rels.map fun r =>
                  { offset := r.offset, globalId := r.globalId, targetOffset := r.targetOffset }
              | none => false
            | _ => false
          | _ =>
            match pv with
            | .Constant pc tyId =>
              constMatchesPolyConst krate bundle fuel' c pc &&
              tyMatchesPolyTyId krate bundle fuel' c.ty tyId
            | _ => false
        directMatch ||
        match pv with
        | .Load (.Local tmp) =>
          match cLookupHoistEnv hoistEnv tmp with
          | some (.initCall callee cc tyId?) =>
            cMatchesConstGlobalInitCallee krate bundle fuel' (.Const c) callee cc &&
            (match tyId? with
             | some tyId => tyMatchesPolyTyId krate bundle fuel' c.ty tyId
             | none => true)
          | some (.refGlobal sgid refTyId) =>
            match (cUnwrapConstCast c).kind with
            | .RefGlobal gid g =>
              gid == sgid && g.types.isEmpty && g.constGenerics.isEmpty && g.traitRefs.isEmpty &&
              (match cGetGlobalDecl? krate gid with
               | some gd => gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome
               | none => false) &&
              tyMatchesPolyTyId krate bundle fuel' c.ty refTyId
            | _ => false
          | some (.compound rhs envSnap) =>
            match c.kind with
            | .Repeat _ _ | .Adt _ _ =>
              operandMatchesPolyH krate bundle fuel' envSnap (.Const c) rhs
            | _ => false
          | _ => false
        | .Load (.Deref (.Load (.Local tmpPtr)) ptId) =>
          match cLookupHoistEnv hoistEnv tmpPtr with
          | some (.staticPtr sgid) =>
            match (cUnwrapConstCast c).kind with
            | .Global gid g =>
              gid == sgid && g.types.isEmpty && g.constGenerics.isEmpty && g.traitRefs.isEmpty &&
              (match cGetGlobalDecl? krate gid with
               | some gd => gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome
               | none => false) &&
              tyMatchesPolyTyId krate bundle fuel' c.ty ptId
            | _ => false
          | _ => false
        | _ => false
end

/-- Kernel-reducible matcher verifying LLBC `Place` lowers to `PolyPlaceExpr`. -/
def placeMatchesPoly (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (p : Place) (pp : PolyPlaceExpr) : Bool :=
  placeMatchesPolyH krate bundle fuel [] p pp

/-- Kernel-reducible matcher verifying LLBC `Operand` lowers to `PolyValueExpr`. -/
def operandMatchesPoly (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (op : Operand) (pv : PolyValueExpr) : Bool :=
  operandMatchesPolyH krate bundle fuel [] op pv

private def cUnwrapLeafMatchesPoly (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (hoistEnv : List (Nat × HoistOrigin)) (operand : Operand) (srcTy : Ty) (srcPtrOp : PolyValueExpr) : Bool :=
  if !cNeedsRawPtrWrap krate srcTy then
    operandMatchesPolyH krate bundle fuel hoistEnv operand srcPtrOp
  else
    match cDerefPointeeTy? krate srcTy, srcPtrOp with
    | some sPt, .UnOp (.Cast (.Transmute srcPtrId)) inner =>
      (match bundle.polyTypes[srcPtrId]? with
       | some (.RawPtr sPtId) => tyMatchesPolyTyId krate bundle fuel sPt sPtId
       | _ => false) &&
      operandMatchesPolyH krate bundle fuel hoistEnv operand inner
    | _, _ => false

private def cCastMatchesPolyH (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (hoistEnv : List (Nat × HoistOrigin)) (cast : CastKind) (operand : Operand) (destTy : Ty)
    (pv : PolyValueExpr) : Bool :=
  let srcTy := cOperandTy operand
  match cast with
  | .Scalar (.Integer it) =>
    match pv with
    | .UnOp (.Cast (.IntToInt mt)) intOp =>
      mt == it.toMini bundle.targetPtrBytes &&
      match srcTy with
      | .Scalar .Char =>
        match intOp with
        | .UnOp (.Cast (.Transmute u32Id)) inner =>
          cIsU32PolyTy bundle u32Id && operandMatchesPolyH krate bundle fuel hoistEnv operand inner
        | _ => false
      | .Scalar .Bool =>
        match intOp with
        | .UnOp (.Cast (.Transmute u8Id)) inner =>
          cIsU8PolyTy bundle u8Id && operandMatchesPolyH krate bundle fuel hoistEnv operand inner
        | _ => false
      | _ => operandMatchesPolyH krate bundle fuel hoistEnv operand intOp
    | _ => false
  | .Scalar .Char =>
    match pv with
    | .UnOp (.Cast (.Transmute charId)) (.UnOp (.Cast (.IntToInt mt)) inner) =>
      bundle.polyTypes[charId]? == some .Char &&
      mt == cU32IntTy &&
      operandMatchesPolyH krate bundle fuel hoistEnv operand inner
    | _ => false
  | .Scalar _ => false
  | .RawPtr _ =>
    match srcTy with
    | .RawPtr srcPt _ | .Ref srcPt _ =>
      match pv with
      | .UnOp (.Cast (.RawPtrCast srcPtId tgt)) inner =>
        tyMatchesPolyTyId krate bundle fuel destTy tgt &&
        tyMatchesPolyTyId krate bundle fuel srcPt srcPtId &&
        operandMatchesPolyH krate bundle fuel hoistEnv operand inner
      | _ => false
    | _ =>
      match pv with
      | .UnOp (.Cast (.Transmute tgt)) inner =>
        tyMatchesPolyTyId krate bundle fuel destTy tgt &&
        operandMatchesPolyH krate bundle fuel hoistEnv operand inner
      | _ => false
  | .Transmute _ | .FnPtr _ | .Other "Subtype" =>
    match pv with
    | .UnOp (.Cast (.Transmute tgt)) inner =>
      tyMatchesPolyTyId krate bundle fuel destTy tgt &&
      operandMatchesPolyH krate bundle fuel hoistEnv operand inner
    | _ => false
  | .Other "FnDefToFnPtr" =>
    match srcTy, pv with
    | .FnDef fp, .Constant (.FnPtr fid ts cs trs) tgt =>
      tyMatchesPolyTyId krate bundle fuel destTy tgt &&
      fnPtrMatchesPolyCallee krate bundle fuel fp
        (.Fun { funId := fid, typeArgs := ts, constArgs := cs, traitRefs := trs })
    | .FnDef fp, .Constant (.TraitFnPtr trId mid ts cs trs selfTy?) tgt =>
      tyMatchesPolyTyId krate bundle fuel destTy tgt &&
      fnPtrMatchesPolyCallee krate bundle fuel fp (.Trait trId mid ts cs trs selfTy?)
    | _, _ => false
  | .Other "FnPtrToUnsafe" => operandMatchesPolyH krate bundle fuel hoistEnv operand pv
  | .Concretize _ path =>
    (path.isEmpty || cIsLeafPtrTy krate destTy) &&
    cIsLeafPtrTy krate srcTy && cIsLeafPtrTy krate destTy &&
    match pv with
    | .UnOp (.Cast (.Transmute tgt)) (.UnOp .GetThinPointer srcPtrOp) =>
      tyMatchesPolyTyId krate bundle fuel destTy tgt &&
      cUnwrapLeafMatchesPoly krate bundle fuel hoistEnv operand srcTy srcPtrOp
    | _ => false
  | .Unsize _ metadata path =>
    let matchConstruct (thinVal metaVal : PolyValueExpr) : Bool :=
      (match thinVal with
       | .UnOp .GetThinPointer srcOp =>
         cUnwrapLeafMatchesPoly krate bundle fuel hoistEnv operand srcTy srcOp
       | _ => false) &&
      match metadata with
      | .Length len =>
        match metaVal with
        | .Constant pc usizeId =>
          cIsUsizePolyTy bundle usizeId && constMatchesPolyConst krate bundle fuel len pc
        | _ => false
      | .VTable traitRef vtableConst =>
        match (cUnwrapConstCast vtableConst).kind with
        | .RefGlobal gid g =>
          match metaVal with
          | .Constant (.VTablePtr pgid ptid ts cs trs) metaTyId =>
            gid == pgid && ptid == traitRef.traitDeclId &&
            bundle.polyTypes[metaTyId]? == some (.VTablePtr traitRef.traitDeclId) &&
            allPairwise g.types ts (tyMatchesPolyTyId krate bundle fuel) &&
            allPairwise g.constGenerics cs (constMatchesPolyConst krate bundle fuel) &&
            allPairwise g.traitRefs trs (traitRefMatchesId krate bundle fuel)
          | _ => false
        | .VTableRef ptrTr =>
          match metaVal with
          | .Constant (.TraitVTablePtr trId ptid) metaTyId =>
            ptid == traitRef.traitDeclId &&
            bundle.polyTypes[metaTyId]? == some (.VTablePtr traitRef.traitDeclId) &&
            traitRefMatchesId krate bundle fuel ptrTr trId
          | _ => false
        | _ =>
          match metaVal with
          | .Constant (.TraitVTablePtr trId ptid) metaTyId =>
            ptid == traitRef.traitDeclId &&
            bundle.polyTypes[metaTyId]? == some (.VTablePtr traitRef.traitDeclId) &&
            traitRefMatchesId krate bundle fuel traitRef trId
          | _ => false
      | .UnsizeClause _ | .CoerceUnsizedClause _ | .Unknown =>
        match cDerefPointeeTy? krate srcTy, metaVal with
        | some (.Array _ len), .Constant pc usizeId =>
          cIsUsizePolyTy bundle usizeId && constMatchesPolyConst krate bundle fuel len pc
        | _, _ => false
      | .VTableUpcast _ => false
    (path.isEmpty || cIsLeafPtrTy krate destTy) &&
    cIsLeafPtrTy krate srcTy && cIsLeafPtrTy krate destTy &&
    match metadata with
    | .VTableUpcast [] =>
      let sameTraitOk := match cDerefPointeeTy? krate srcTy, cDerefPointeeTy? krate destTy with
        | some sPt, some dPt =>
          match cPointeeVTableTraitId? krate sPt 16, cPointeeVTableTraitId? krate dPt 16 with
          | some sTid, some dTid => sTid == dTid
          | _, _ => true
        | _, _ => true
      if !sameTraitOk then false
      else match pv with
        | .UnOp (.Cast (.Transmute tgt)) inner =>
          tyMatchesPolyTyId krate bundle fuel destTy tgt &&
          operandMatchesPolyH krate bundle fuel hoistEnv operand inner
        | _ => false
    | .VTableUpcast (_ :: _) => false
    | _ =>
      match pv with
      | .BinOp (.ConstructWidePointer tgt false) thinVal metaVal =>
        !cNeedsRawPtrWrap krate destTy &&
        tyMatchesPolyTyId krate bundle fuel destTy tgt &&
        matchConstruct thinVal metaVal
      | .UnOp (.Cast (.Transmute tgt)) (.BinOp (.ConstructWidePointer dstPtrId false) thinVal metaVal) =>
        cNeedsRawPtrWrap krate destTy &&
        tyMatchesPolyTyId krate bundle fuel destTy tgt &&
        (match cDerefPointeeTy? krate destTy, bundle.polyTypes[dstPtrId]? with
         | some dPt, some (.RawPtr dPtId) => tyMatchesPolyTyId krate bundle fuel dPt dPtId
         | _, _ => false) &&
        matchConstruct thinVal metaVal
      | _ => false
  | _ => false

/-- Kernel-reducible matcher verifying LLBC `Rvalue` lowers to `PolyValueExpr`,
    parameterized by live hoisted temporary bindings `hoistEnv`. -/
def rvalueMatchesPolyH (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (hoistEnv : List (Nat × HoistOrigin)) (rval : Rvalue) (destTy : Ty) (pv : PolyValueExpr) : Bool :=
  match rval with
  | .Use op _ => operandMatchesPolyH krate bundle fuel hoistEnv op pv
  | .Ref place bk =>
    match pv with
    | .AddrOf target ptrTy =>
      placeMatchesPolyH krate bundle fuel hoistEnv place target &&
      let expectedMutbl : Specr.Mutability := match bk with
        | .Mut | .TwoPhaseMut | .UniqueImmutable => .Mutable
        | _ => .Immutable
      match bundle.polyTypes[ptrTy]? with
      | some (.Ref m pt) => m == expectedMutbl && tyMatchesPolyTyId krate bundle fuel place.ty pt
      | _ => false
    | _ => false
  | .RawPtr place _ =>
    match pv with
    | .AddrOf target ptrTy =>
      placeMatchesPolyH krate bundle fuel hoistEnv place target &&
      match bundle.polyTypes[ptrTy]? with
      | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle fuel place.ty pt
      | _ => false
    | _ => false
  | .Discriminant place =>
    let matchDisc : PolyValueExpr → Bool
      | .GetDiscriminant pp (some pty) =>
        placeMatchesPolyH krate bundle fuel hoistEnv place pp &&
        tyMatchesPolyTyId krate bundle fuel place.ty pty
      | _ => false
    let un := cUnwrapPatternTy destTy
    match un with
    | .Scalar (.Integer it) =>
      match destTy with
      | .Pattern _ _ =>
        match pv with
        | .UnOp (.Cast (.Transmute tgt)) (.UnOp (.Cast (.IntToInt mt)) d) =>
          tyMatchesPolyTyId krate bundle fuel destTy tgt &&
          mt == it.toMini bundle.targetPtrBytes && matchDisc d
        | _ => false
      | _ =>
        match pv with
        | .UnOp (.Cast (.IntToInt mt)) d =>
          mt == it.toMini bundle.targetPtrBytes && matchDisc d
        | _ => false
    | _ => matchDisc pv
  | .Aggregate kind ops =>
    match kind, pv with
    | .Adt ref (some vid) _, .Variant adtId pvid (.Tuple vals tyId) tyId' =>
      adtId == ref.id && vid == pvid && tyId == tyId' &&
      tyMatchesPolyTyId krate bundle fuel destTy tyId &&
      allPairwise ops vals (operandMatchesPolyH krate bundle fuel hoistEnv)
    | .Adt _ none (some fid), .Union pfid v tyId =>
      fid == pfid && tyMatchesPolyTyId krate bundle fuel destTy tyId &&
      match ops.head? with
      | some op0 => operandMatchesPolyH krate bundle fuel hoistEnv op0 v
      | none => false
    | .Adt ref none none, _ =>
      if cIsNonNullRef krate ref then
        match ops, pv with
        | [op0], .UnOp (.Cast (.Transmute tyId)) v =>
          tyMatchesPolyTyId krate bundle fuel destTy tyId &&
          operandMatchesPolyH krate bundle fuel hoistEnv op0 v
        | _, _ => false
      else if cIsLoweredBoxTy krate destTy || cIsDynMetadataTy krate destTy then
        match ops, pv with
        | op0 :: _, .UnOp (.Cast (.Transmute tyId)) v =>
          tyMatchesPolyTyId krate bundle fuel destTy tyId &&
          operandMatchesPolyH krate bundle fuel hoistEnv op0 v
        | _, _ => false
      else
        match pv with
        | .Tuple vals tyId =>
          tyMatchesPolyTyId krate bundle fuel destTy tyId &&
          allPairwise ops vals (operandMatchesPolyH krate bundle fuel hoistEnv)
        | _ => false
    | .Array _ _, .Tuple vals tyId =>
      tyMatchesPolyTyId krate bundle fuel destTy tyId &&
      allPairwise ops vals (operandMatchesPolyH krate bundle fuel hoistEnv)
    | .RawPtr _ _, .BinOp (.ConstructWidePointer tyId true) thin metaVal =>
      tyMatchesPolyTyId krate bundle fuel destTy tyId &&
      match ops with
      | [opThin, opMeta] =>
        operandMatchesPolyH krate bundle fuel hoistEnv opThin thin &&
        operandMatchesPolyH krate bundle fuel hoistEnv opMeta metaVal
      | _ => false
    | _, _ => false
  | .UnaryOp op operand =>
    match op with
    | .Not =>
      match cOperandTy operand with
      | .Scalar .Bool =>
        match pv with
        | .UnOp .BoolNot inner => operandMatchesPolyH krate bundle fuel hoistEnv operand inner
        | _ => false
      | _ =>
        match pv with
        | .UnOp (.Int .BitNot) inner => operandMatchesPolyH krate bundle fuel hoistEnv operand inner
        | _ => false
    | .Neg .Wrap =>
      match pv with
      | .UnOp (.Int .Neg) inner => operandMatchesPolyH krate bundle fuel hoistEnv operand inner
      | _ => false
    | .Neg .UB =>
      match cUnwrapPatternTy (cOperandTy operand), pv with
      | .Scalar (.Integer it), .BinOp (.Int .SubUnchecked) (.Constant (.Int 0 mt) ity) inner =>
        mt == it.toMini bundle.targetPtrBytes &&
        bundle.polyTypes[ity]? == some (.Int mt) &&
        operandMatchesPolyH krate bundle fuel hoistEnv operand inner
      | _, _ => false
    | .Neg .Panic => false
    | .Cast ck => cCastMatchesPolyH krate bundle fuel hoistEnv ck operand destTy pv
    | .PtrMetadata =>
      match pv with
      | .UnOp (.GetUserMetadata destPolyTy) ptrVal =>
        tyMatchesPolyTyId krate bundle fuel destTy destPolyTy &&
        match cCoerceNeedsTransmute krate bundle fuel (cOperandTy operand) with
        | some _ =>
          match ptrVal with
          | .UnOp (.Cast (.Transmute _)) inner =>
            operandMatchesPolyH krate bundle fuel hoistEnv operand inner &&
            cCoerceMetadataPtrMatches krate bundle fuel (cOperandTy operand) inner ptrVal
          | _ => false
        | none =>
          operandMatchesPolyH krate bundle fuel hoistEnv operand ptrVal &&
          cCoerceMetadataPtrMatches krate bundle fuel (cOperandTy operand) ptrVal ptrVal
      | _ => false
    | .VTableLookup tref fieldKey =>
      if !(fieldKey == "Drop" || fieldKey.startsWith "Method:") then false
      else match cGetTypeDecl? krate tref.id with
        | none => false
        | some td =>
          match td.vtableFields.find? (·.1 == fieldKey) with
          | none => false
          | some (_, idx) =>
            let isAlreadyVtPtr : Bool := match cOperandTy operand, td.vtableTraitId with
              | .Ref pt _, some vtTid | .RawPtr pt _, some vtTid =>
                cVtablePointeeTraitId? krate pt == some vtTid
              | _, _ => false
            let matchLookup : PolyValueExpr → Bool
              | .UnOp (.VTableMethodLookup pidx) vtExpr =>
                idx == pidx &&
                if isAlreadyVtPtr then
                  operandMatchesPolyH krate bundle fuel hoistEnv operand vtExpr
                else match td.vtableTraitId with
                  | some vtTid =>
                    match vtExpr with
                    | .UnOp (.Cast (.Transmute vtPtrTy)) inner =>
                      bundle.polyTypes[vtPtrTy]? == some (.VTablePtr vtTid) &&
                      operandMatchesPolyH krate bundle fuel hoistEnv operand inner
                    | _ => false
                  | none => operandMatchesPolyH krate bundle fuel hoistEnv operand vtExpr
              | _ => false
            match destTy with
            | .FnPtr _ _ => matchLookup pv
            | _ =>
              match pv with
              | .UnOp (.Cast (.Transmute tgt)) lookup =>
                tyMatchesPolyTyId krate bundle fuel destTy tgt && matchLookup lookup
              | _ => false
  | .BinaryOp op lhs rhs =>
    let ltyRaw := cOperandTy lhs
    let rtyRaw := cOperandTy rhs
    let lty := cUnwrapPatternTy ltyRaw
    let isBool := match lty with | .Scalar .Bool => true | _ => false
    let expectedOp? : Option PolyBinOp := match op with
      | .Add .Wrap => some (.Int .Add)
      | .Add .UB => some (.Int .AddUnchecked)
      | .Sub .Wrap => some (.Int .Sub)
      | .Sub .UB => some (.Int .SubUnchecked)
      | .Mul .Wrap => some (.Int .Mul)
      | .Mul .UB => some (.Int .MulUnchecked)
      | .Div .Wrap | .Div .UB => some (.Int .Div)
      | .Rem .Wrap | .Rem .UB => some (.Int .Rem)
      | .Shl .Wrap => some (.Int .Shl)
      | .Shl .UB => some (.Int .ShlUnchecked)
      | .Shr .Wrap => some (.Int .Shr)
      | .Shr .UB => some (.Int .ShrUnchecked)
      | .AddChecked => some (.IntWithOverflow .Add)
      | .SubChecked => some (.IntWithOverflow .Sub)
      | .MulChecked => some (.IntWithOverflow .Mul)
      | .BitAnd => some (if isBool then .BoolBitAnd else .Int .BitAnd)
      | .BitOr => some (if isBool then .BoolBitOr else .Int .BitOr)
      | .BitXor => some (if isBool then .BoolXor else .Int .BitXor)
      | .Eq => some (.Rel .Eq)
      | .Ne => some (.Rel .Ne)
      | .Lt => some (.Rel .Lt)
      | .Le => some (.Rel .Le)
      | .Gt => some (.Rel .Gt)
      | .Ge => some (.Rel .Ge)
      | .Cmp => some (.Rel .Cmp)
      | _ => none
    match expectedOp? with
    | none => false
    | some pop =>
      let unwrapPat (opnd : Operand) (rawTy : Ty) (e : PolyValueExpr) : Bool :=
        match rawTy with
        | .Pattern _ _ =>
          match e with
          | .UnOp (.Cast (.Transmute uty)) inner =>
            tyMatchesPolyTyId krate bundle fuel (cUnwrapPatternTy rawTy) uty &&
            operandMatchesPolyH krate bundle fuel hoistEnv opnd inner
          | _ => false
        | _ => operandMatchesPolyH krate bundle fuel hoistEnv opnd e
      let matchBinExpr : PolyValueExpr → Bool
        | .BinOp bop l r =>
          bop == pop &&
          match lty with
          | .Scalar .Char =>
            match pop with
            | .Rel _ =>
              match l, r with
              | .UnOp (.Cast (.Transmute u1)) l0, .UnOp (.Cast (.Transmute u2)) r0 =>
                cIsU32PolyTy bundle u1 && cIsU32PolyTy bundle u2 &&
                unwrapPat lhs ltyRaw l0 && unwrapPat rhs rtyRaw r0
              | _, _ => false
            | _ => unwrapPat lhs ltyRaw l && unwrapPat rhs rtyRaw r
          | _ => unwrapPat lhs ltyRaw l && unwrapPat rhs rtyRaw r
        | _ => false
      match pop, destTy with
      | .Rel .Cmp, .Scalar (.Integer _) => matchBinExpr pv
      | .Rel .Cmp, _ =>
        match pv with
        | .UnOp (.Cast (.Transmute ordTy)) binExpr =>
          tyMatchesPolyTyId krate bundle fuel destTy ordTy && matchBinExpr binExpr
        | _ => false
      | _, _ => matchBinExpr pv
  | .NullaryOp nop ty =>
    match nop, pv with
    | .SizeOf, .SizeOf tid => tyMatchesPolyTyId krate bundle fuel ty tid
    | .AlignOf, .AlignOf tid => tyMatchesPolyTyId krate bundle fuel ty tid
    | .UbChecks, .Constant (.Bool b) bId =>
      b == krate.runtimeChecks.ubChecks && bundle.polyTypes[bId]? == some .Bool
    | .OverflowChecks, .Constant (.Bool b) bId =>
      b == krate.runtimeChecks.overflowChecks && bundle.polyTypes[bId]? == some .Bool
    | .ContractChecks, .Constant (.Bool b) bId =>
      b == krate.runtimeChecks.contractChecks && bundle.polyTypes[bId]? == some .Bool
    | _, _ => false
  | .Len place _ sizeOpt =>
    match sizeOpt, pv with
    | some c, .Constant pc usizeId =>
      cIsUsizePolyTy bundle usizeId && constMatchesPolyConst krate bundle fuel c pc
    | none, .UnOp .GetMetadata (.AddrOf p ptrTy) =>
      placeMatchesPolyH krate bundle fuel hoistEnv place p &&
      match bundle.polyTypes[ptrTy]? with
      | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle fuel place.ty pt
      | _ => false
    | _, _ => false
  | .Repeat val _ count =>
    match count.kind with
    | .Integer iv =>
      match pv with
      | .Tuple elems tyId =>
        iv.value ≥ 0 &&
        tyMatchesPolyTyId krate bundle fuel destTy tyId &&
        elems.length == iv.value.toNat &&
        elems.all fun e => operandMatchesPolyH krate bundle fuel hoistEnv val e
      | _ => false
    | _ =>
      match pv with
      | .Repeat v cnt tyId =>
        tyMatchesPolyTyId krate bundle fuel destTy tyId &&
        operandMatchesPolyH krate bundle fuel hoistEnv val v &&
        constMatchesPolyConst krate bundle fuel count cnt
      | _ => false
  | .ShallowInitBox op _ =>
    match pv with
    | .UnOp (.Cast (.Transmute tyId)) v =>
      tyMatchesPolyTyId krate bundle fuel destTy tyId &&
      operandMatchesPolyH krate bundle fuel hoistEnv op v
    | _ => false
  | .Unsupported _ => false

/-- Kernel-reducible matcher verifying LLBC `Rvalue` lowers to `PolyValueExpr`. -/
def rvalueMatchesPoly (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (rval : Rvalue) (destTy : Ty) (pv : PolyValueExpr) : Bool :=
  rvalueMatchesPolyH krate bundle fuel [] rval destTy pv

/-! ## Section 3: Concrete `DecLoweringOracle` & Soundness Wrapper -/

def isStorageDeadListOf (allowed : List Nat) : List PolyStatement → Bool
  | [] => true
  | .StorageDead l :: rest => allowed.contains l && isStorageDeadListOf allowed rest
  | _ => false

def cAllLiveFreed (avail : List (Nat × HoistOrigin)) (deads : List PolyStatement) : Bool :=
  avail.all fun (t, _) => deads.any fun st => match st with | .StorageDead l => l == t | _ => false

def cCheckRetagValidate (krate : Crate) (destTy : Ty) (d : PolyPlaceExpr)
    (withRetag : Bool) : List PolyStatement → Bool
  | [] => !(withRetag && !cTyDefinitelyNoRetag krate destTy 12)
  | [.Validate p false] =>
    withRetag && !cTyDefinitelyNoRetag krate destTy 12 && polyPlaceEqb p d
  | _ => false

def cCheckRetagTail (krate : Crate) (destTy : Ty) (d : PolyPlaceExpr)
    (withRetag : Bool) (avail : List (Nat × HoistOrigin)) (ss : List PolyStatement)
    (requireAllFreed : Bool := true) : Bool :=
  let allowedDeads := cHoistEnvLocals avail
  let checkDeads (deads : List PolyStatement) : Bool :=
    isStorageDeadListOf allowedDeads deads &&
    (!requireAllFreed || cAllLiveFreed avail deads)
  if withRetag && !cTyDefinitelyNoRetag krate destTy 12 then
    match ss with
    | .Validate p false :: deads =>
      polyPlaceEqb p d && checkDeads deads
    | _ => false
  else
    checkDeads ss

def cConsumeExactDeads : List Nat → List PolyStatement → Option (List PolyStatement)
  | [], ss => some ss
  | t :: ts, .StorageDead t' :: rest =>
    if t == t' then cConsumeExactDeads ts rest else none
  | _, _ => none

def cConsumeBoxExtraOps (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (hoistEnv : List (Nat × HoistOrigin)) (minSynthLocal : Nat) (seenTmps : List Nat)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    List Operand → List PolyStatement → List Nat → Option (List Nat × List PolyStatement)
  | [], ss, acc => some (acc, ss)
  | exOp :: restOps, .StorageLive exTmp :: .Assign (.Local exTmp') exVal :: restStmts, acc =>
    if exTmp ≥ minSynthLocal && exTmp == exTmp' &&
       !acc.contains exTmp && !cHoistEnvHas hoistEnv exTmp && !seenTmps.contains exTmp &&
       cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? exTmp (cOperandTy exOp) &&
       operandMatchesPolyH krate bundle fuel hoistEnv exOp exVal then
      cConsumeBoxExtraOps krate bundle fuel hoistEnv minSynthLocal seenTmps pfLocals?
        restOps restStmts (acc ++ [exTmp])
    else none
  | _, _, _ => none

/-- Match the Box aggregate lowering sequence (`Lower.lean:3614-3645`):
    `[StorageLive ptrTmp, Assign (.Local ptrTmp) ptrVal, ..., Assign d (Transmute (Load ptrTmp)),
      StorageDead ptrTmp, ..., (Validate d false)?, (StorageDead hoisted)*]`. -/
def cCheckBoxAggregateStmts (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (hoistEnv : List (Nat × HoistOrigin)) (dest : Place) (ops : List Operand)
    (ss : List PolyStatement) (minSynthLocal : Nat := 0) (seenTmps : List Nat := [])
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  if !cIsLoweredBoxTy krate dest.ty then false
  else match ops, ss with
    | ptrOp :: extraOps, .StorageLive ptrTmp :: .Assign (.Local ptrTmp') ptrVal :: rest1 =>
      if ptrTmp < minSynthLocal || ptrTmp != ptrTmp' ||
         cHoistEnvHas hoistEnv ptrTmp || seenTmps.contains ptrTmp ||
         !cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? ptrTmp (cOperandTy ptrOp) ||
         !operandMatchesPolyH krate bundle fuel hoistEnv ptrOp ptrVal then
        false
      else
        match cConsumeBoxExtraOps krate bundle fuel hoistEnv minSynthLocal seenTmps pfLocals?
            extraOps rest1 [ptrTmp] with
        | none => false
        | some (boxTmps, .Assign d (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp''))) :: rest2) =>
          ptrTmp'' == ptrTmp &&
          placeMatchesPolyH krate bundle fuel hoistEnv dest d &&
          tyMatchesPolyTyId krate bundle fuel dest.ty destTyId &&
          match cConsumeExactDeads boxTmps rest2 with
          | none => false
          | some rest3 => cCheckRetagTail krate dest.ty d true hoistEnv rest3
        | some (_, _) => false
    | _, _ => false

/-- Check an atomic `LLBC.Statement` against a lowered `List PolyStatement` in the same block. -/
def concreteStmtLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (argCount : Nat) (s : LLBCStmt) (ss : List PolyStatement)
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  match s with
  | .Nop => ss.isEmpty
  | .StorageLive loc =>
    if loc == 0 || loc ≤ argCount then ss.isEmpty
    else polyStmtListEqb ss [.StorageLive loc]
  | .StorageDead loc =>
    if loc == 0 || loc ≤ argCount then ss.isEmpty
    else polyStmtListEqb ss [.StorageDead loc]
  | .PlaceMention place =>
    match ss with
    | [.PlaceMention pp] => placeMatchesPoly krate bundle fuel place pp
    | _ => false
  | .SetDiscriminant dest vid =>
    match dest.ty, ss with
    | .Adt ref, [.SetDiscriminant pp adtId pvid] =>
      adtId == ref.id && vid == pvid && placeMatchesPoly krate bundle fuel dest pp
    | _, _ => false
  | .Assign dest rval =>
    let isBoxAgg := match rval with
      | .Aggregate (.Adt _ none none) _ => cIsLoweredBoxTy krate dest.ty
      | _ => false
    if isBoxAgg then
      match rval with
      | .Aggregate (.Adt _ none none) ops =>
        cCheckBoxAggregateStmts krate bundle fuel [] dest ops ss minSynthLocal [] pfLocals?
      | _ => false
    else
      match ss with
      | .Assign d r :: rest =>
        let doRetag := cRvalueNeedsRetag rval
        placeMatchesPoly krate bundle fuel dest d &&
        rvalueMatchesPoly krate bundle fuel rval dest.ty r &&
        cCheckRetagValidate krate dest.ty d doRetag rest
      | _ => false
  | _ => false

mutual
  def cPolyPlaceLocalsUsed : PolyPlaceExpr → List Nat
    | .Local id => [id]
    | .Global _ _ _ => []
    | .Deref v _ => cPolyExprLocalsUsed v
    | .Field b _ => cPolyPlaceLocalsUsed b
    | .Index b i => cPolyPlaceLocalsUsed b ++ cPolyExprLocalsUsed i
    | .Downcast b _ _ => cPolyPlaceLocalsUsed b

  def cPolyExprLocalsUsed : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .Tuple es _ => cPolyExprListLocalsUsed es
    | .Repeat v _ _ => cPolyExprLocalsUsed v
    | .Union _ e _ => cPolyExprLocalsUsed e
    | .Variant _ _ d _ => cPolyExprLocalsUsed d
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => cPolyPlaceLocalsUsed p
    | .UnOp _ e => cPolyExprLocalsUsed e
    | .BinOp _ l r => cPolyExprLocalsUsed l ++ cPolyExprLocalsUsed r

  def cPolyExprListLocalsUsed : List PolyValueExpr → List Nat
    | [] => []
    | e :: rest => cPolyExprLocalsUsed e ++ cPolyExprListLocalsUsed rest
end

def cPolyStmtExprLocalsUsed : PolyStatement → List Nat
  | .Assign d r => cPolyPlaceLocalsUsed d ++ cPolyExprLocalsUsed r
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
    cPolyPlaceLocalsUsed p
  | .StorageLive _ | .StorageDead _ => []

def cPolyArgLocalsUsed : PolyArgumentExpr → List Nat
  | .ByValue v => cPolyExprLocalsUsed v
  | .InPlace p => cPolyPlaceLocalsUsed p

structure HoistState where
  avail : List (Nat × HoistOrigin)
  seen : List Nat
  deps : List (Nat × List Nat)

def HoistState.empty : HoistState :=
  { avail := [], seen := [], deps := [] }

def cReachableDeps (roots : List Nat) (deps : List (Nat × List Nat)) : List Nat :=
  let rec go (fuel : Nat) (visited : List Nat) (queue : List Nat) : List Nat :=
    match fuel, queue with
    | 0, _ => visited
    | _, [] => visited
    | fuel' + 1, q :: qs =>
      let ds := (deps.find? (·.1 == q)).map Prod.snd |>.getD []
      let (visited', added) := ds.foldl (fun (vis, acc) d =>
        if vis.contains d then (vis, acc) else (d :: vis, acc ++ [d])) (visited, [])
      go fuel' visited' (qs ++ added)
  go (deps.length + roots.length + 1) roots roots

def cHoistStateUsedOk (st : HoistState) (usedPolyLocals : List Nat) : Bool :=
  let live := cHoistEnvLocals st.avail
  let allLiveUsed := live.all fun t => usedPolyLocals.contains t
  let reachable := cReachableDeps live st.deps
  let allSeenReachable := st.seen.all fun t => reachable.contains t
  allLiveUsed && allSeenReachable

def cPureHoistPrepConstOk (bundle : PolyBundle) (pc : PolyConst) (tyId : PolyTyId) : Bool :=
  match bundle.polyTypes[tyId]?, pc with
  | some .Bool, .Bool _ => true
  | some (.Int it), .Int _ it' => it == it'
  | some (.RawPtr _), .PtrNoProvenance _ => true
  | some (.VTablePtr tid), .VTablePtr _ tid' _ _ _ => tid == tid'
  | some (.VTablePtr tid), .TraitVTablePtr _ tid' => tid == tid'
  | some .FnPtr, .FnPtr _ _ _ _ | some .FnPtr, .TraitFnPtr _ _ _ _ _ _ => true
  | some (.Int _), .SizeOf _ | some (.Int _), .AlignOf _
  | some (.Int _), .OffsetOf _ _ _ | some (.Int _), .TypeId _ => true
  | some defn, .Var _ _ | some defn, .GlobalRef _ _ _ | some defn, .TraitConst _ _ =>
    match defn with
    | .Never | .Unsupported _ | .Pattern _ (some _) => false
    | _ => true
  | _, _ => false

mutual
  def cPureHoistPrepSubexpr (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (avail : List (Nat × HoistOrigin)) : Nat → PolyValueExpr → Option (List Nat)
    | 0, _ => none
    | recFuel + 1, pv =>
      match pv with
      | .Constant pc tyId =>
        if cPureHoistPrepConstOk bundle pc tyId then some [] else none
      | .Load (.Local l) =>
        if cHoistEnvHas avail l then some [l] else none
      | .Load (.Deref (.Load (.Local tmpPtr)) ptId) =>
        match cLookupHoistEnv avail tmpPtr with
        | some (.staticPtr gid) =>
          match cGetGlobalDecl? krate gid with
          | some gd =>
            if gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome &&
               tyMatchesPolyTyId krate bundle fuel gd.ty ptId then
              some [tmpPtr]
            else none
          | none => none
        | _ => none
      | .AddrOf (.Deref (.Load (.Local tmpPtr)) ptId) refTyId =>
        match cLookupHoistEnv avail tmpPtr with
        | some (.staticPtr gid) =>
          let gdOk := match cGetGlobalDecl? krate gid with
            | some gd =>
              gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome &&
              tyMatchesPolyTyId krate bundle fuel gd.ty ptId
            | none => false
          let refOk := match bundle.polyTypes[refTyId]? with
            | some (.Ref _ p) | some (.RawPtr p) => p == ptId
            | some (.VTablePtr _) => true
            | _ => false
          if gdOk && refOk then some [tmpPtr] else none
        | _ => none
      | .Tuple es cTy =>
        if (bundle.polyTypes[cTy]?).isSome then
          cPureHoistPrepSubexprList krate bundle fuel avail recFuel es
        else none
      | .Repeat v _ cTy =>
        let tyOk := match bundle.polyTypes[cTy]? with
          | some (.Array _ _) => true
          | _ => false
        if tyOk then cPureHoistPrepSubexpr krate bundle fuel avail recFuel v else none
      | .Variant _ _ (.Tuple vals cTy) cTy' =>
        let tyOk := cTy == cTy' && match bundle.polyTypes[cTy]? with
          | some (.Adt _ _ _ _) => true
          | _ => false
        if tyOk then cPureHoistPrepSubexprList krate bundle fuel avail recFuel vals else none
      | .UnOp (.Cast (.Transmute cTy)) inner =>
        match bundle.polyTypes[cTy]? with
        | some .Char =>
          match inner with
          | .Constant (.Int v it) u32Id =>
            if cIsU32PolyTy bundle u32Id && it == cU32IntTy &&
               0 ≤ v && v ≤ 0x10FFFF && !(0xD800 ≤ v && v ≤ 0xDFFF) then
              some []
            else none
          | _ => none
        | some (.Pattern _ (some .PatternedPtrNonNull))
        | some (.Box _ _)
        | some (.DynMetadata _) =>
          match inner with
          | .Constant (.PtrNoProvenance a) pTy =>
            let pOk := match bundle.polyTypes[pTy]? with
              | some (.RawPtr _) | some (.Pattern _ _) => true
              | _ => false
            if a != 0 && pOk then some [] else none
          | .Constant (.VTablePtr _ tid _ _ _) vTy
          | .Constant (.TraitVTablePtr _ tid) vTy =>
            match bundle.polyTypes[cTy]?, bundle.polyTypes[vTy]? with
            | some (.DynMetadata _), some (.VTablePtr tid') =>
              if tid == tid' then some [] else none
            | _, _ => none
          | .Load (.Local _) | .AddrOf (.Deref (.Load (.Local _)) _) _ | .UnOp (.Cast (.Transmute _)) _ =>
            match cPureHoistPrepSubexpr krate bundle fuel avail recFuel inner with
            | some deps => if deps.isEmpty then none else some deps
            | none => none
          | _ => none
        | _ => none
      | _ => none

  def cPureHoistPrepSubexprList (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
      (avail : List (Nat × HoistOrigin)) (recFuel : Nat) :
      List PolyValueExpr → Option (List Nat)
    | [] => some []
    | e :: rest =>
      match cPureHoistPrepSubexpr krate bundle fuel avail recFuel e,
            cPureHoistPrepSubexprList krate bundle fuel avail recFuel rest with
      | some d1, some d2 => some (d1 ++ d2)
      | _, _ => none
end

def cClassifyHoistPrepAssign (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (avail : List (Nat × HoistOrigin)) (rhs : PolyValueExpr) :
    Option (HoistOrigin × List Nat × PolyTyId) :=
  if avail.isEmpty then none
  else match rhs with
  | .AddrOf (.Deref (.Load (.Local tmpPtr)) ptId) refTyId =>
    match cLookupHoistEnv avail tmpPtr with
    | some (.staticPtr gid) =>
      let gdOk := match cGetGlobalDecl? krate gid with
        | some gd =>
          gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome &&
          tyMatchesPolyTyId krate bundle fuel gd.ty ptId
        | none => false
      let refOk := match bundle.polyTypes[refTyId]? with
        | some (.Ref _ p) | some (.RawPtr p) => p == ptId
        | some (.VTablePtr _) => true
        | _ => false
      if gdOk && refOk then some (.refGlobal gid refTyId, [tmpPtr], refTyId) else none
    | _ => none
  | .Tuple elems cTy =>
    let tyOk := match bundle.polyTypes[cTy]? with
      | some (.Array _ _) | some (.Adt _ _ _ _) => true
      | _ => false
    if tyOk then
      match cPureHoistPrepSubexprList krate bundle fuel avail (fuel + 16) elems with
      | some deps => if deps.isEmpty then none else some (.compound rhs avail, deps, cTy)
      | none => none
    else none
  | .Repeat v _ cTy =>
    let tyOk := match bundle.polyTypes[cTy]? with
      | some (.Array _ _) => true
      | _ => false
    if tyOk then
      match cPureHoistPrepSubexpr krate bundle fuel avail (fuel + 16) v with
      | some deps => if deps.isEmpty then none else some (.compound rhs avail, deps, cTy)
      | none => none
    else none
  | .Variant _ _ (.Tuple vals cTy) cTy' =>
    let tyOk := cTy == cTy' && match bundle.polyTypes[cTy]? with
      | some (.Adt _ _ _ _) => true
      | _ => false
    if tyOk then
      match cPureHoistPrepSubexprList krate bundle fuel avail (fuel + 16) vals with
      | some deps => if deps.isEmpty then none else some (.compound rhs avail, deps, cTy)
      | none => none
    else none
  | .UnOp (.Cast (.Transmute cTy)) _ =>
    match cPureHoistPrepSubexpr krate bundle fuel avail (fuel + 16) rhs with
    | some deps => if deps.isEmpty then none else some (.compound rhs avail, deps, cTy)
    | none => none
  | _ => none

def cIsValidHoistStepCalleeCc (krate : Crate) (bundle : PolyBundle)
    (callee : PolyCallee) (cc : CallingConvention) : Bool :=
  match callee with
  | .Fun fr =>
    let isStaticInit := krate.globalDecls.toList.any fun gOpt =>
      match gOpt with | some g => g.isStatic && g.initFun? == some fr.funId | none => false
    let inGlobals := krate.globalDecls.toList.any fun gOpt =>
      match gOpt with | some g => !g.isStatic && g.initFun? == some fr.funId | none => false
    let inFunDecls := !isStaticInit && match cGetFunDecl? krate fr.funId with
      | some f => (f.isGlobalInitializer || f.itemMeta.isPromotedConst) && f.signature.inputs.isEmpty
      | none => false
    let inBundle := !isStaticInit && bundle.functions.toList.any fun pf =>
      pf.id == fr.funId && pf.constInitKind == .ConstOrPromoted && pf.args.isEmpty
    let ccOk := match cGetFunDecl? krate fr.funId with
      | some f => f.signature.inputs.isEmpty && abiMatchesCc f.signature.abi cc
      | none => match bundle.functions.find? (·.id == fr.funId) with
        | some pf => pf.args.isEmpty && pf.callingConvention == cc
        | none => cc == .Rust
    (inGlobals || inFunDecls || inBundle) && ccOk
  | .TraitConstInit trId cid =>
    cc == .Rust &&
    match bundle.traitRefs[trId]? with
    | none | some (.Unsupported _) => false
    | some (.TraitImpl implId _ _ _ _) =>
      (match cGetTraitImpl? krate implId with
       | some timpl => timpl.consts.any (·.1 == cid)
       | none => true) &&
      (match bundle.traitImpls.find? (·.id == implId) with
       | some pimpl => pimpl.consts.any (·.1 == cid)
       | none => true)
    | some _ => true
  | .StaticInitAddr gid =>
    cc == .Rust &&
    match cGetGlobalDecl? krate gid with
    | some gd => gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome
    | none => false
  | .Trait _ _ _ _ _ _ => false

def cStepHoistPrepAux (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (minSynthLocal : Nat) (st : HoistState) (pending : List Nat)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    List PolyStatement → Option HoistState
  | [] => if pending.isEmpty then some st else none
  | stmt :: rest =>
    match stmt with
    | .StorageLive l =>
      if l ≥ minSynthLocal && !cHoistEnvHas st.avail l &&
         !pending.contains l && !st.seen.contains l then
        cStepHoistPrepAux krate bundle fuel minSynthLocal
          { st with seen := l :: st.seen } (l :: pending) pfLocals? rest
      else none
    | .Assign (.Local l) rhs =>
      if pending.contains l then
        match cClassifyHoistPrepAssign krate bundle fuel st.avail rhs with
        | some (orig, directDeps, expectedTyId) =>
          if cCheckSynthLocalCompat bundle fuel pfLocals? l expectedTyId then
            cStepHoistPrepAux krate bundle fuel minSynthLocal
              { avail := (l, orig) :: st.avail
                seen := st.seen
                deps := (l, directDeps) :: st.deps }
              (pending.erase l) pfLocals? rest
          else none
        | none => none
      else none
    | .StorageDead d =>
      if cHoistEnvHas st.avail d && !pending.contains d then
        cStepHoistPrepAux krate bundle fuel minSynthLocal
          { st with avail := cHoistEnvErase st.avail d } pending pfLocals? rest
      else none
    | _ => none

def cStepHoistPrepCore (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (minSynthLocal : Nat) (st : HoistState) (stmts : List PolyStatement)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    Option HoistState :=
  if st.avail.isEmpty then
    if stmts.isEmpty then some st else none
  else
    cStepHoistPrepAux krate bundle fuel minSynthLocal st [] pfLocals? stmts

def cStepHoistPrep (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (avail : List (Nat × HoistOrigin)) (stmts : List PolyStatement)
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    Option (List (Nat × HoistOrigin)) :=
  (cStepHoistPrepCore krate bundle fuel minSynthLocal
    { avail, seen := avail.map Prod.fst, deps := [] } stmts pfLocals?).map (·.avail)

def cSplitLastStorageLive? (stmts : List PolyStatement) :
    Option (List PolyStatement × Nat) :=
  match stmts.reverse with
  | .StorageLive tmp :: revPrep => some (revPrep.reverse, tmp)
  | _ => none

def cCheckHoistStepsAux (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (minSynthLocal : Nat) (st : HoistState)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    List (List PolyStatement × PolyTerminator) → Option HoistState
  | [] => some st
  | (stmts, term) :: rest =>
    match term with
    | .Call callee cc [] (.Local tmp) (some _) none =>
      if !cIsValidHoistStepCalleeCc krate bundle callee cc then none
      else match cSplitLastStorageLive? stmts with
        | none => none
        | some (prep, tmp') =>
          if tmp' != tmp then none
          else match cStepHoistPrepCore krate bundle fuel minSynthLocal st prep pfLocals? with
            | none => none
            | some st' =>
              if tmp < minSynthLocal || cHoistEnvHas st'.avail tmp || st'.seen.contains tmp then none
              else
                let tmpTyId? : Option (Option PolyTyId) := match pfLocals? with
                  | none => some none
                  | some pfLocals =>
                    match cLookupPfLocalTy? pfLocals tmp with
                    | none => none
                    | some tyId =>
                      let staticOk : Bool := match callee with
                        | .StaticInitAddr gid =>
                          match bundle.polyTypes[tyId]? with
                          | some (.RawPtr ptId) =>
                            (match cGetGlobalDecl? krate gid with
                             | some gdLlbc => tyMatchesPolyTyId krate bundle fuel gdLlbc.ty ptId
                             | none => false) &&
                            (match bundle.globals.find? (·.id == gid) with
                             | some gd => cPolyTyIdCompat bundle fuel ptId gd.ty
                             | none => true)
                          | _ => false
                        | _ => true
                      if staticOk then some (some tyId) else none
                match tmpTyId? with
                | none => none
                | some tyId? =>
                  let origin : HoistOrigin := match callee with
                    | .StaticInitAddr gid => .staticPtr gid
                    | _ => .initCall callee cc tyId?
                  cCheckHoistStepsAux krate bundle fuel minSynthLocal
                    { avail := (tmp, origin) :: st'.avail
                      seen := tmp :: st'.seen
                      deps := (tmp, []) :: st'.deps }
                    pfLocals? rest
    | _ => none

def cCheckHoistStepsCore (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (steps : List (List PolyStatement × PolyTerminator)) (minSynthLocal : Nat := 0)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    Option HoistState :=
  cCheckHoistStepsAux krate bundle fuel minSynthLocal HoistState.empty pfLocals? steps

def cCheckHoistSteps (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (steps : List (List PolyStatement × PolyTerminator)) (minSynthLocal : Nat := 0)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    Option (List (Nat × HoistOrigin)) :=
  (cCheckHoistStepsCore krate bundle fuel steps minSynthLocal pfLocals?).map (·.avail)

def cSplitHoistPrepForAssignAux (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (minSynthLocal : Nat) (isBoxAgg : Bool) (st : HoistState) (pending : List Nat)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    List PolyStatement → HoistState × List PolyStatement
  | [] => (st, [])
  | stmt :: rest =>
    match stmt with
    | .StorageLive l =>
      if l ≥ minSynthLocal && !cHoistEnvHas st.avail l &&
         !pending.contains l && !st.seen.contains l then
        match rest with
        | .Assign (.Local l') rhs :: rest2 =>
          let rhsTyOk := match cClassifyHoistPrepAssign krate bundle fuel st.avail rhs with
            | some (_, _, expectedTyId) => cCheckSynthLocalCompat bundle fuel pfLocals? l expectedTyId
            | none => false
          if l == l' && rhsTyOk &&
             !(match rest2.head? with | some (.Deinit _) => true | _ => false) &&
             (!isBoxAgg || !rest2.any (fun s => match s with
               | .Assign _ (.UnOp (.Cast (.Transmute _)) (.Load (.Local p))) => p == l
               | _ => false)) then
            cSplitHoistPrepForAssignAux krate bundle fuel minSynthLocal isBoxAgg
              { st with seen := l :: st.seen } (l :: pending) pfLocals? rest
          else (st, stmt :: rest)
        | _ => (st, stmt :: rest)
      else (st, stmt :: rest)
    | .Assign (.Local l) rhs =>
      if pending.contains l then
        match cClassifyHoistPrepAssign krate bundle fuel st.avail rhs with
        | some (orig, directDeps, expectedTyId) =>
          if cCheckSynthLocalCompat bundle fuel pfLocals? l expectedTyId then
            cSplitHoistPrepForAssignAux krate bundle fuel minSynthLocal isBoxAgg
              { avail := (l, orig) :: st.avail
                seen := st.seen
                deps := (l, directDeps) :: st.deps }
              (pending.erase l) pfLocals? rest
          else (st, stmt :: rest)
        | none => (st, stmt :: rest)
      else (st, stmt :: rest)
    | .StorageDead d =>
      if pending.isEmpty && cHoistEnvHas st.avail d then
        cSplitHoistPrepForAssignAux krate bundle fuel minSynthLocal isBoxAgg
          { st with avail := cHoistEnvErase st.avail d } pending pfLocals? rest
      else (st, stmt :: rest)
    | _ => (st, stmt :: rest)

def cSplitHoistPrepForAssignCore (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (minSynthLocal : Nat) (st : HoistState) (stmts : List PolyStatement)
    (isBoxAgg : Bool := false) (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    HoistState × List PolyStatement :=
  if st.avail.isEmpty then (st, stmts)
  else cSplitHoistPrepForAssignAux krate bundle fuel minSynthLocal isBoxAgg st [] pfLocals? stmts

def cSplitHoistPrepForAssign (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (avail : List (Nat × HoistOrigin)) (stmts : List PolyStatement)
    (minSynthLocal : Nat := 0) (isBoxAgg : Bool := false)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    List (Nat × HoistOrigin) × List PolyStatement :=
  let (st', rest) := cSplitHoistPrepForAssignCore krate bundle fuel minSynthLocal
    { avail, seen := avail.map Prod.fst, deps := [] } stmts isBoxAgg pfLocals?
  (st'.avail, rest)

def cSplitLast? {α : Type} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: xs =>
    match cSplitLast? xs with
    | some (init, last) => some (x :: init, last)
    | none => none

def cNextSuperTraitId? (krate : Crate) (traitId : TraitDeclId) (slotIdx : Nat) :
    Option TraitDeclId :=
  (cGetTraitDecl? krate traitId).bind fun tr =>
    (tr.superTraitSlots.find? (·.1 == slotIdx)).map (·.2.2)

def cIsPhantomDataTy (krate : Crate) : Ty → Bool
  | .Adt ref => ((cGetTypeDecl? krate ref.id).map TypeDecl.isPhantomData).getD false
  | _ => false

def cFindDynLeafPathFields? (sGens dGens : GenericArgs)
    (recCall : Ty → Ty → Option (List Nat × TraitDeclId × TraitDeclId))
    (i : Nat) : List FieldDecl → Option (List Nat × TraitDeclId × TraitDeclId)
  | [] => none
  | f :: rest =>
    let sFTy := substTy sGens f.ty
    let dFTy := substTy dGens f.ty
    match recCall sFTy dFTy with
    | some (subPath, srcTid, dstTid) => some (i :: subPath, srcTid, dstTid)
    | none => cFindDynLeafPathFields? sGens dGens recCall (i + 1) rest

/-- Total fuel-bounded counterpart of `MiniRust.LLBC.findDynLeafPath?`. -/
def cFindDynLeafPath? (krate : Crate) (srcTy dstTy : Ty) :
    Nat → Option (List Nat × TraitDeclId × TraitDeclId)
  | 0 => none
  | fuel' + 1 =>
    if cIsLeafPtrTy krate srcTy && cIsLeafPtrTy krate dstTy then
      match cDerefPointeeTy? krate srcTy, cDerefPointeeTy? krate dstTy with
      | some sPt, some dPt =>
        match cPointeeVTableTraitId? krate sPt 16, cPointeeVTableTraitId? krate dPt 16 with
        | some srcTid, some dstTid =>
          if srcTid != dstTid then some ([], srcTid, dstTid) else none
        | _, _ => none
      | _, _ => none
    else match cUnwrapPatternTy srcTy, cUnwrapPatternTy dstTy with
      | .Adt sRef, .Adt dRef =>
        let sKind : Option TypeDeclKind := (cGetTypeDecl? krate sRef.id).map TypeDecl.kind
        let dKind : Option TypeDeclKind := (cGetTypeDecl? krate dRef.id).map TypeDecl.kind
        match sKind, dKind with
        | some (.Alias sInner), _ =>
          cFindDynLeafPath? krate (substTy sRef.generics sInner) dstTy fuel'
        | _, some (.Alias dInner) =>
          cFindDynLeafPath? krate srcTy (substTy dRef.generics dInner) fuel'
        | some (.Struct fs), some (.Struct _) =>
          if sRef.id != dRef.id then none
          else
            cFindDynLeafPathFields? sRef.generics dRef.generics
              (fun s d => cFindDynLeafPath? krate s d fuel') 0 fs
        | _, _ => none
      | _, _ => none

def cFindLeafPtrPlace? (krate : Crate) (curPlace : PolyPlaceExpr)
    (srcTy destTy : Ty) (path : List Nat) : Nat → Option (PolyPlaceExpr × Ty × Ty)
  | 0 => none
  | fuel' + 1 =>
    match path with
    | [] =>
      if cIsLeafPtrTy krate srcTy && cIsLeafPtrTy krate destTy then
        some (curPlace, srcTy, destTy)
      else none
    | fIdx :: rest =>
      if cIsLeafPtrTy krate destTy then
        if cIsLeafPtrTy krate srcTy then some (curPlace, srcTy, destTy) else none
      else match cUnwrapPatternTy srcTy, cUnwrapPatternTy destTy with
        | .Adt sRef, .Adt dRef =>
          let sKind : Option TypeDeclKind := (cGetTypeDecl? krate sRef.id).map TypeDecl.kind
          let dKind : Option TypeDeclKind := (cGetTypeDecl? krate dRef.id).map TypeDecl.kind
          match sKind, dKind with
          | some (.Alias sInner), _ =>
            cFindLeafPtrPlace? krate curPlace (substTy sRef.generics sInner) destTy path fuel'
          | _, some (.Alias dInner) =>
            cFindLeafPtrPlace? krate curPlace srcTy (substTy dRef.generics dInner) path fuel'
          | some (.Struct fs), some (.Struct _) =>
            if sRef.id != dRef.id then none
            else match fs[fIdx]? with
              | some f =>
                cFindLeafPtrPlace? krate (.Field curPlace fIdx)
                  (substTy sRef.generics f.ty) (substTy dRef.generics f.ty) rest fuel'
              | none => none
          | _, _ => none
        | _, _ => none

def cExtractSmartPtrCoercedLeafFields (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (curPlace : PolyPlaceExpr) (sGens dGens : GenericArgs) (fIdx : Nat) (rest : List Nat)
    (recCall : PolyPlaceExpr → Ty → Ty → List Nat → PolyValueExpr → Option PolyValueExpr)
    (i : Nat) (remF : List FieldDecl) (remV : List PolyValueExpr)
    (foundLeaf? : Option PolyValueExpr) : Option PolyValueExpr :=
  match remF, remV with
  | [], [] => foundLeaf?
  | f :: fRest, fv :: vRest =>
    let sFTy := substTy sGens f.ty
    let dFTy := substTy dGens f.ty
    if i == fIdx then
      match recCall (.Field curPlace i) sFTy dFTy rest fv with
      | some leaf =>
        cExtractSmartPtrCoercedLeafFields krate bundle fuel curPlace sGens dGens fIdx rest
          recCall (i + 1) fRest vRest (some leaf)
      | none => none
    else
      let ld := PolyValueExpr.Load (.Field curPlace i)
      let sibOk :=
        if sFTy == dFTy then polyValueEqb fv ld
        else if cIsPhantomDataTy krate sFTy && cIsPhantomDataTy krate dFTy then
          match fv with
          | .UnOp (.Cast (.Transmute dFPId)) ld' =>
            polyValueEqb ld' ld && tyMatchesPolyTyId krate bundle fuel dFTy dFPId
          | _ => false
        else false
      if sibOk then
        cExtractSmartPtrCoercedLeafFields krate bundle fuel curPlace sGens dGens fIdx rest
          recCall (i + 1) fRest vRest foundLeaf?
      else none
  | _, _ => none

def cExtractSmartPtrCoercedLeaf (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (curPlace : PolyPlaceExpr) (srcTy destTy : Ty) (path : List Nat) (val : PolyValueExpr) :
    Nat → Option PolyValueExpr
  | 0 => none
  | recFuel' + 1 =>
    if path.isEmpty || cIsLeafPtrTy krate destTy then
      if cIsLeafPtrTy krate srcTy && cIsLeafPtrTy krate destTy then some val else none
    else match path, cUnwrapPatternTy srcTy, cUnwrapPatternTy destTy with
      | _, .Adt sRef, _ =>
        match cGetTypeDecl? krate sRef.id with
        | some { kind := .Alias sInner, .. } =>
          cExtractSmartPtrCoercedLeaf krate bundle fuel curPlace
            (substTy sRef.generics sInner) destTy path val recFuel'
        | _ =>
          match cUnwrapPatternTy destTy with
          | .Adt dRef =>
            match cGetTypeDecl? krate dRef.id with
            | some { kind := .Alias dInner, .. } =>
              cExtractSmartPtrCoercedLeaf krate bundle fuel curPlace
                srcTy (substTy dRef.generics dInner) path val recFuel'
            | some { kind := .Struct fs, .. } =>
              if sRef.id != dRef.id then none
              else match path, val with
                | fIdx :: rest, .Tuple fieldVals dstPolyId =>
                  if fIdx ≥ fs.length || fieldVals.length != fs.length ||
                     !tyMatchesPolyTyId krate bundle fuel destTy dstPolyId then
                    none
                  else
                    cExtractSmartPtrCoercedLeafFields krate bundle fuel curPlace
                      sRef.generics dRef.generics fIdx rest
                      (fun cp sf df r fv =>
                        cExtractSmartPtrCoercedLeaf krate bundle fuel cp sf df r fv recFuel')
                      0 fs fieldVals none
                | _, _ => none
            | _ => none
          | _ => none
      | _, _, _ => none

def cFindSuperTraitSlotPathLLBC? (krate : Crate) (startTid targetTid : TraitDeclId) :
    Option (List (Nat × TraitDeclId)) :=
  if startTid == targetTid then some []
  else
    let maxSteps := max 64 (krate.traitDecls.size * 8)
    let rec loop (steps : Nat)
        (queue : List (TraitDeclId × List (Nat × TraitDeclId) × List TraitDeclId))
        (found : List (List (Nat × TraitDeclId))) : Option (List (Nat × TraitDeclId)) :=
      match steps, queue with
      | 0, _ =>
        match found with
        | [only] => some only
        | _ => none
      | _, [] =>
        match found with
        | [only] => some only
        | _ => none
      | steps' + 1, (curTid, path, seen) :: rest =>
        let acc0 : List (TraitDeclId × List (Nat × TraitDeclId) × List TraitDeclId) ×
            List (List (Nat × TraitDeclId)) × Bool := (rest, found, false)
        let (nextQ, nextFound, ambig) := match cGetTraitDecl? krate curTid with
          | none => acc0
          | some td =>
            td.superTraitSlots.foldl
              (fun (acc : List (TraitDeclId × List (Nat × TraitDeclId) × List TraitDeclId) ×
                  List (List (Nat × TraitDeclId)) × Bool)
                  (entry : Nat × Nat × TraitDeclId) =>
                let q := acc.1
                let fnd := acc.2.1
                let amb := acc.2.2
                let slotIdx := entry.1
                let supTid := entry.2.2
                if amb then (q, fnd, true)
                else
                  let nextPath := path ++ [(slotIdx, supTid)]
                  if supTid == targetTid then
                    if fnd.contains nextPath then (q, fnd, false)
                    else
                      let fnd' := nextPath :: fnd
                      (q, fnd', fnd'.length >= 2)
                  else if !seen.contains supTid then
                    (q ++ [(supTid, nextPath, supTid :: seen)], fnd, false)
                  else (q, fnd, false))
              acc0
        if ambig then none
        else loop steps' nextQ nextFound
    loop maxSteps [(startTid, [], [startTid])] []

def cUpcastDynLeaf (krate : Crate) (dstTid : TraitDeclId) (path : List Nat)
    (lSrcTy lDstTy : Ty) : Ty :=
  if !path.isEmpty then lDstTy
  else match lSrcTy, lDstTy with
    | .Ref (.DynTrait _ _ scs _) _, .Ref (.DynTrait (some _) assocs _ aargs) rk =>
      .Ref (.DynTrait (some dstTid) assocs (dstTid :: scs) aargs) rk
    | .Adt sBoxRef, .Adt dBoxRef =>
      if cIsLoweredBoxTy krate lSrcTy && cIsLoweredBoxTy krate lDstTy then
        match sBoxRef.generics.types.head?, dBoxRef.generics.types.head? with
        | some (.DynTrait _ _ scs _), some (.DynTrait (some _) assocs _ aargs) =>
          .Adt { dBoxRef with generics := { dBoxRef.generics with
            types := .DynTrait (some dstTid) assocs (dstTid :: scs) aargs :: dBoxRef.generics.types.drop 1 } }
        | _, _ => lDstTy
      else lDstTy
    | _, _ => lDstTy

private def cCheckDirectConstInitSplit (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (dest : Place) (op : Operand) (withRetag : Bool)
    (steps : List (List PolyStatement × PolyTerminator)) (postStmts : List PolyStatement)
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  if (placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome then false
  else match cSplitLast? steps with
    | some (initSteps, (finalPre, .Call callee cc [] d (some _) none)) =>
      match cCheckHoistStepsCore krate bundle fuel initSteps minSynthLocal pfLocals? with
      | none => false
      | some initState =>
        match cStepHoistPrepCore krate bundle fuel minSynthLocal initState finalPre pfLocals? with
        | none => false
        | some availState =>
          cMatchesConstGlobalInitCallee krate bundle fuel op callee cc &&
          placeMatchesPolyH krate bundle fuel availState.avail dest d &&
          cHoistStateUsedOk availState (cPolyPlaceLocalsUsed d) &&
          cCheckRetagTail krate dest.ty d withRetag availState.avail postStmts
    | _ => false

def cIsCallIndirectVTableStep : List PolyStatement × PolyTerminator → Option Nat
  | (_, .CallIndirect (.UnOp (.VTableMethodLookup _) _) .Rust [] (.Local tmp) (some _) none) => some tmp
  | _ => none

private def cCheckVTableSuperTraitSplit (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (dest : Place) (tref : TypeDeclRef) (fieldKey : String) (op : Operand)
    (steps : List (List PolyStatement × PolyTerminator)) (postStmts : List PolyStatement)
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  if !fieldKey.startsWith "SuperTrait:" then false
  else match cGetTypeDecl? krate tref.id with
    | none => false
    | some td =>
      match td.vtableFields.find? (·.1 == fieldKey), td.vtableTraitId with
      | some (_, slotIdx), some startTraitId =>
        match cNextSuperTraitId? krate startTraitId slotIdx, cSplitLast? steps with
        | some nextTraitId, some (hoistSteps, (lastPre, .CallIndirect (.UnOp (.VTableMethodLookup pidx) inner) .Rust [] (.Local tmpLoc) (some _) none)) =>
          slotIdx == pidx &&
          match cCheckHoistStepsCore krate bundle fuel hoistSteps minSynthLocal pfLocals?,
                cSplitLastStorageLive? lastPre with
          | some hoistState, some (prep, tmpLoc') =>
            tmpLoc == tmpLoc' && tmpLoc ≥ minSynthLocal &&
            cCheckSynthLocalDef bundle pfLocals? tmpLoc (· == .VTablePtr nextTraitId) &&
            match cStepHoistPrepCore krate bundle fuel minSynthLocal hoistState prep pfLocals? with
            | none => false
            | some availState =>
              !cHoistEnvHas availState.avail tmpLoc && !availState.seen.contains tmpLoc &&
              let isSrcVtPtr : Bool := match cOperandTy op with
                | .Ref pt _ | .RawPtr pt _ => cVtablePointeeTraitId? krate pt == some startTraitId
                | _ => false
              let innerOk :=
                if isSrcVtPtr then
                  operandMatchesPolyH krate bundle fuel availState.avail op inner
                else
                  match inner with
                  | .UnOp (.Cast (.Transmute srcVtTy)) innerRaw =>
                    bundle.polyTypes[srcVtTy]? == some (.VTablePtr startTraitId) &&
                    operandMatchesPolyH krate bundle fuel availState.avail op innerRaw
                  | _ => false
              let isDstVtPtr : Bool := match dest.ty with
                | .Ref pt _ | .RawPtr pt _ => cVtablePointeeTraitId? krate pt == some nextTraitId
                | _ => false
              innerOk &&
              match postStmts with
              | .Assign d resExpr :: .StorageDead tmpLoc'' :: deads =>
                tmpLoc == tmpLoc'' &&
                placeMatchesPolyH krate bundle fuel availState.avail dest d &&
                (if isDstVtPtr then
                   match resExpr with
                   | .Load (.Local tl) => tl == tmpLoc
                   | _ => false
                 else
                   match resExpr with
                   | .UnOp (.Cast (.Transmute tgt)) (.Load (.Local tl)) =>
                     tl == tmpLoc && tyMatchesPolyTyId krate bundle fuel dest.ty tgt
                   | _ => false) &&
                cHoistStateUsedOk availState (cPolyExprLocalsUsed inner ++ cPolyPlaceLocalsUsed d) &&
                isStorageDeadListOf (cHoistEnvLocals availState.avail) deads &&
                cAllLiveFreed availState.avail deads
              | _ => false
          | _, _ => false
        | _, _ => false
      | _, _ => false

private def cCheckVTableUpcastSplit (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (dest : Place) (up : List Nat) (path : List Nat) (op : Operand)
    (steps : List (List PolyStatement × PolyTerminator)) (postStmts : List PolyStatement)
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  if up.isEmpty then false
  else
    let rec splitHoistVt :
        List (List PolyStatement × PolyTerminator) →
        List (List PolyStatement × PolyTerminator) × List (List PolyStatement × PolyTerminator)
      | [] => ([], [])
      | st :: rest =>
        match cIsCallIndirectVTableStep st with
        | some _ => ([], st :: rest)
        | none =>
          let (hs, vs) := splitHoistVt rest
          (st :: hs, vs)
    let (hoistSteps, vtSteps) := splitHoistVt steps
    let slotsRev := up.reverse
    if vtSteps.length != slotsRev.length then false
    else match cCheckHoistStepsCore krate bundle fuel hoistSteps minSynthLocal pfLocals?, slotsRev, vtSteps with
      | some hoistState, slot0 :: restSlots, (s0, t0) :: restVt =>
        let srcTy := cOperandTy op
        let isDirectLeaf := path.isEmpty || cIsLeafPtrTy krate dest.ty
        let step0Unpacked : Option (HoistState × List Nat × Option PolyPlaceExpr × Option PolyValueExpr × Ty × Ty × (PolyValueExpr → Bool) × Nat) :=
          match cSplitLastStorageLive? s0 with
          | none => none
          | some (pre0, vtTmp0) =>
            if vtTmp0 < minSynthLocal then none
            else if isDirectLeaf then
              if !cIsLeafPtrTy krate srcTy || !cIsLeafPtrTy krate dest.ty then none
              else match cStepHoistPrepCore krate bundle fuel minSynthLocal hoistState pre0 pfLocals? with
                | none => none
                | some availState =>
                  if cHoistEnvHas availState.avail vtTmp0 || availState.seen.contains vtTmp0 then none
                  else some (availState, [], none, none, srcTy, dest.ty,
                    (fun v => operandMatchesPolyH krate bundle fuel availState.avail op v), vtTmp0)
            else
              match pre0.reverse with
              | .Assign (.Local srcTmp') operand :: .StorageLive srcTmp :: revPrep =>
                if srcTmp != srcTmp' || srcTmp < minSynthLocal ||
                   !cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? srcTmp srcTy then none
                else match cStepHoistPrepCore krate bundle fuel minSynthLocal hoistState revPrep.reverse pfLocals? with
                  | none => none
                  | some availState =>
                    if cHoistEnvHas availState.avail srcTmp || availState.seen.contains srcTmp ||
                       cHoistEnvHas availState.avail vtTmp0 || availState.seen.contains vtTmp0 ||
                       srcTmp == vtTmp0 ||
                       !operandMatchesPolyH krate bundle fuel availState.avail op operand then none
                    else match cFindLeafPtrPlace? krate (.Local srcTmp) srcTy dest.ty path 32 with
                      | none => none
                      | some (leafPlace, lSrcTy, lDstTy) =>
                        some (availState, [srcTmp], some (.Local srcTmp), some operand, lSrcTy, lDstTy,
                          (fun v => polyValueEqb v (.Load leafPlace)), vtTmp0)
              | _ => none
        match step0Unpacked with
        | none => false
        | some (availState, extraDeads, srcBasePlace?, srcOperand?, leafSrcTy, leafDstTy, leafValMatch, vtTmp0) =>
          let srcPtrMatches (srcPtrOp : PolyValueExpr) : Bool :=
            if !cNeedsRawPtrWrap krate leafSrcTy then leafValMatch srcPtrOp
            else match cDerefPointeeTy? krate leafSrcTy, srcPtrOp with
              | some sPt, .UnOp (.Cast (.Transmute srcPtrId)) inner =>
                (match bundle.polyTypes[srcPtrId]? with
                 | some (.RawPtr sPtId) => tyMatchesPolyTyId krate bundle fuel sPt sPtId
                 | _ => false) &&
                leafValMatch inner
              | _, _ => false
          match cDerefPointeeTy? krate leafSrcTy, cDerefPointeeTy? krate leafDstTy with
          | some sPt, some dPt =>
            match cPointeeVTableTraitId? krate sPt 16, cPointeeVTableTraitId? krate dPt 16 with
            | some startTraitId, some dstTraitId =>
              match cNextSuperTraitId? krate startTraitId slot0, t0 with
              | some nextTrait0, .CallIndirect (.UnOp (.VTableMethodLookup pidx0) (.UnOp .GetMetadata srcPtrOp0)) .Rust [] (.Local vtTmp0') (some _) none =>
                pidx0 == slot0 && vtTmp0 == vtTmp0' &&
                cCheckSynthLocalDef bundle pfLocals? vtTmp0 (· == .VTablePtr nextTrait0) &&
                srcPtrMatches srcPtrOp0 &&
                let rec walkVt (curTraitId : TraitDeclId) (prevTmp : Nat) (vtAcc : List Nat) :
                    List Nat → List (List PolyStatement × PolyTerminator) → Option (TraitDeclId × Nat × List Nat)
                  | [], [] => some (curTraitId, prevTmp, vtAcc)
                  | sl :: slRest, (si, ti) :: vtRest =>
                    match cNextSuperTraitId? krate curTraitId sl, si, ti with
                    | some nt, [.StorageLive vtTmp],
                      .CallIndirect (.UnOp (.VTableMethodLookup pidx) (.Load (.Local pTmp))) .Rust [] (.Local vtTmp') (some _) none =>
                      if pidx == sl && pTmp == prevTmp && vtTmp == vtTmp' && vtTmp ≥ minSynthLocal &&
                         cCheckSynthLocalDef bundle pfLocals? vtTmp (· == .VTablePtr nt) &&
                         !cHoistEnvHas availState.avail vtTmp && !availState.seen.contains vtTmp &&
                         !extraDeads.contains vtTmp && !vtAcc.contains vtTmp then
                        walkVt nt vtTmp (vtAcc ++ [vtTmp]) slRest vtRest
                      else none
                    | _, _, _ => none
                  | _, _ => none
                match walkVt nextTrait0 vtTmp0 [vtTmp0] restSlots restVt with
                | none => false
                | some (endTraitId, lastVtTmp, vtTmps) =>
                  endTraitId == dstTraitId &&
                  match postStmts with
                  | .Assign d finalVal :: restPost =>
                    placeMatchesPolyH krate bundle fuel availState.avail dest d &&
                    let coercedLeaf? : Option PolyValueExpr := match srcBasePlace? with
                      | none => some finalVal
                      | some baseP => cExtractSmartPtrCoercedLeaf krate bundle fuel baseP srcTy dest.ty path finalVal 32
                    let leafOk := match coercedLeaf? with
                      | none => false
                      | some coercedLeaf =>
                        let matchConstruct (leafDstPolyId : PolyTyId) (thinVal metaVal : PolyValueExpr) : Bool :=
                          tyMatchesPolyTyId krate bundle fuel leafDstTy leafDstPolyId &&
                          (match thinVal with
                           | .UnOp .GetThinPointer thinSrc => srcPtrMatches thinSrc
                           | _ => false) &&
                          (match metaVal with
                           | .Load (.Local tl) => tl == lastVtTmp
                           | _ => false)
                        if !cNeedsRawPtrWrap krate leafDstTy then
                          match coercedLeaf with
                          | .BinOp (.ConstructWidePointer leafDstPolyId false) thinVal metaVal =>
                            matchConstruct leafDstPolyId thinVal metaVal
                          | _ => false
                        else
                          match coercedLeaf with
                          | .UnOp (.Cast (.Transmute leafDstPolyId)) (.BinOp (.ConstructWidePointer dstPtrId false) thinVal metaVal) =>
                            (match bundle.polyTypes[dstPtrId]? with
                             | some (.RawPtr dPtId) => tyMatchesPolyTyId krate bundle fuel dPt dPtId
                             | _ => false) &&
                            matchConstruct leafDstPolyId thinVal metaVal
                          | _ => false
                    let needRetag := !cTyDefinitelyNoRetag krate dest.ty 12
                    let afterVal? : Option (List PolyStatement) :=
                      if needRetag then
                        match restPost with
                        | .Validate d' false :: tl => if polyPlaceEqb d' d then some tl else none
                        | _ => none
                      else some restPost
                    let usedLocals :=
                      (srcOperand?.map cPolyExprLocalsUsed |>.getD []) ++
                      cPolyExprLocalsUsed srcPtrOp0 ++
                      cPolyPlaceLocalsUsed d ++ cPolyExprLocalsUsed finalVal
                    leafOk &&
                    cHoistStateUsedOk availState usedLocals &&
                    match afterVal? with
                    | none => false
                    | some afterVal =>
                      match cConsumeExactDeads (vtTmps ++ extraDeads) afterVal with
                      | none => false
                      | some tailDeads =>
                        isStorageDeadListOf (cHoistEnvLocals availState.avail) tailDeads &&
                        cAllLiveFreed availState.avail tailDeads
                  | _ => false
              | _, _ => false
            | _, _ => false
          | _, _ => false
      | _, _, _ => false

/-- Check a splitting atomic `LLBC.Statement` against `steps` and `postStmts`. -/
def concreteStmtSplitLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (_argCount : Nat) (s : LLBCStmt)
    (steps : List (List PolyStatement × PolyTerminator)) (postStmts : List PolyStatement)
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  match s with
  | .Assign dest (.UnaryOp (.Cast (.Other "PtrExposeProvenance")) op) =>
    match cSplitLast? steps with
    | some (hoistSteps, (preStmts, .Intrinsic .PointerExposeProvenance [arg] ret (some _))) =>
      match cCheckHoistStepsCore krate bundle fuel hoistSteps minSynthLocal pfLocals? with
      | none => false
      | some hoistState =>
        match dest.ty with
        | .Scalar (.Integer (.Unsigned .Usize)) =>
          match cStepHoistPrepCore krate bundle fuel minSynthLocal hoistState preStmts pfLocals? with
          | none => false
          | some availState =>
            operandMatchesPolyH krate bundle fuel availState.avail op arg &&
            placeMatchesPolyH krate bundle fuel availState.avail dest ret &&
            cHoistStateUsedOk availState (cPolyExprLocalsUsed arg ++ cPolyPlaceLocalsUsed ret) &&
            isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts &&
            cAllLiveFreed availState.avail postStmts
        | .Scalar (.Integer dstIt) =>
          match cSplitLastStorageLive? preStmts, ret, postStmts with
          | some (prep, tmpLoc), .Local retTmp,
            .Assign d (.UnOp (.Cast (.IntToInt mt)) (.Load (.Local tmpLoc'))) :: .StorageDead tmpLoc'' :: tail =>
            match cStepHoistPrepCore krate bundle fuel minSynthLocal hoistState prep pfLocals? with
            | none => false
            | some availState =>
              tmpLoc ≥ minSynthLocal &&
              !cHoistEnvHas availState.avail tmpLoc && !availState.seen.contains tmpLoc &&
              retTmp == tmpLoc && tmpLoc == tmpLoc' && tmpLoc == tmpLoc'' &&
              cCheckSynthLocalDef bundle pfLocals? tmpLoc
                (fun | .Int ut => ut == { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } | _ => false) &&
              mt == dstIt.toMini bundle.targetPtrBytes &&
              operandMatchesPolyH krate bundle fuel availState.avail op arg &&
              placeMatchesPolyH krate bundle fuel availState.avail dest d &&
              cHoistStateUsedOk availState (cPolyExprLocalsUsed arg ++ cPolyPlaceLocalsUsed d) &&
              isStorageDeadListOf (cHoistEnvLocals availState.avail) tail &&
              cAllLiveFreed availState.avail tail
          | _, _, _ => false
        | _ => false
    | _ => false
  | .Assign dest (.UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) op) =>
    match cSplitLast? steps with
    | some (hoistSteps, (preStmts, .Intrinsic .PointerWithExposedProvenance [arg] ret (some _))) =>
      match cCheckHoistStepsCore krate bundle fuel hoistSteps minSynthLocal pfLocals? with
      | none => false
      | some hoistState =>
        match cStepHoistPrepCore krate bundle fuel minSynthLocal hoistState preStmts pfLocals? with
        | none => false
        | some availState =>
          placeMatchesPolyH krate bundle fuel availState.avail dest ret &&
          cHoistStateUsedOk availState (cPolyPlaceLocalsUsed ret ++ cPolyExprLocalsUsed arg) &&
          isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts &&
          cAllLiveFreed availState.avail postStmts &&
          (match cOperandTy op with
           | .Scalar (.Integer (.Unsigned .Usize)) =>
             operandMatchesPolyH krate bundle fuel availState.avail op arg
           | .Scalar (.Integer _) =>
             match arg with
             | .UnOp (.Cast (.IntToInt mt)) rawArg =>
               mt == { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } &&
               operandMatchesPolyH krate bundle fuel availState.avail op rawArg
             | _ => false
           | _ => false)
    | _ => false
  | .Assign dest rval =>
    if steps.isEmpty then false
    else
      let directConstOk := match rval with
        | .Use op withRetag =>
          cCheckDirectConstInitSplit krate bundle fuel dest op withRetag steps postStmts minSynthLocal pfLocals?
        | _ => false
      let superTraitOk := match rval with
        | .UnaryOp (.VTableLookup tref fieldKey) op =>
          cCheckVTableSuperTraitSplit krate bundle fuel dest tref fieldKey op steps postStmts minSynthLocal pfLocals?
        | _ => false
      let vtableUpcastOk := match rval with
        | .UnaryOp (.Cast (.Unsize _ (.VTableUpcast up) path)) op =>
          !up.isEmpty &&
          cCheckVTableUpcastSplit krate bundle fuel dest up path op steps postStmts minSynthLocal pfLocals?
        | _ => false
      directConstOk || superTraitOk || vtableUpcastOk ||
      match cCheckHoistStepsCore krate bundle fuel steps minSynthLocal pfLocals? with
      | none => false
      | some hoistState =>
        let isBoxAgg := match rval with
          | .Aggregate (.Adt _ none none) _ => cIsLoweredBoxTy krate dest.ty
          | _ => false
        let (availState, corePost) :=
          cSplitHoistPrepForAssignCore krate bundle fuel minSynthLocal hoistState postStmts isBoxAgg pfLocals?
        let allowLiveHoist := match rval with
          | .Ref _ _ | .RawPtr _ _ => true
          | _ => false
        match rval with
        | .Aggregate (.Adt _ none none) ops =>
          if isBoxAgg then
            cCheckBoxAggregateStmts krate bundle fuel availState.avail dest ops corePost
              minSynthLocal availState.seen pfLocals? &&
            cHoistStateUsedOk availState (corePost.flatMap cPolyStmtExprLocalsUsed)
          else
            match corePost with
            | .Assign d r :: rest =>
              placeMatchesPolyH krate bundle fuel availState.avail dest d &&
              rvalueMatchesPolyH krate bundle fuel availState.avail rval dest.ty r &&
              cHoistStateUsedOk availState (cPolyPlaceLocalsUsed d ++ cPolyExprLocalsUsed r) &&
              cCheckRetagTail krate dest.ty d true availState.avail rest true
            | _ => false
        | _ =>
          match corePost with
          | .Assign d r :: rest =>
            let doRetag := cRvalueNeedsRetag rval
            let tailAvail :=
              if allowLiveHoist then
                let keptLocs := cPolyExprLocalsUsed r
                availState.avail.filter (fun p => !keptLocs.contains p.1)
              else
                availState.avail
            placeMatchesPolyH krate bundle fuel availState.avail dest d &&
            rvalueMatchesPolyH krate bundle fuel availState.avail rval dest.ty r &&
            cHoistStateUsedOk availState (cPolyPlaceLocalsUsed d ++ cPolyExprLocalsUsed r) &&
            cCheckRetagTail krate dest.ty d doRetag tailAvail rest true
          | _ => false
  | _ => false

def cArgMatchesPolyH (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (hoistEnv : List (Nat × HoistOrigin)) (a : Operand) (pa : PolyArgumentExpr) : Bool :=
  match a, pa with
  | .Move p, .InPlace pp =>
    match p.kind with
    | .Projection _ .PtrMetadata => false
    | _ =>
      if (placePackedMinAlignTotal? krate bundle.targetTriple p).isSome ||
         (cPackedSubsliceInfo? krate bundle.targetTriple p).isSome then
        false
      else
        placeMatchesPolyH krate bundle fuel hoistEnv p pp
  | .Move p, .ByValue pv =>
    match p.kind with
    | .Projection _ .PtrMetadata => operandMatchesPolyH krate bundle fuel hoistEnv a pv
    | _ => false
  | _, .ByValue pv => operandMatchesPolyH krate bundle fuel hoistEnv a pv
  | _, _ => false

def cCallArgsMatchPolyH (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (availTmps : List (Nat × HoistOrigin)) (packedArgMap : List (Nat × Nat))
    (upcastTmp? : Option Nat) (cargs : List Operand) (pargs : List PolyArgumentExpr) : Bool :=
  let rec go (idx : Nat) : List Operand → List PolyArgumentExpr → Bool
    | [], [] => true
    | a :: arest, pa :: prest =>
      let argOk :=
        if idx == 0 then
          match upcastTmp? with
          | some upcastTmp =>
            match a with
            | .Move p =>
              match p.kind with
              | .Projection _ .PtrMetadata => polyArgEqb pa (.ByValue (.Load (.Local upcastTmp)))
              | _ => polyArgEqb pa (.InPlace (.Local upcastTmp))
            | _ => polyArgEqb pa (.ByValue (.Load (.Local upcastTmp)))
          | none =>
            match packedArgMap.find? (·.1 == idx) with
            | some (_, argTmp) => polyArgEqb pa (.InPlace (.Local argTmp))
            | none => cArgMatchesPolyH krate bundle fuel availTmps a pa
        else
          match packedArgMap.find? (·.1 == idx) with
          | some (_, argTmp) => polyArgEqb pa (.InPlace (.Local argTmp))
          | none => cArgMatchesPolyH krate bundle fuel availTmps a pa
      argOk && go (idx + 1) arest prest
    | _, _ => false
  go 0 cargs pargs

def cArgMatchesPoly (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (a : Operand) (pa : PolyArgumentExpr) : Bool :=
  cArgMatchesPolyH krate bundle fuel [] a pa

def cCallArgsMatchPoly (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (cargs : List Operand) (pargs : List PolyArgumentExpr) : Bool :=
  cCallArgsMatchPolyH krate bundle fuel [] [] none cargs pargs

/-- Check direct `.Call` terminator signature & arguments against `LLBC.Call` and `LLBC.Place` (no hoist/pre-stmts). -/
def concreteCallLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (c : LLBCCall) (dest : LLBCPlace)
    (callee : PolyCallee) (cc : CallingConvention)
    (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr) : Bool :=
  match c.func with
  | .Regular fp =>
    fnPtrMatchesPolyCallee krate bundle fuel fp callee &&
    cCalleeAbiMatches krate bundle fp cc &&
    cCallArgsMatchPoly krate bundle fuel c.args args &&
    (placePackedMinAlignTotal? krate bundle.targetTriple dest).isNone &&
    placeMatchesPoly krate bundle fuel dest retPlace
  | _ => false

/-- Check indirect `.CallIndirect` terminator signature & arguments against `LLBC.Call` and `LLBC.Place` (no hoist/pre-stmts). -/
def concreteCallIndLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (c : LLBCCall) (dest : LLBCPlace)
    (fnVal : PolyValueExpr) (cc : CallingConvention)
    (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr) : Bool :=
  let fnOk := match c.func with
    | .Move fnPlace =>
      let abiOk := match fnPlace.ty with
        | .FnPtr abi _ => abiMatchesCc abi cc
        | _ => cc == .Rust
      let valOk := match fnVal with
        | .Load pp => placeMatchesPoly krate bundle fuel fnPlace pp
        | _ => false
      let noUpcast := match fnPlace.ty, c.args with
        | .FnPtr _ (some dstRecvTy), arg0 :: _ =>
          (cFindDynLeafPath? krate (cOperandTy arg0) dstRecvTy 16).isNone
        | _, _ => true
      abiOk && valOk && noUpcast
    | .Const fnConst =>
      let abiOk := match fnConst.ty with
        | .FnPtr abi _ => abiMatchesCc abi cc
        | _ => cc == .Rust
      abiOk && operandMatchesPoly krate bundle fuel (.Const fnConst) fnVal
    | .Regular _ => false
  fnOk &&
  cCallArgsMatchPoly krate bundle fuel c.args args &&
  (placePackedMinAlignTotal? krate bundle.targetTriple dest).isNone &&
  placeMatchesPoly krate bundle fuel dest retPlace

def cConsumePackedArgPreStmts (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (hoistEnv : List (Nat × HoistOrigin)) (minSynthLocal : Nat) (seenTmps : List Nat)
    (args : List Operand) (stmts : List PolyStatement)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    Option (Option Nat × List (Nat × Nat) × List PolyStatement) :=
  let triple := bundle.targetTriple
  let usizeInt : IntType := { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }
  let rec go (idx : Nat) (spilledArg0? : Option Nat) (argMap : List (Nat × Nat))
      (cur : List PolyStatement) : List Operand → Option (Option Nat × List (Nat × Nat) × List PolyStatement)
    | [] => some (spilledArg0?, argMap, cur)
    | a :: restArgs =>
      match a with
      | .Move p =>
        match p.kind with
        | .Projection _ .PtrMetadata => go (idx + 1) spilledArg0? argMap cur restArgs
        | _ =>
          match cPackedSubsliceInfo? krate triple p with
          | some (base, fromIdx, count) =>
            match cur with
            | .StorageLive argTmp :: .Assign (.Local argTmp') (.Tuple elemLoads argTyId) :: afterAssign =>
              if argTmp < minSynthLocal || argTmp != argTmp' ||
                 cHoistEnvHas hoistEnv argTmp || seenTmps.contains argTmp ||
                 (argMap.any (·.2 == argTmp)) ||
                 !cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? argTmp p.ty ||
                 !tyMatchesPolyTyId krate bundle fuel p.ty argTyId ||
                 elemLoads.length != count ||
                 !((elemLoads.zipIdx).all fun (e, i) => match e with
                   | .Load (.Index mBase (.Constant (.Int iv uInt) usizeId)) =>
                     iv == Int.ofNat (fromIdx + i) && uInt == usizeInt &&
                     cIsUsizePolyTy bundle usizeId &&
                     placeMatchesPolyH krate bundle fuel hoistEnv base mBase
                   | _ => false) then
                none
              else
                let rec consumeDeinits (remCount i : Nat) : List PolyStatement → Option (List PolyStatement)
                  | ss =>
                    match remCount with
                    | 0 => some ss
                    | rem' + 1 =>
                      match ss with
                      | .Deinit (.Index mBase (.Constant (.Int iv uInt) usizeId)) :: tl =>
                        if iv == Int.ofNat (fromIdx + i) && uInt == usizeInt &&
                           cIsUsizePolyTy bundle usizeId &&
                           placeMatchesPolyH krate bundle fuel hoistEnv base mBase then
                          consumeDeinits rem' (i + 1) tl
                        else none
                      | _ => none
                match consumeDeinits count 0 afterAssign with
                | none => none
                | some afterDeinits =>
                  let sp0 := if idx == 0 then some argTmp else spilledArg0?
                  go (idx + 1) sp0 (argMap ++ [(idx, argTmp)]) afterDeinits restArgs
            | _ => none
          | none =>
            if (placePackedMinAlignTotal? krate triple p).isSome then
              match cur with
              | .StorageLive argTmp :: .Assign (.Local argTmp') (.Load mp) :: .Deinit mp' :: afterDeinit =>
                if argTmp ≥ minSynthLocal && argTmp == argTmp' &&
                   !cHoistEnvHas hoistEnv argTmp && !seenTmps.contains argTmp &&
                   !(argMap.any (·.2 == argTmp)) &&
                   cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? argTmp p.ty &&
                   placeMatchesPolyH krate bundle fuel hoistEnv p mp &&
                   polyPlaceEqb mp mp' then
                  let sp0 := if idx == 0 then some argTmp else spilledArg0?
                  go (idx + 1) sp0 (argMap ++ [(idx, argTmp)]) afterDeinit restArgs
                else none
              | _ => none
            else go (idx + 1) spilledArg0? argMap cur restArgs
      | _ => go (idx + 1) spilledArg0? argMap cur restArgs
  go 0 none [] stmts args

def cSplitCallHoistAndVtSteps :
    List (List PolyStatement × PolyTerminator) →
    List (List PolyStatement × PolyTerminator) × List (List PolyStatement × PolyTerminator)
  | [] => ([], [])
  | st :: rest =>
    match cIsCallIndirectVTableStep st with
    | some _ => ([], st :: rest)
    | none =>
      let (hs, vs) := cSplitCallHoistAndVtSteps rest
      (st :: hs, vs)

def cConsumeUpcastSrcTmp (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (availState : HoistState) (minSynthLocal : Nat) (packedTmps : List Nat)
    (path : List Nat) (arg0 : Operand) (spilledArg0? : Option Nat)
    (afterPacked : List PolyStatement)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) :
    Option (Option Nat × PolyValueExpr × List PolyStatement) :=
  if path.isEmpty then
    -- No `srcTmp` emitted; `leafVal` will be checked directly against `arg0` / `spilledArg0?`.
    some (none, .Tuple [] 0, afterPacked)
  else match afterPacked with
    | .StorageLive srcTmp :: .Assign (.Local srcTmp') srcVal :: rest =>
      if srcTmp ≥ minSynthLocal && srcTmp == srcTmp' &&
         !cHoistEnvHas availState.avail srcTmp && !availState.seen.contains srcTmp &&
         !packedTmps.contains srcTmp &&
         cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? srcTmp (cOperandTy arg0) &&
         (match spilledArg0? with
          | some sp => polyValueEqb srcVal (.Load (.Local sp))
          | none => operandMatchesPolyH krate bundle fuel availState.avail arg0 srcVal) then
        some (some srcTmp, srcVal, rest)
      else none
    | _ => none

structure CallPreInfo where
  availTmps : List (Nat × HoistOrigin)
  hoistSeen : List Nat
  hoistDeps : List (Nat × List Nat)
  packedArgMap : List (Nat × Nat)
  upcastTmp? : Option Nat
  retTmp? : Option Nat
  preDeadTmps : List Nat
  nonPrepPreStmts : List PolyStatement

def cCheckCallPreAndVt (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (c : LLBCCall) (dest : LLBCPlace) (retPlace : PolyPlaceExpr)
    (hoistState : HoistState) (vtSteps : List (List PolyStatement × PolyTerminator))
    (preStmts : List PolyStatement) (minSynthLocal : Nat := 0)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Option CallPreInfo :=
  let triple := bundle.targetTriple
  let destPacked := (placePackedMinAlignTotal? krate triple dest).isSome
  let upcastRecvInfo? : Option (Ty × List Nat × TraitDeclId × TraitDeclId) := match c.func, c.args with
    | .Move { ty := .FnPtr _ (some dstRecvTy), .. }, arg0 :: _ =>
      (cFindDynLeafPath? krate (cOperandTy arg0) dstRecvTy 16).map fun info => (dstRecvTy, info)
    | .Const fnConst@{ ty := .FnPtr _ (some dstRecvTy), .. }, arg0 :: _ =>
      if !cIsHoistableFnConst krate fnConst then none
      else (cFindDynLeafPath? krate (cOperandTy arg0) dstRecvTy 16).map fun info => (dstRecvTy, info)
    | _, _ => none
  let checkDestTail (availSt : HoistState) (usedNonHoist : List Nat) (rest : List PolyStatement) :
      Option (Option Nat) :=
    if destPacked then
      match retPlace with
      | .Local retTmp =>
        if retTmp ≥ minSynthLocal &&
           !cHoistEnvHas availSt.avail retTmp && !availSt.seen.contains retTmp &&
           !usedNonHoist.contains retTmp &&
           cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? retTmp dest.ty &&
           polyStmtListEqb rest [.StorageLive retTmp] then
          some (some retTmp)
        else none
      | _ => none
    else if rest.isEmpty then some none else none
  match upcastRecvInfo? with
  | none =>
    if !vtSteps.isEmpty then none
    else
      let (availState, afterPrep) :=
        cSplitHoistPrepForAssignCore krate bundle fuel minSynthLocal hoistState preStmts false pfLocals?
      match cConsumePackedArgPreStmts krate bundle fuel availState.avail minSynthLocal availState.seen
          c.args afterPrep pfLocals? with
      | none => none
      | some (_, packedArgMap, afterPacked) =>
        let packedTmps := packedArgMap.map Prod.snd
        match checkDestTail availState packedTmps afterPacked with
        | some retTmp? =>
          some {
            availTmps := availState.avail
            hoistSeen := availState.seen
            hoistDeps := availState.deps
            packedArgMap
            upcastTmp? := none
            retTmp?
            preDeadTmps := packedTmps
            nonPrepPreStmts := afterPrep
          }
        | none => none
  | some (dstRecvTy, path, srcTid, dstTid) =>
    match c.args, cFindSuperTraitSlotPathLLBC? krate srcTid dstTid with
    | arg0 :: _, some spath =>
      let arg0Ty := cOperandTy arg0
      let finishUpcast (availState : HoistState) (spilledArg0? : Option Nat)
          (packedArgMap : List (Nat × Nat)) (srcTmp? : Option Nat)
          (_leafSrcTy leafDstTy : Ty) (leafValMatch : PolyValueExpr → Bool)
          (vtTmps : List Nat) (lastVtTmp? : Option Nat) (srcPtrMatches : PolyValueExpr → Bool)
          (nonPrepPreStmts postUpcastStmts : List PolyStatement) : Option CallPreInfo :=
        let packedTmps := packedArgMap.map Prod.snd
        let finalDstTy := if srcTmp?.isSome then dstRecvTy else leafDstTy
        match postUpcastStmts with
        | .StorageLive upcastTmp :: .Assign (.Local upcastTmp') finalVal :: rest1 =>
          if upcastTmp < minSynthLocal || upcastTmp != upcastTmp' ||
             cHoistEnvHas availState.avail upcastTmp || availState.seen.contains upcastTmp ||
             packedTmps.contains upcastTmp || srcTmp? == some upcastTmp ||
             vtTmps.contains upcastTmp ||
             !cCheckSynthLocalMatchesTy krate bundle fuel pfLocals? upcastTmp finalDstTy then none
          else
            let coercedLeaf? : Option PolyValueExpr := match srcTmp? with
              | none => some finalVal
              | some srcTmp =>
                cExtractSmartPtrCoercedLeaf krate bundle fuel (.Local srcTmp) arg0Ty dstRecvTy path finalVal 32
            let leafOk := match coercedLeaf? with
              | none => false
              | some coercedLeaf =>
                match lastVtTmp? with
                | none =>
                  match coercedLeaf with
                  | .UnOp (.Cast (.Transmute leafDstPolyId)) lv =>
                    tyMatchesPolyTyId krate bundle fuel leafDstTy leafDstPolyId && leafValMatch lv
                  | _ => false
                | some lastVtTmp =>
                  let matchConstruct (leafDstPolyId : PolyTyId) (thinVal metaVal : PolyValueExpr) : Bool :=
                    tyMatchesPolyTyId krate bundle fuel leafDstTy leafDstPolyId &&
                    (match thinVal with
                     | .UnOp .GetThinPointer thinSrc => srcPtrMatches thinSrc
                     | _ => false) &&
                    (match metaVal with
                     | .Load (.Local tl) => tl == lastVtTmp
                     | _ => false)
                  if !cNeedsRawPtrWrap krate leafDstTy then
                    match coercedLeaf with
                    | .BinOp (.ConstructWidePointer leafDstPolyId false) thinVal metaVal =>
                      matchConstruct leafDstPolyId thinVal metaVal
                    | _ => false
                  else
                    match cDerefPointeeTy? krate leafDstTy, coercedLeaf with
                    | some dPt, .UnOp (.Cast (.Transmute leafDstPolyId)) (.BinOp (.ConstructWidePointer dstPtrId false) thinVal metaVal) =>
                      (match bundle.polyTypes[dstPtrId]? with
                       | some (.RawPtr dPtId) => tyMatchesPolyTyId krate bundle fuel dPt dPtId
                       | _ => false) &&
                      matchConstruct leafDstPolyId thinVal metaVal
                    | _, _ => false
            if !leafOk then none
            else
              let killTmps := vtTmps ++ srcTmp?.toList
              match cConsumeExactDeads killTmps rest1 with
              | none => none
              | some rest2 =>
                let afterDeinit? : Option (List PolyStatement) := match arg0 with
                  | .Move p =>
                    match p.kind with
                    | .Projection _ .PtrMetadata => some rest2
                    | _ =>
                      if spilledArg0?.isSome then some rest2
                      else match rest2 with
                        | .Deinit dp :: rest3 =>
                          if placeMatchesPolyH krate bundle fuel availState.avail p dp then some rest3 else none
                        | _ => none
                  | _ => some rest2
                match afterDeinit? with
                | none => none
                | some afterUpcast =>
                  let usedNonHoist := packedTmps ++ srcTmp?.toList ++ vtTmps ++ [upcastTmp]
                  match checkDestTail availState usedNonHoist afterUpcast with
                  | some retTmp? =>
                    some {
                      availTmps := availState.avail
                      hoistSeen := availState.seen
                      hoistDeps := availState.deps
                      packedArgMap
                      upcastTmp? := some upcastTmp
                      retTmp?
                      preDeadTmps := packedTmps ++ [upcastTmp]
                      nonPrepPreStmts
                    }
                  | none => none
        | _ => none
      if spath.isEmpty then
        if !vtSteps.isEmpty then none
        else
          let (availState, afterPrep) :=
            cSplitHoistPrepForAssignCore krate bundle fuel minSynthLocal hoistState preStmts false pfLocals?
          match cConsumePackedArgPreStmts krate bundle fuel availState.avail minSynthLocal availState.seen
              c.args afterPrep pfLocals? with
          | none => none
          | some (spilledArg0?, packedArgMap, afterPacked) =>
            let packedTmps := packedArgMap.map Prod.snd
            match cConsumeUpcastSrcTmp krate bundle fuel availState minSynthLocal packedTmps
                path arg0 spilledArg0? afterPacked pfLocals? with
            | none => none
            | some (srcTmp?, _, afterSrc) =>
              match srcTmp? with
              | none =>
                let uTy := cUpcastDynLeaf krate dstTid path arg0Ty dstRecvTy
                let leafMatch (v : PolyValueExpr) : Bool := match spilledArg0? with
                  | some sp => polyValueEqb v (.Load (.Local sp))
                  | none => operandMatchesPolyH krate bundle fuel availState.avail arg0 v
                finishUpcast availState spilledArg0? packedArgMap none arg0Ty uTy leafMatch [] none (fun _ => false) afterPrep afterSrc
              | some srcTmp =>
                match cFindLeafPtrPlace? krate (.Local srcTmp) arg0Ty dstRecvTy path 32 with
                | none => none
                | some (leafPlace, lSrcTy, lDstTy) =>
                  let leafMatch (v : PolyValueExpr) : Bool := polyValueEqb v (.Load leafPlace)
                  finishUpcast availState spilledArg0? packedArgMap (some srcTmp) lSrcTy lDstTy leafMatch [] none (fun _ => false) afterPrep afterSrc
      else
        if vtSteps.length != spath.length then none
        else match spath, vtSteps with
          | (slot0, nextTrait0) :: restSpath, (s0, t0) :: restVt =>
            let (availState, afterPrep) :=
              cSplitHoistPrepForAssignCore krate bundle fuel minSynthLocal hoistState s0 false pfLocals?
            match cConsumePackedArgPreStmts krate bundle fuel availState.avail minSynthLocal availState.seen
                c.args afterPrep pfLocals? with
            | none => none
            | some (spilledArg0?, packedArgMap, afterPacked) =>
              let packedTmps := packedArgMap.map Prod.snd
              match cConsumeUpcastSrcTmp krate bundle fuel availState minSynthLocal packedTmps
                  path arg0 spilledArg0? afterPacked pfLocals? with
              | none => none
              | some (srcTmp?, _, afterSrc) =>
                let leafInfo? : Option (Ty × Ty × (PolyValueExpr → Bool)) := match srcTmp? with
                  | none =>
                    let uTy := cUpcastDynLeaf krate dstTid path arg0Ty dstRecvTy
                    let leafMatch (v : PolyValueExpr) : Bool := match spilledArg0? with
                      | some sp => polyValueEqb v (.Load (.Local sp))
                      | none => operandMatchesPolyH krate bundle fuel availState.avail arg0 v
                    some (arg0Ty, uTy, leafMatch)
                  | some srcTmp =>
                    match cFindLeafPtrPlace? krate (.Local srcTmp) arg0Ty dstRecvTy path 32 with
                    | none => none
                    | some (leafPlace, lSrcTy, lDstTy) =>
                      some (lSrcTy, lDstTy, fun v => polyValueEqb v (.Load leafPlace))
                match leafInfo?, afterSrc, t0 with
                | some (leafSrcTy, leafDstTy, leafValMatch), [.StorageLive vtTmp0],
                  .CallIndirect (.UnOp (.VTableMethodLookup pidx0) (.UnOp .GetMetadata srcPtrOp0)) .Rust [] (.Local vtTmp0') (some _) none =>
                  let srcPtrMatches (srcPtrOp : PolyValueExpr) : Bool :=
                    if !cNeedsRawPtrWrap krate leafSrcTy then leafValMatch srcPtrOp
                    else match cDerefPointeeTy? krate leafSrcTy, srcPtrOp with
                      | some sPt, .UnOp (.Cast (.Transmute srcPtrId)) inner =>
                        (match bundle.polyTypes[srcPtrId]? with
                         | some (.RawPtr sPtId) => tyMatchesPolyTyId krate bundle fuel sPt sPtId
                         | _ => false) &&
                        leafValMatch inner
                      | _, _ => false
                  if pidx0 != slot0 || vtTmp0 != vtTmp0' || vtTmp0 < minSynthLocal ||
                     !cCheckSynthLocalDef bundle pfLocals? vtTmp0 (· == .VTablePtr nextTrait0) ||
                     cHoistEnvHas availState.avail vtTmp0 || availState.seen.contains vtTmp0 ||
                     packedTmps.contains vtTmp0 ||
                     srcTmp? == some vtTmp0 || !srcPtrMatches srcPtrOp0 then none
                  else
                    let rec walkVt (prevTmp : Nat) (vtAcc : List Nat) :
                        List (Nat × TraitDeclId) → List (List PolyStatement × PolyTerminator) → Option (Nat × List Nat)
                      | [], [] => some (prevTmp, vtAcc)
                      | (sl, nt) :: slRest, (si, ti) :: vtRest =>
                        match si, ti with
                        | [.StorageLive vtTmp],
                          .CallIndirect (.UnOp (.VTableMethodLookup pidx) (.Load (.Local pTmp))) .Rust [] (.Local vtTmp') (some _) none =>
                          if pidx == sl && pTmp == prevTmp && vtTmp == vtTmp' && vtTmp ≥ minSynthLocal &&
                             cCheckSynthLocalDef bundle pfLocals? vtTmp (· == .VTablePtr nt) &&
                             !cHoistEnvHas availState.avail vtTmp && !availState.seen.contains vtTmp &&
                             !packedTmps.contains vtTmp && srcTmp? != some vtTmp && !vtAcc.contains vtTmp then
                            walkVt vtTmp (vtAcc ++ [vtTmp]) slRest vtRest
                          else none
                        | _, _ => none
                      | _, _ => none
                    match walkVt vtTmp0 [vtTmp0] restSpath restVt with
                    | none => none
                    | some (lastVtTmp, vtTmps) =>
                      finishUpcast availState spilledArg0? packedArgMap srcTmp? leafSrcTy leafDstTy
                        leafValMatch vtTmps (some lastVtTmp) srcPtrMatches (afterPrep ++ preStmts) preStmts
                | _, _, _ => none
          | _, _ => none
    | _, _ => none

def concreteCallPostOk (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (dest : LLBCPlace) (retPlace : PolyPlaceExpr) (info : CallPreInfo)
    (postStmts : List PolyStatement) : Bool :=
  let destPacked := (placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome
  let needRetag := !cTyDefinitelyNoRetag krate dest.ty 12
  let allowedDeads := info.preDeadTmps ++ cHoistEnvLocals info.availTmps
  let checkDeads (deads : List PolyStatement) : Bool :=
    isStorageDeadListOf allowedDeads deads &&
    info.preDeadTmps.all (fun t => deads.any fun st => match st with | .StorageDead l => l == t | _ => false) &&
    cAllLiveFreed info.availTmps deads
  if destPacked then
    match retPlace with
    | .Local retTmp =>
      let expectedTail (rest : List PolyStatement) : Bool :=
        match rest with
        | .Assign d (.Load (.Local r1)) :: .StorageDead r2 :: deads =>
          r1 == retTmp && r2 == retTmp &&
          placeMatchesPolyH krate bundle fuel info.availTmps dest d &&
          checkDeads deads
        | _ => false
      if needRetag then
        match postStmts with
        | .Validate (.Local r0) false :: rest => r0 == retTmp && expectedTail rest
        | _ => false
      else expectedTail postStmts
    | _ => false
  else
    if needRetag then
      match postStmts with
      | .Validate d false :: deads =>
        placeMatchesPolyH krate bundle fuel info.availTmps dest d && checkDeads deads
      | _ => false
    else
      checkDeads postStmts

def cCallUsedHoistLocals (fnVal? : Option PolyValueExpr)
    (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr)
    (vtSteps : List (List PolyStatement × PolyTerminator))
    (nonPrepPreStmts postStmts : List PolyStatement) : List Nat :=
  let fnUsed := match fnVal? with | some v => cPolyExprLocalsUsed v | none => []
  let argsUsed := args.flatMap cPolyArgLocalsUsed
  let vtUsed := vtSteps.flatMap fun (_, tm) =>
    match tm with
    | .CallIndirect v _ _ _ _ _ => cPolyExprLocalsUsed v
    | _ => []
  fnUsed ++ argsUsed ++ cPolyPlaceLocalsUsed retPlace ++ vtUsed ++
  (nonPrepPreStmts.flatMap cPolyStmtExprLocalsUsed) ++ (postStmts.flatMap cPolyStmtExprLocalsUsed)

def cCallUwDeadsOk (info : CallPreInfo) (uwDeads : List PolyStatement) : Bool :=
  let allowedUw := info.retTmp?.toList ++ info.preDeadTmps ++ cHoistEnvLocals info.availTmps
  isStorageDeadListOf allowedUw uwDeads

/-- Check `.Call` / `.CallIndirect` prefix splits, pre-statements (packed spills / supertrait
    upcast / packed dest `StorageLive`), and post-call wrapper statements. -/
def concreteCallWrapLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (c : LLBCCall) (dest : LLBCPlace)
    (steps : List (List PolyStatement × PolyTerminator))
    (preStmts : List PolyStatement) (retPlace : PolyPlaceExpr)
    (postStmts : List PolyStatement) (minSynthLocal : Nat := 0) : Bool :=
  let (hoistSteps, vtSteps) := cSplitCallHoistAndVtSteps steps
  let fnConstHoistOk := match c.func with
    | .Const fnConst =>
      if cIsHoistableFnConst krate fnConst then !hoistSteps.isEmpty else true
    | _ => true
  fnConstHoistOk &&
  match cCheckHoistStepsCore krate bundle fuel hoistSteps minSynthLocal with
  | none => false
  | some hoistState =>
    match cCheckCallPreAndVt krate bundle fuel c dest retPlace hoistState vtSteps preStmts minSynthLocal with
    | none => false
    | some info => concreteCallPostOk krate bundle fuel dest retPlace info postStmts

/-- Unified checker for direct `.Call` (validating hoist steps, pre-statements, callee, ABI,
    arguments, destination, post-statements, and unwind `StorageDead`s together). -/
def concreteCallFullLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (c : LLBCCall) (dest : LLBCPlace)
    (steps : List (List PolyStatement × PolyTerminator))
    (preStmts : List PolyStatement) (callee : PolyCallee) (cc : CallingConvention)
    (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr)
    (postStmts : List PolyStatement) (uwDeads : List PolyStatement := [])
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  match c.func with
  | .Regular fp =>
    let (hoistSteps, vtSteps) := cSplitCallHoistAndVtSteps steps
    if !vtSteps.isEmpty then false
    else match cCheckHoistStepsCore krate bundle fuel hoistSteps minSynthLocal pfLocals? with
      | none => false
      | some hoistState =>
        match cCheckCallPreAndVt krate bundle fuel c dest retPlace hoistState vtSteps preStmts minSynthLocal pfLocals? with
        | none => false
        | some info =>
          let st : HoistState := { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
          fnPtrMatchesPolyCallee krate bundle fuel fp callee &&
          cCalleeAbiMatches krate bundle fp cc &&
          cCallArgsMatchPolyH krate bundle fuel info.availTmps info.packedArgMap info.upcastTmp? c.args args &&
          ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome ||
           placeMatchesPolyH krate bundle fuel info.availTmps dest retPlace) &&
          concreteCallPostOk krate bundle fuel dest retPlace info postStmts &&
          cHoistStateUsedOk st (cCallUsedHoistLocals none args retPlace vtSteps info.nonPrepPreStmts postStmts) &&
          cCallUwDeadsOk info uwDeads
  | _ => false

/-- Unified checker for indirect `.CallIndirect` (validating hoist steps, pre-statements, `fnVal`,
    ABI, arguments, packed/upcast temp bindings, destination, post-statements, and unwind
    `StorageDead`s together). -/
def concreteCallIndFullLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (c : LLBCCall) (dest : LLBCPlace)
    (steps : List (List PolyStatement × PolyTerminator))
    (preStmts : List PolyStatement) (fnVal : PolyValueExpr) (cc : CallingConvention)
    (args : List PolyArgumentExpr) (retPlace : PolyPlaceExpr)
    (postStmts : List PolyStatement) (uwDeads : List PolyStatement := [])
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  let (hoistSteps, vtSteps) := cSplitCallHoistAndVtSteps steps
  let fnConstHoistOk := match c.func with
    | .Const fnConst =>
      if cIsHoistableFnConst krate fnConst then !hoistSteps.isEmpty else true
    | _ => true
  fnConstHoistOk &&
  match cCheckHoistStepsCore krate bundle fuel hoistSteps minSynthLocal pfLocals? with
  | none => false
  | some hoistState =>
    match cCheckCallPreAndVt krate bundle fuel c dest retPlace hoistState vtSteps preStmts minSynthLocal pfLocals? with
    | none => false
    | some info =>
      let st : HoistState := { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
      let fnOk := match c.func with
        | .Move fnPlace =>
          let abiOk := match fnPlace.ty with
            | .FnPtr abi _ => abiMatchesCc abi cc
            | _ => cc == .Rust
          let valOk := match fnVal with
            | .Load pp => placeMatchesPolyH krate bundle fuel info.availTmps fnPlace pp
            | _ => false
          abiOk && valOk
        | .Const fnConst =>
          let abiOk := match fnConst.ty with
            | .FnPtr abi _ => abiMatchesCc abi cc
            | _ => cc == .Rust
          abiOk && operandMatchesPolyH krate bundle fuel info.availTmps (.Const fnConst) fnVal
        | .Regular _ => false
      fnOk &&
      cCallArgsMatchPolyH krate bundle fuel info.availTmps info.packedArgMap info.upcastTmp? c.args args &&
      ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome ||
       placeMatchesPolyH krate bundle fuel info.availTmps dest retPlace) &&
      concreteCallPostOk krate bundle fuel dest retPlace info postStmts &&
      cHoistStateUsedOk st (cCallUsedHoistLocals (some fnVal) args retPlace vtSteps info.nonPrepPreStmts postStmts) &&
      cCallUwDeadsOk info uwDeads

/-- Check `LLBC.AssertData` against lowered boolean-to-`u8` transmute `PolyValueExpr` (with `hoistEnv`
    and wrapper `StorageDead` checks). -/
def concreteAssertWithStepsLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (data : LLBCAssertData) (_onUnwind : LLBCBlock)
    (steps : List (List PolyStatement × PolyTerminator)) (cond : PolyValueExpr)
    (okDeads failStmts : List PolyStatement := []) (minSynthLocal : Nat := 0)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  match cCheckHoistStepsCore krate bundle fuel steps minSynthLocal pfLocals? with
  | none => false
  | some hoistState =>
    match cond with
    | .UnOp (.Cast (.Transmute u8Id)) inner =>
      cIsU8PolyTy bundle u8Id &&
      operandMatchesPolyH krate bundle fuel hoistState.avail data.cond inner &&
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed inner) &&
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) okDeads &&
      cAllLiveFreed hoistState.avail okDeads &&
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) failStmts &&
      cAllLiveFreed hoistState.avail failStmts
    | _ => false

/-- Check `LLBC.AssertData` against lowered boolean-to-`u8` transmute `PolyValueExpr`. -/
def concreteAssertLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (data : LLBCAssertData) (cond : PolyValueExpr) : Bool :=
  concreteAssertWithStepsLowers krate bundle fuel data { statements := [] } [] cond [] [] 0

/-- Check `LLBC.SwitchData` against lowered scrutinee `PolyValueExpr`, `casePairs`, and wrapper
    `StorageDead` lists (with `hoistEnv`). -/
def concreteSwitchWithStepsLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (data : LLBCSwitchData) (_branches : List LLBCBlock)
    (steps : List (List PolyStatement × PolyTerminator))
    (scrut : PolyValueExpr) (casePairs : List (Int × Nat))
    (branchDeads : List (List PolyStatement) := []) (minSynthLocal : Nat := 0)
    (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  match cCheckHoistStepsCore krate bundle fuel steps minSynthLocal pfLocals? with
  | none => false
  | some hoistState =>
    let isEnumTy : Ty → Bool
      | .Adt ref =>
        match cGetTypeDecl? krate ref.id with
        | some td => match td.kind with | .Enum _ => true | _ => false
        | none => false
      | _ => false
    let isEnumPlace : Option Place := match data.scrutinee with
      | .Copy p | .Move p => if isEnumTy p.ty then some p else none
      | .Const _ => none
    let isHoistedEnumConst : Option ConstExpr := match data.scrutinee with
      | .Const c => if isEnumTy c.ty then some c else none
      | _ => none
    let scrutOk := match isEnumPlace with
      | some p =>
        match scrut with
        | .GetDiscriminant pp none => placeMatchesPolyH krate bundle fuel hoistState.avail p pp
        | _ => false
      | none =>
        match isHoistedEnumConst, scrut with
        | some c, .GetDiscriminant pp none =>
          let ppHoisted := match pp with
            | .Local tmp => cHoistEnvHas hoistState.avail tmp
            | .Deref (.Load (.Local tmpPtr)) _ => cHoistEnvHas hoistState.avail tmpPtr
            | _ => false
          ppHoisted && operandMatchesPolyH krate bundle fuel hoistState.avail (.Const c) (.Load pp)
        | _, _ =>
          match cOperandTy data.scrutinee with
          | .Scalar .Bool =>
            match scrut with
            | .UnOp (.Cast (.Transmute u8Id)) rawVal =>
              cIsU8PolyTy bundle u8Id &&
              operandMatchesPolyH krate bundle fuel hoistState.avail data.scrutinee rawVal
            | _ => false
          | .Scalar .Char =>
            match scrut with
            | .UnOp (.Cast (.Transmute u32Id)) rawVal =>
              cIsU32PolyTy bundle u32Id &&
              operandMatchesPolyH krate bundle fuel hoistState.avail data.scrutinee rawVal
            | _ => false
          | _ => operandMatchesPolyH krate bundle fuel hoistState.avail data.scrutinee scrut
    let casesOk := allPairwise data.branches casePairs fun (c, brIdx) (iv, brIdx') =>
      brIdx == brIdx' && cConstSwitchInt? krate c == some iv
    let deadsOk := branchDeads.all fun ds =>
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) ds &&
      cAllLiveFreed hoistState.avail ds
    scrutOk && casesOk && cHoistStateUsedOk hoistState (cPolyExprLocalsUsed scrut) && deadsOk

/-- Check `LLBC.SwitchData` against lowered scrutinee `PolyValueExpr` and `casePairs`. -/
def concreteSwitchLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (data : LLBCSwitchData) (scrut : PolyValueExpr) (casePairs : List (Int × Nat)) : Bool :=
  concreteSwitchWithStepsLowers krate bundle fuel data [] [] scrut casePairs [] 0

/-- Check `.Drop` (both `.Conditional` noop and unpacked `.Precise`) with `hoistEnv` and `uwDeads`. -/
def concreteDropPreciseWithStepsLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (place : LLBCPlace) (fnPtr : LLBCFnPtr)
    (steps : List (List PolyStatement × PolyTerminator))
    (sl : PolyStatement) (callee : PolyCallee) (arg : PolyArgumentExpr)
    (retLoc : Nat) (tail : List PolyStatement) (uwDeads : List PolyStatement := [])
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  let coreOk := match cCheckHoistStepsCore krate bundle fuel steps minSynthLocal pfLocals?, sl with
    | some hoistState, .StorageLive retLoc' =>
      retLoc == retLoc' && retLoc ≥ minSynthLocal &&
      !cHoistEnvHas hoistState.avail retLoc && !hoistState.seen.contains retLoc &&
      (placePackedMinAlignTotal? krate bundle.targetTriple place).isNone &&
      fnPtrMatchesPolyCallee krate bundle fuel fnPtr callee &&
      (match arg with
       | .ByValue (.AddrOf pp ptrTy) =>
         placeMatchesPolyH krate bundle fuel hoistState.avail place pp &&
         match bundle.polyTypes[ptrTy]? with
         | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle fuel place.ty pt
         | _ => false
       | _ => false) &&
      cHoistStateUsedOk hoistState (cPolyArgLocalsUsed arg) &&
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) tail &&
      cAllLiveFreed hoistState.avail tail &&
      isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDeads
    | _, _ => false
  match pfLocals? with
  | none => coreOk
  | some pfLocals =>
    coreOk &&
    match cLookupPfLocalTy? pfLocals retLoc with
    | some tyId => cIsUnitPolyTy krate bundle tyId
    | none => false

/-- Check `.Drop` (both `.Conditional` noop and unpacked `.Precise`). -/
def concreteDropLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (place : LLBCPlace) (fnPtr : LLBCFnPtr) (dk : LLBCDropKind)
    (res : Option (PolyStatement × PolyCallee × PolyArgumentExpr × Nat))
    (minSynthLocal : Nat := 0) : Bool :=
  match dk, res with
  | .Conditional, none =>
    match fnPtr.kind with
    | .Trait { kind := .BuiltinOrAuto true _ _ _, .. } _ => true
    | _ => false
  | .Precise, some (sl, callee, arg, retLoc) =>
    concreteDropPreciseWithStepsLowers krate bundle fuel place fnPtr [] sl callee arg retLoc [] [] minSynthLocal
  | _, _ => false

/-- Check unpacked `.Drop .Precise` optional hoist splits and `placeDeads`. -/
def concreteDropPreciseWrapLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (_place : LLBCPlace) (_fnPtr : LLBCFnPtr)
    (steps : List (List PolyStatement × PolyTerminator))
    (tail : List PolyStatement) (minSynthLocal : Nat := 0) : Bool :=
  match cCheckHoistStepsCore krate bundle fuel steps minSynthLocal with
  | some hoistState =>
    isStorageDeadListOf (cHoistEnvLocals hoistState.avail) tail &&
    cAllLiveFreed hoistState.avail tail
  | none => false

/-- Check packed `.Drop .Precise` staging switch, direct/staged call blocks, post-drop deads,
    and unwind `StorageDead` wrappers. -/
def concreteDropPackedLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (place : LLBCPlace) (fnPtr : LLBCFnPtr)
    (steps : List (List PolyStatement × PolyTerminator))
    (needStageCond : PolyValueExpr) (callee : PolyCallee)
    (directArg : PolyArgumentExpr) (retLoc : Nat)
    (stagedStmts : List PolyStatement) (stagedArg : PolyArgumentExpr) (tmpLoc : Nat)
    (directDeadTail stagedDeadTail : List PolyStatement)
    (uwDirectDeads uwStagedDeads : List PolyStatement := [])
    (minSynthLocal : Nat := 0) (pfLocals? : Option (List (Nat × PolyTyId)) := none) : Bool :=
  let coreOk := match placePackedMinAlignTotal? krate bundle.targetTriple place with
    | none => false
    | some packN =>
      match cCheckHoistStepsCore krate bundle fuel steps minSynthLocal pfLocals? with
      | none => false
      | some hoistState =>
        let tempsOk :=
          retLoc ≥ minSynthLocal && tmpLoc ≥ minSynthLocal && retLoc != tmpLoc &&
          !cHoistEnvHas hoistState.avail retLoc && !cHoistEnvHas hoistState.avail tmpLoc &&
          !hoistState.seen.contains retLoc && !hoistState.seen.contains tmpLoc
        let usizeInt : IntType := { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }
        let condOk := match needStageCond with
          | .UnOp (.Cast (.Transmute u8Id))
              (.BinOp (.Rel .Gt) (.AlignOf pt) (.Constant (.Int nVal uInt) usizeId)) =>
            cIsU8PolyTy bundle u8Id &&
            tyMatchesPolyTyId krate bundle fuel place.ty pt &&
            nVal == Int.ofNat packN &&
            uInt == usizeInt &&
            cIsUsizePolyTy bundle usizeId
          | _ => false
        let calleeOk := fnPtrMatchesPolyCallee krate bundle fuel fnPtr callee
        let directArgOk := match directArg with
          | .ByValue (.AddrOf pp ptrTy) =>
            placeMatchesPolyH krate bundle fuel hoistState.avail place pp &&
            match bundle.polyTypes[ptrTy]? with
            | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle fuel place.ty pt
            | _ => false
          | _ => false
        let stagedArgOk := match stagedArg with
          | .ByValue (.AddrOf (.Local tLoc) ptrTy) =>
            tLoc == tmpLoc &&
            match bundle.polyTypes[ptrTy]? with
            | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle fuel place.ty pt
            | _ => false
          | _ => false
        let stagedStmtsOk := match stagedStmts with
          | .StorageLive t0 :: .Assign (.Local t1) stageLoad :: deinitStmts =>
            t0 == tmpLoc && t1 == tmpLoc &&
            (match cPackedSubsliceInfo? krate bundle.targetTriple place with
             | some (base, fromIdx, count) =>
               (match stageLoad with
                | .Tuple loads pt =>
                  tyMatchesPolyTyId krate bundle fuel place.ty pt &&
                  loads.length == count &&
                  (loads.zipIdx).all fun (ld, i) => match ld with
                    | .Load (.Index mBase (.Constant (.Int iv uInt) uId)) =>
                      iv == Int.ofNat (fromIdx + i) && uInt == usizeInt &&
                      cIsUsizePolyTy bundle uId && placeMatchesPolyH krate bundle fuel hoistState.avail base mBase
                    | _ => false
                | _ => false) &&
               deinitStmts.length == count &&
               (deinitStmts.zipIdx).all fun (ds, i) => match ds with
                 | .Deinit (.Index mBase (.Constant (.Int iv uInt) uId)) =>
                   iv == Int.ofNat (fromIdx + i) && uInt == usizeInt &&
                   cIsUsizePolyTy bundle uId && placeMatchesPolyH krate bundle fuel hoistState.avail base mBase
                 | _ => false
             | none =>
               match stageLoad, deinitStmts with
               | .Load p0, [.Deinit p1] =>
                 placeMatchesPolyH krate bundle fuel hoistState.avail place p0 && polyPlaceEqb p0 p1
               | _, _ => false)
          | _ => false
        let usedLocals := cPolyArgLocalsUsed directArg ++ (stagedStmts.flatMap cPolyStmtExprLocalsUsed)
        tempsOk && condOk && calleeOk && directArgOk && stagedArgOk && stagedStmtsOk &&
        cHoistStateUsedOk hoistState usedLocals &&
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) directDeadTail &&
        cAllLiveFreed hoistState.avail directDeadTail &&
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) stagedDeadTail &&
        cAllLiveFreed hoistState.avail stagedDeadTail &&
        isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDirectDeads &&
        isStorageDeadListOf (tmpLoc :: retLoc :: cHoistEnvLocals hoistState.avail) uwStagedDeads
  match pfLocals? with
  | none => coreOk
  | some pfLocals =>
    coreOk &&
    (match cLookupPfLocalTy? pfLocals retLoc with
     | some tyId => cIsUnitPolyTy krate bundle tyId
     | none => false) &&
    cCheckSynthLocalMatchesTy krate bundle fuel (some pfLocals) tmpLoc place.ty

/-- Check optional hoist split chain on `Assert` / `Switch`. -/
def concreteHoistSplitLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (_s : LLBCStmt) (steps : List (List PolyStatement × PolyTerminator))
    (minSynthLocal : Nat := 0) : Bool :=
  (cCheckHoistSteps krate bundle fuel steps minSynthLocal).isSome

/-- Check that every LLBC local in `llbcLocals` appears in `polyLocals` with a matching `PolyTyId`. -/
def concreteLocalsLowers (krate : Crate) (bundle : PolyBundle) (fuel : Nat)
    (llbcLocals : List LLBCLocal) (polyLocals : List (Nat × PolyTyId)) : Bool :=
  llbcLocals.all fun loc =>
    (polyLocals.find? (·.1 == loc.index)).isSome &&
    polyLocals.all fun (idx, tyId) =>
      idx != loc.index || tyMatchesPolyTyId krate bundle fuel loc.ty tyId

/-- Minimum synthesized local index strictly above all LLBC locals and arguments. -/
def cMinSynthLocalCore (argCount : Nat) (llbcLocals : List LLBCLocal) : Nat :=
  llbcLocals.foldl (fun m l => max m (l.index + 1)) (argCount + 1)

/-- Minimum synthesized local index strictly above all LLBC locals and arguments in `fd.body`. -/
def cMinSynthLocal (fd : FunDecl) : Nat :=
  match fd.body with
  | some sb => cMinSynthLocalCore sb.argCount sb.locals
  | none => 0

private def cPolyPlaceRootLocal? : PolyPlaceExpr → Option Nat
  | .Local id => some id
  | .Field p _ | .Index p _ | .Downcast p _ _ => cPolyPlaceRootLocal? p
  | .Deref _ _ | .Global _ _ _ => none

private def cUnOpLoadMode (mode : Nat) : PolyUnOp → Nat
  | .GetMetadata => 4
  | .Cast (.Transmute _) => if mode == 1 then 2 else 0
  | .GetThinPointer => if mode == 2 then 4 else 0
  | _ => 0

private def cBinOpLoadMode (mode : Nat) : PolyBinOp → Nat
  | .ConstructWidePointer _ false => if mode == 1 then 3 else 0
  | .PtrOffset true => if mode == 1 || mode == 3 then 2 else 0
  | .PtrOffset false => if mode == 1 then 2 else 0
  | _ => 0

mutual
  private def cCollectAddrTakenLocalsPlaceAux (underLoad : Bool) : PolyPlaceExpr → List Nat
    | .Local _ | .Global _ _ _ => []
    | .Deref e _ => cCollectAddrTakenLocalsExprAux (if underLoad then 1 else 0) e
    | .Field p _ => cCollectAddrTakenLocalsPlaceAux underLoad p
    | .Index p idx =>
      cCollectAddrTakenLocalsPlaceAux underLoad p ++ cCollectAddrTakenLocalsExprAux 0 idx
    | .Downcast p _ _ => cCollectAddrTakenLocalsPlaceAux underLoad p

  private def cCollectAddrTakenLocalsExprAux (mode : Nat) : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .Tuple es _ => cCollectAddrTakenLocalsExprList es
    | .Repeat e _ _ => cCollectAddrTakenLocalsExprAux 0 e
    | .Union _ e _ => cCollectAddrTakenLocalsExprAux 0 e
    | .Variant _ _ e _ => cCollectAddrTakenLocalsExprAux 0 e
    | .GetDiscriminant p _ => cCollectAddrTakenLocalsPlaceAux false p
    | .Load p => cCollectAddrTakenLocalsPlaceAux true p
    | .AddrOf target _ =>
      if mode == 4 then
        cCollectAddrTakenLocalsPlaceAux false target
      else
        (cPolyPlaceRootLocal? target).toList ++ cCollectAddrTakenLocalsPlaceAux false target
    | .UnOp op e => cCollectAddrTakenLocalsExprAux (cUnOpLoadMode mode op) e
    | .BinOp op e1 e2 =>
      cCollectAddrTakenLocalsExprAux (cBinOpLoadMode mode op) e1 ++
      cCollectAddrTakenLocalsExprAux 0 e2

  private def cCollectAddrTakenLocalsExprList : List PolyValueExpr → List Nat
    | [] => []
    | e :: rest => cCollectAddrTakenLocalsExprAux 0 e ++ cCollectAddrTakenLocalsExprList rest
end

private def cCollectAddrTakenLocalsPlace (p : PolyPlaceExpr) : List Nat :=
  cCollectAddrTakenLocalsPlaceAux false p

private def cCollectAddrTakenLocalsExpr (e : PolyValueExpr) : List Nat :=
  cCollectAddrTakenLocalsExprAux 0 e

private def cCollectAddrTakenLocalsArg : PolyArgumentExpr → List Nat
  | .ByValue e => cCollectAddrTakenLocalsExpr e
  | .InPlace p => cCollectAddrTakenLocalsPlace p

private def cCollectAddrTakenLocalsArgList : List PolyArgumentExpr → List Nat
  | [] => []
  | a :: rest => cCollectAddrTakenLocalsArg a ++ cCollectAddrTakenLocalsArgList rest

private def cCollectAddrTakenLocalsStmt : PolyStatement → List Nat
  | .Assign d r => cCollectAddrTakenLocalsPlace d ++ cCollectAddrTakenLocalsExpr r
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
    cCollectAddrTakenLocalsPlace p
  | .StorageLive _ | .StorageDead _ => []

private def cCollectAddrTakenLocalsStmtList : List PolyStatement → List Nat
  | [] => []
  | s :: rest => cCollectAddrTakenLocalsStmt s ++ cCollectAddrTakenLocalsStmtList rest

private def cIsDropPackedStagedFor (blocks : PolyBlockMap) (l : Nat) (blk : PolyBasicBlock) :
    Option (Option Nat) :=
  match blk.statements, blk.terminator with
  | .StorageLive l0 :: .Assign (.Local l1) _ :: _,
    .Call _ .Rust [.ByValue (.AddrOf (.Local l2) _)] (.Local retLoc) (some afterBb) uwOpt =>
    if l0 == l && l1 == l && l2 == l then
      match lookupBlock? blocks afterBb with
      | some afterBlk =>
        match afterBlk.statements with
        | .StorageDead l3 :: .StorageDead r3 :: _ =>
          if l3 == l && r3 == retLoc then some uwOpt else none
        | _ => none
      | none => none
    else none
  | _, _ => none

private def cIsDropDirectHoistFor (blocks : PolyBlockMap) (l : Nat) (blk : PolyBasicBlock) :
    Option (Option Nat) :=
  match blk.terminator with
  | .Call _ .Rust [.ByValue (.AddrOf target _)] (.Local retLoc) (some afterBb) uwOpt =>
    if cPolyPlaceRootLocal? target == some l && l != retLoc then
      match lookupBlock? blocks afterBb with
      | some afterBlk =>
        match afterBlk.statements, afterBlk.terminator with
        | .StorageDead r0 :: rest, .Goto _ =>
          if r0 == retLoc && isStorageDeadList rest &&
             rest.any (fun s => match s with | .StorageDead d => d == l | _ => false) then
            some uwOpt
          else none
        | _, _ => none
      | none => none
    else none
  | _ => none

private def cCollectAddrTakenLocalsTermNonDrop (blocks : PolyBlockMap) (blk : PolyBasicBlock) :
    List Nat :=
  match blk.terminator with
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => []
  | .Switch scrut _ _ => cCollectAddrTakenLocalsExpr scrut
  | .Intrinsic _ args ret _ =>
    cCollectAddrTakenLocalsExprList args ++ cCollectAddrTakenLocalsPlace ret
  | .Call _ _ args ret _ _ =>
    match args with
    | [.ByValue (.AddrOf target _)] =>
      match cPolyPlaceRootLocal? target with
      | some l =>
        if (cIsDropPackedStagedFor blocks l blk).isSome ||
           (cIsDropDirectHoistFor blocks l blk).isSome then
          cCollectAddrTakenLocalsPlace target ++ cCollectAddrTakenLocalsPlace ret
        else
          cCollectAddrTakenLocalsArgList args ++ cCollectAddrTakenLocalsPlace ret
      | none => cCollectAddrTakenLocalsArgList args ++ cCollectAddrTakenLocalsPlace ret
    | _ => cCollectAddrTakenLocalsArgList args ++ cCollectAddrTakenLocalsPlace ret
  | .CallIndirect fnVal _ args ret _ _ =>
    cCollectAddrTakenLocalsExpr fnVal ++ cCollectAddrTakenLocalsArgList args ++
    cCollectAddrTakenLocalsPlace ret
  | .StartUnwind payload _ => cCollectAddrTakenLocalsExpr payload

private def cCollectAddrTakenLocalsNonDrop (blocks : PolyBlockMap) : List Nat :=
  let rec go : PolyBlockMap → List Nat
    | [] => []
    | (_, blk) :: rest =>
      cCollectAddrTakenLocalsStmtList blk.statements ++
      cCollectAddrTakenLocalsTermNonDrop blocks blk ++
      go rest
  go blocks

private def cCollectDropPackedStagedLocals (blocks : PolyBlockMap) (minSynth : Nat) :
    List (Nat × Option Nat × Option Nat) :=
  let rec go : PolyBlockMap → List (Nat × Option Nat × Option Nat)
    | [] => []
    | (_, blk) :: rest =>
      match blk.terminator with
      | .Call _ .Rust [.ByValue (.AddrOf (.Local l) _)] (.Local _) (some afterBb) _ =>
        if l ≥ minSynth then
          match cIsDropPackedStagedFor blocks l blk with
          | some uwOpt => (l, uwOpt, some afterBb) :: go rest
          | none => go rest
        else go rest
      | _ => go rest
  go blocks

private def cCollectDropDirectHoistLocals (blocks : PolyBlockMap) (minSynth : Nat) :
    List (Nat × Option Nat) :=
  let rec go : PolyBlockMap → List (Nat × Option Nat)
    | [] => []
    | (_, blk) :: rest =>
      match blk.terminator with
      | .Call _ .Rust [.ByValue (.AddrOf target _)] (.Local _) (some _) _ =>
        match cPolyPlaceRootLocal? target with
        | some l =>
          if l ≥ minSynth then
            match cIsDropDirectHoistFor blocks l blk with
            | some uwOpt => (l, uwOpt) :: go rest
            | none => go rest
          else go rest
        | none => go rest
      | _ => go rest
  go blocks

private def cTermSuccs : PolyTerminator → List Nat
  | .Goto b => [b]
  | .Switch _ cases fb => fb :: cases.map Prod.snd
  | .Intrinsic _ _ _ nb? => nb?.toList
  | .Call _ _ _ _ nb? uw? => nb?.toList ++ uw?.toList
  | .CallIndirect _ _ _ _ nb? uw? => nb?.toList ++ uw?.toList
  | .StartUnwind _ ub => [ub]
  | .StopUnwind nb => [nb]
  | .Return | .Unreachable | .ResumeUnwind => []

private def cBlockOnCycle (blocks : PolyBlockMap) (startBb : Nat) : Bool :=
  match lookupBlock? blocks startBb with
  | none => false
  | some startBlk =>
    let rec bfs (fuel : Nat) (visited frontier : List Nat) : Bool :=
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        if frontier.contains startBb then true
        else
          let fresh := frontier.foldl (fun acc b =>
            if visited.contains b || acc.contains b then acc else b :: acc) []
          if fresh.isEmpty then false
          else
            let visited' := fresh ++ visited
            let nextFrontier := fresh.flatMap fun b =>
              match lookupBlock? blocks b with
              | some blk => cTermSuccs blk.terminator
              | none => []
            bfs fuel' visited' nextFrontier
    bfs (blocks.length + 1) [] (cTermSuccs startBlk.terminator)

private def cTraitIdOfRef? (bundle : PolyBundle) (trId : TraitRefId) : Option Nat :=
  match bundle.traitRefs[trId]? with
  | some (.TraitImpl _ tid _ _ _)
  | some (.Clause _ _ tid)
  | some (.ParentClause _ _ tid _ _)
  | some (.SelfId tid)
  | some (.BuiltinOrAuto tid _ _ _ _ _)
  | some (.ItemClause _ _ _ tid _ _ _ _ _)
  | some (.Dyn tid _ _) => some tid
  | some (.Unsupported _) | none => none

private def cIsDropTraitCallee (krate : Crate) (bundle : PolyBundle) (trId : TraitRefId)
    (methodId : Nat) : Bool :=
  match cTraitIdOfRef? bundle trId with
  | none => false
  | some tid =>
    let inBundle := match bundle.traits[tid]? with
      | some ptd =>
        ptd.name == "core::ops::drop::Drop" || ptd.name == "std::ops::drop::Drop" ||
        ptd.name == "core::marker::Destruct" || ptd.name == "std::marker::Destruct" ||
        ptd.dropSlot? == some methodId ||
        ptd.methods[methodId]? == some "drop" || ptd.methods[methodId]? == some "drop_in_place"
      | none => false
    let inKrate := match cGetTraitDecl? krate tid with
      | some td =>
        td.itemMeta.langItem == some "Drop" || td.itemMeta.langItem == some "Destruct" ||
        td.itemMeta.name == "core::ops::drop::Drop" || td.itemMeta.name == "std::ops::drop::Drop" ||
        td.itemMeta.name == "core::marker::Destruct" || td.itemMeta.name == "std::marker::Destruct"
      | none => false
    inBundle || inKrate

private def cIsDropCallBlock (blocks : PolyBlockMap) (blk : PolyBasicBlock) (retLoc : Nat) : Bool :=
  match blk.terminator with
  | .Call _ .Rust [.ByValue (.AddrOf _ _)] (.Local r) (some afterBb) _ =>
    r == retLoc &&
    match lookupBlock? blocks afterBb with
    | some afterBlk =>
      match afterBlk.statements with
      | .StorageDead d0 :: _ =>
        if d0 == retLoc then true
        else match afterBlk.statements with
          | .StorageDead tmp :: .StorageDead d1 :: _ =>
            d1 == retLoc && (cIsDropPackedStagedFor blocks tmp blk).isSome
          | _ => false
      | _ => false
    | none => false
  | _ => false

/-- Default recursion fuel for `concreteDecLoweringOracle`. -/
def concreteDefaultFuel : Nat := 32

mutual
  private def cCheckSynthTypesPlace (krate : Crate) (bundle : PolyBundle) (minSynth : Nat)
      (pfLocals : List (Nat × PolyTyId)) : PolyPlaceExpr → Bool
    | .Local _ | .Global _ _ _ => true
    | .Deref e _ => cCheckSynthTypesExpr krate bundle minSynth pfLocals e
    | .Field p _ | .Downcast p _ _ => cCheckSynthTypesPlace krate bundle minSynth pfLocals p
    | .Index p idx =>
      cCheckSynthTypesPlace krate bundle minSynth pfLocals p &&
      cCheckSynthTypesExpr krate bundle minSynth pfLocals idx

  private def cCheckSynthTypesExpr (krate : Crate) (bundle : PolyBundle) (minSynth : Nat)
      (pfLocals : List (Nat × PolyTyId)) : PolyValueExpr → Bool
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => true
    | .Tuple es _ => cCheckSynthTypesExprList krate bundle minSynth pfLocals es
    | .Repeat e _ _ | .Union _ e _ | .Variant _ _ e _ =>
      cCheckSynthTypesExpr krate bundle minSynth pfLocals e
    | .GetDiscriminant p _ | .Load p => cCheckSynthTypesPlace krate bundle minSynth pfLocals p
    | .AddrOf target ptrTy =>
      let targetOk := cCheckSynthTypesPlace krate bundle minSynth pfLocals target
      let directOk := match target with
        | .Local l =>
          if l ≥ minSynth then
            match cLookupPfLocalTy? pfLocals l, bundle.polyTypes[ptrTy]? with
            | some tyId, some (.Ref _ ptId)
            | some tyId, some (.RawPtr ptId)
            | some tyId, some (.Box ptId _) => cPolyTyIdCompat bundle concreteDefaultFuel ptId tyId
            | _, _ => false
          else true
        | .Field (.Local l) fid =>
          if l ≥ minSynth then
            match cLookupPfLocalTy? pfLocals l with
            | some tyId =>
              match bundle.polyTypes[tyId]? with
              | some (.Adt did ts cs trs) =>
                if ts.isEmpty && cs.isEmpty && trs.isEmpty then
                  match cGetTypeDecl? krate did with
                  | some { kind := .Struct fs, .. } =>
                    match fs[fid]?, bundle.polyTypes[ptrTy]? with
                    | some f, some (.Ref _ ptId)
                    | some f, some (.RawPtr ptId)
                    | some f, some (.Box ptId _) =>
                      tyMatchesPolyTyId krate bundle concreteDefaultFuel f.ty ptId
                    | _, _ => false
                  | _ => true
                else true
              | some (.DynTrait _ _ _ _ _)
              | some (.TraitType _ _ _ _ _)
              | some (.TypeVar _ _)
              | some (.Pattern _ _) => true
              | _ => false
            | none => false
          else true
        | _ => true
      targetOk && directOk
    | .UnOp _ e => cCheckSynthTypesExpr krate bundle minSynth pfLocals e
    | .BinOp _ e1 e2 =>
      cCheckSynthTypesExpr krate bundle minSynth pfLocals e1 &&
      cCheckSynthTypesExpr krate bundle minSynth pfLocals e2

  private def cCheckSynthTypesExprList (krate : Crate) (bundle : PolyBundle) (minSynth : Nat)
      (pfLocals : List (Nat × PolyTyId)) : List PolyValueExpr → Bool
    | [] => true
    | e :: rest =>
      cCheckSynthTypesExpr krate bundle minSynth pfLocals e &&
      cCheckSynthTypesExprList krate bundle minSynth pfLocals rest
end

private def cCheckSynthTypesArg (krate : Crate) (bundle : PolyBundle) (minSynth : Nat)
    (pfLocals : List (Nat × PolyTyId)) : PolyArgumentExpr → Bool
  | .ByValue e => cCheckSynthTypesExpr krate bundle minSynth pfLocals e
  | .InPlace p => cCheckSynthTypesPlace krate bundle minSynth pfLocals p

private def cCheckSynthTypesStmt (krate : Crate) (bundle : PolyBundle) (minSynth : Nat)
    (pfLocals : List (Nat × PolyTyId)) : PolyStatement → Bool
  | .Assign d r =>
    cCheckSynthTypesPlace krate bundle minSynth pfLocals d &&
    cCheckSynthTypesExpr krate bundle minSynth pfLocals r
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
    cCheckSynthTypesPlace krate bundle minSynth pfLocals p
  | .StorageLive _ | .StorageDead _ => true

private def cCheckSynthTypesBlock (krate : Crate) (bundle : PolyBundle) (minSynth : Nat)
    (pfLocals : List (Nat × PolyTyId)) (blocks : PolyBlockMap) (blk : PolyBasicBlock) : Bool :=
  let stmtsOk := blk.statements.all (cCheckSynthTypesStmt krate bundle minSynth pfLocals)
  let termExprsOk := match blk.terminator with
    | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => true
    | .Switch scrut _ _ => cCheckSynthTypesExpr krate bundle minSynth pfLocals scrut
    | .Intrinsic _ args ret _ =>
      args.all (cCheckSynthTypesExpr krate bundle minSynth pfLocals) &&
      cCheckSynthTypesPlace krate bundle minSynth pfLocals ret
    | .Call _ _ args ret _ _ =>
      args.all (cCheckSynthTypesArg krate bundle minSynth pfLocals) &&
      cCheckSynthTypesPlace krate bundle minSynth pfLocals ret
    | .CallIndirect fnVal _ args ret _ _ =>
      cCheckSynthTypesExpr krate bundle minSynth pfLocals fnVal &&
      args.all (cCheckSynthTypesArg krate bundle minSynth pfLocals) &&
      cCheckSynthTypesPlace krate bundle minSynth pfLocals ret
    | .StartUnwind payload _ => cCheckSynthTypesExpr krate bundle minSynth pfLocals payload
  let termRetOk := match blk.terminator with
    | .Call callee _ _ (.Local l) _ _ =>
      if l ≥ minSynth then
        match cLookupPfLocalTy? pfLocals l with
        | none => false
        | some tyId =>
          let dropUnitOk :=
            !cIsDropCallBlock blocks blk l || cIsUnitPolyTy krate bundle tyId
          let calleeTyOk := match callee with
            | .StaticInitAddr gid =>
              match bundle.polyTypes[tyId]? with
              | some (.RawPtr ptId) =>
                (match cGetGlobalDecl? krate gid with
                 | some gdLlbc =>
                   tyMatchesPolyTyId krate bundle concreteDefaultFuel gdLlbc.ty ptId
                 | none => false) &&
                (match bundle.globals.find? (·.id == gid) with
                 | some gd => cPolyTyIdCompat bundle concreteDefaultFuel ptId gd.ty
                 | none => true)
              | _ => false
            | .Fun fr =>
              if fr.typeArgs.isEmpty && fr.constArgs.isEmpty && fr.traitRefs.isEmpty then
                match bundle.functions.find? (·.id == fr.funId) with
                | some calleeFn =>
                  match calleeFn.locals.find? (·.1 == calleeFn.ret) with
                  | some (_, retTyId) => cPolyTyIdCompat bundle concreteDefaultFuel tyId retTyId
                  | none => false
                | none =>
                  match cGetFunDecl? krate fr.funId with
                  | some calleeFd =>
                    if calleeFd.generics.numTypes == 0 && calleeFd.generics.numConsts == 0 &&
                       calleeFd.generics.numTraitClauses == 0 then
                      tyMatchesPolyTyId krate bundle concreteDefaultFuel calleeFd.signature.output tyId
                    else true
                  | none => true
              else
                match bundle.functions.find? (·.id == fr.funId) with
                | some calleeFn =>
                  match calleeFn.locals.find? (·.1 == calleeFn.ret) with
                  | some (_, retTyId) =>
                    match bundle.polyTypes[retTyId]? with
                    | some (.TypeVar 0 i) =>
                      match fr.typeArgs[i]? with
                      | some argTyId => cPolyTyIdCompat bundle concreteDefaultFuel tyId argTyId
                      | none => true
                    | _ => true
                  | none => true
                | none =>
                  match cGetFunDecl? krate fr.funId with
                  | some calleeFd =>
                    match calleeFd.signature.output with
                    | .TypeVar v =>
                      if v.depth == 0 then
                        match fr.typeArgs[v.id]? with
                        | some argTyId => cPolyTyIdCompat bundle concreteDefaultFuel tyId argTyId
                        | none => true
                      else true
                    | _ => true
                  | none => true
            | .Trait trId methodId _ _ _ _ =>
              !cIsDropTraitCallee krate bundle trId methodId || cIsUnitPolyTy krate bundle tyId
            | .TraitConstInit trId cid =>
              match bundle.traitRefs[trId]? with
              | some (.TraitImpl implId _ [] [] []) =>
                match cGetTraitImpl? krate implId with
                | some timpl =>
                  match timpl.consts.find? (·.1 == cid) with
                  | some (_, gid, _) =>
                    match cGetGlobalDecl? krate gid with
                    | some gd => tyMatchesPolyTyId krate bundle concreteDefaultFuel gd.ty tyId
                    | none => true
                  | none => true
                | none => true
              | _ => true
          dropUnitOk && calleeTyOk
      else true
    | .Intrinsic .PointerExposeProvenance _ (.Local l) _ =>
      if l ≥ minSynth then
        match cLookupPfLocalTy? pfLocals l with
        | some tyId => cIsUsizePolyTy bundle tyId
        | none => false
      else true
    | .CallIndirect (.UnOp (.VTableMethodLookup _) _) .Rust [] (.Local l) _ _ =>
      if l ≥ minSynth then
        match cLookupPfLocalTy? pfLocals l with
        | some tyId =>
          match bundle.polyTypes[tyId]? with
          | some (.VTablePtr _) => true
          | _ => false
        | none => false
      else true
    | _ => true
  stmtsOk && termExprsOk && termRetOk

private def cCountStorageLiveStmts (l : Nat) : List PolyStatement → Nat
  | [] => 0
  | .StorageLive l' :: rest => (if l' == l then 1 else 0) + cCountStorageLiveStmts l rest
  | _ :: rest => cCountStorageLiveStmts l rest

private def cCountStorageLive (blocks : PolyBlockMap) (l : Nat) : Nat :=
  match blocks with
  | [] => 0
  | (_, blk) :: rest => cCountStorageLiveStmts l blk.statements + cCountStorageLive rest l

private def cCountStorageDeadStmts (l : Nat) : List PolyStatement → Nat
  | [] => 0
  | .StorageDead l' :: rest => (if l' == l then 1 else 0) + cCountStorageDeadStmts l rest
  | _ :: rest => cCountStorageDeadStmts l rest

private def cCountStorageDead (blocks : PolyBlockMap) (l : Nat) : Nat :=
  match blocks with
  | [] => 0
  | (_, blk) :: rest => cCountStorageDeadStmts l blk.statements + cCountStorageDead rest l

/-- Block-level hygiene check (`P1-1`, `P1-2`, `P1-3`, `P2-1`):
    1. Declaredness & synthetic local types (`P1-2`): every local ID occurring in `blocks` is
       declared in `pfLocals`, every synthetic local (`≥ minSynthLocal`) has an in-bounds `PolyTyId`,
       and synthetic local definitions/borrows (`.AddrOf`, `.Call`, `PointerExposeProvenance`,
       `VTableMethodLookup`) agree with their declared `PolyTyId` in `pfLocals`.
    2. Borrowed synthetic locals (`P1-1`, `P1-3`, `P2-1`): any synthetic local whose address is taken
       via `.AddrOf` outside `GetMetadata` or a single-use `dropPrecise`/`dropPrecisePacked` call
       argument must have `cCountStorageLive = 1`, `cCountStorageDead = 0`, and its unique
       `.StorageLive` block must not lie on any CFG cycle (`!cBlockOnCycle`).
    3. Single-use drop staging / hoisted const drop args (`P1-3`, `P2-1`): must have
       `cCountStorageLive = 1`, no escaping `.AddrOf`, and bounded `cCountStorageDead`. -/
def concreteBlocksHygiene (krate : Crate) (bundle : PolyBundle)
    (argCount : Nat) (llbcLocals : List LLBCLocal) (pfLocals : List (Nat × PolyTyId))
    (blocks : PolyBlockMap) : Bool :=
  let minSynth := cMinSynthLocalCore argCount llbcLocals
  let blocksNodup := natListNodup (blocks.map Prod.fst)
  let localsNodup := natListNodup (pfLocals.map Prod.fst)
  let declaredOk := (polyBlocksLocalIds blocks).all fun lid =>
    (pfLocals.find? (·.1 == lid)).isSome
  let localBoundsOk := pfLocals.all fun (_, tyId) =>
    tyId < bundle.polyTypes.size
  let synthTypesOk := blocks.all fun (_, blk) =>
    cCheckSynthTypesBlock krate bundle minSynth pfLocals blocks blk
  let borrowedSynths := (cCollectAddrTakenLocalsNonDrop blocks).filter (· ≥ minSynth)
  let dropStaged := cCollectDropPackedStagedLocals blocks minSynth
  let dropDirectHoists := cCollectDropDirectHoistLocals blocks minSynth
  let borrowedOk := borrowedSynths.all fun l =>
    cCountStorageLive blocks l == 1 &&
    cCountStorageDead blocks l == 0 &&
    match blocks.find? fun (_, blk) => cCountStorageLiveStmts l blk.statements > 0 with
    | some (liveBb, _) => !cBlockOnCycle blocks liveBb
    | none => false
  let dropStagedOk := dropStaged.all fun (l, uwOpt, _) =>
    !borrowedSynths.contains l &&
    dropStaged.countP (·.1 == l) == 1 &&
    !(dropDirectHoists.any (·.1 == l)) &&
    cCountStorageLive blocks l == 1 &&
    cCountStorageDead blocks l ≤ (if uwOpt.isSome then 2 else 1)
  let dropDirectOk := dropDirectHoists.all fun (l, uwOpt) =>
    !borrowedSynths.contains l &&
    dropDirectHoists.countP (·.1 == l) == 1 &&
    !(dropStaged.any (·.1 == l)) &&
    cCountStorageLive blocks l == 1 &&
    let siblingStagedExtra := dropStaged.foldl (fun acc (_, stUw?, stAfterOpt) =>
      match stAfterOpt with
      | some stAfterBb =>
        match lookupBlock? blocks stAfterBb with
        | some stAfterBlk =>
          if cCountStorageDeadStmts l stAfterBlk.statements > 0 then
            acc + (if stUw?.isSome then 2 else 1)
          else acc
        | none => acc
      | none => acc) 0
    cCountStorageDead blocks l ≤ (if uwOpt.isSome then 2 else 1) + siblingStagedExtra
  blocksNodup && localsNodup && declaredOk && localBoundsOk && synthTypesOk && borrowedOk && dropStagedOk && dropDirectOk

/-- Concrete, non-vacuous decidable lowering oracle parameterized by `(krate, bundle, fd)`
    with explicit recursion fuel. -/
def concreteDecLoweringOracleWithFuel (krate : Crate) (bundle : PolyBundle) (fd : FunDecl)
    (fuel : Nat) : DecLoweringOracle :=
  let minSynthLocal : Nat := cMinSynthLocal fd
  { stmtLowers := fun argCount s ss =>
      concreteStmtLowers krate bundle fuel argCount s ss minSynthLocal
    stmtSplitLowers := fun argCount s steps postStmts =>
      concreteStmtSplitLowers krate bundle fuel argCount s steps postStmts minSynthLocal
    callLowers := concreteCallLowers krate bundle fuel
    callIndLowers := concreteCallIndLowers krate bundle fuel
    assertLowers := concreteAssertLowers krate bundle fuel
    switchLowers := concreteSwitchLowers krate bundle fuel
    dropLowers := fun place fnPtr dk res =>
      concreteDropLowers krate bundle fuel place fnPtr dk res minSynthLocal
    callWrapLowers := fun c dest steps pre ret post =>
      concreteCallWrapLowers krate bundle fuel c dest steps pre ret post minSynthLocal
    dropPreciseWrapLowers := fun place fnPtr steps tail =>
      concreteDropPreciseWrapLowers krate bundle fuel place fnPtr steps tail minSynthLocal
    dropPackedLowers := fun place fnPtr steps cond cal dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS =>
      concreteDropPackedLowers krate bundle fuel place fnPtr steps cond cal dArg rLoc
        sStmts sArg tLoc dTail sTail uwD uwS minSynthLocal
    hoistSplitLowers := fun s steps =>
      concreteHoistSplitLowers krate bundle fuel s steps minSynthLocal
    localsLowers := concreteLocalsLowers krate bundle fuel
    callFullLowers := fun c dest steps pre callee cc args ret post uwDeads =>
      concreteCallFullLowers krate bundle fuel c dest steps pre callee cc args ret post
        uwDeads minSynthLocal
    callIndFullLowers := fun c dest steps pre fv cc args ret post uwDeads =>
      concreteCallIndFullLowers krate bundle fuel c dest steps pre fv cc args ret post
        uwDeads minSynthLocal
    assertWithStepsLowers := fun data uw steps cond okDeads failStmts =>
      concreteAssertWithStepsLowers krate bundle fuel data uw steps cond
        okDeads failStmts minSynthLocal
    switchWithStepsLowers := fun data branches steps scrut casePairs branchDeads =>
      concreteSwitchWithStepsLowers krate bundle fuel data branches steps scrut casePairs
        branchDeads minSynthLocal
    dropPreciseWithStepsLowers := fun place fnPtr steps sl callee arg retLoc tail uwDeads =>
      concreteDropPreciseWithStepsLowers krate bundle fuel place fnPtr steps sl callee arg
        retLoc tail uwDeads minSynthLocal
    blocksHygiene := concreteBlocksHygiene krate bundle
    stmtLocalsLowers? := some fun pfLocals argCount s ss =>
      concreteStmtLowers krate bundle fuel argCount s ss minSynthLocal (some pfLocals)
    stmtSplitLocalsLowers? := some fun pfLocals argCount s steps postStmts =>
      concreteStmtSplitLowers krate bundle fuel argCount s steps postStmts minSynthLocal (some pfLocals)
    callFullLocalsLowers? := some fun pfLocals c dest steps pre callee cc args ret post uwDeads =>
      concreteCallFullLowers krate bundle fuel c dest steps pre callee cc args ret post
        uwDeads minSynthLocal (some pfLocals)
    callIndFullLocalsLowers? := some fun pfLocals c dest steps pre fv cc args ret post uwDeads =>
      concreteCallIndFullLowers krate bundle fuel c dest steps pre fv cc args ret post
        uwDeads minSynthLocal (some pfLocals)
    assertWithStepsLocalsLowers? := some fun pfLocals data uw steps cond okDeads failStmts =>
      concreteAssertWithStepsLowers krate bundle fuel data uw steps cond
        okDeads failStmts minSynthLocal (some pfLocals)
    switchWithStepsLocalsLowers? := some fun pfLocals data branches steps scrut casePairs branchDeads =>
      concreteSwitchWithStepsLowers krate bundle fuel data branches steps scrut casePairs
        branchDeads minSynthLocal (some pfLocals)
    dropPreciseWithStepsLocalsLowers? := some fun pfLocals place fnPtr steps sl callee arg retLoc tail uwDeads =>
      concreteDropPreciseWithStepsLowers krate bundle fuel place fnPtr steps sl callee arg
        retLoc tail uwDeads minSynthLocal (some pfLocals)
    dropPackedLocalsLowers? := some fun pfLocals place fnPtr steps cond cal dArg rLoc sStmts sArg tLoc dTail sTail uwD uwS =>
      concreteDropPackedLowers krate bundle fuel place fnPtr steps cond cal dArg rLoc
        sStmts sArg tLoc dTail sTail uwD uwS minSynthLocal (some pfLocals) }

/-- Concrete, non-vacuous decidable lowering oracle parameterized by `(krate, bundle, fd)`. -/
def concreteDecLoweringOracle (krate : Crate) (bundle : PolyBundle) (fd : FunDecl) :
    DecLoweringOracle :=
  concreteDecLoweringOracleWithFuel krate bundle fd concreteDefaultFuel

/-- Propositional lift of `concreteDecLoweringOracle`. -/
def concreteLoweringOracle (krate : Crate) (bundle : PolyBundle) (fd : FunDecl) :
    LoweringOracle :=
  (concreteDecLoweringOracle krate bundle fd).toOracle

/-- Concrete translation-validation wrapper checking `fd` lowers to `pf` under
    `concreteDecLoweringOracle krate bundle fd`. -/
def checkConcreteLowersToFun (krate : Crate) (bundle : PolyBundle) (fd : FunDecl)
    (pf : PolyFunction) (cert : LowerCert) : Bool :=
  checkLowersToFun (concreteDecLoweringOracle krate bundle fd) fd pf cert

theorem checkConcreteLowersToFun_sound (krate : Crate) (bundle : PolyBundle) (fd : FunDecl)
    (pf : PolyFunction) (cert : LowerCert)
    (h : checkConcreteLowersToFun krate bundle fd pf cert = true) :
    LowersToFun (concreteLoweringOracle krate bundle fd) fd pf :=
  checkLowersToFun_sound (concreteDecLoweringOracle krate bundle fd) fd pf cert h

/-! ## Section 4: Extraction Lemmas from `concreteLoweringOracle` -/

section ExtractionLemmas

private theorem cLookupPfLocalTy?_mem {pfLocals : List (Nat × PolyTyId)} {loc : Nat} {tyId : PolyTyId}
    (h : cLookupPfLocalTy? pfLocals loc = some tyId) :
    (loc, tyId) ∈ pfLocals := by
  simp only [cLookupPfLocalTy?, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨k, v⟩, hf, rfl⟩
  have hk := List.find?_some hf
  simp only [beq_iff_eq] at hk
  subst hk
  exact List.mem_of_find?_eq_some hf

private theorem concrete_stmtLowers_nop_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount : Nat} {ss : List PolyStatement} {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : concreteStmtLowers krate bundle concreteDefaultFuel argCount .Nop ss
      (cMinSynthLocal fd) pfLocals? = true) :
    ss = [] := by
  simp [concreteStmtLowers] at h
  exact h

theorem concrete_stmtLowers_nop_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {argCount : Nat} {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowersWithLocals pfLocals argCount .Nop ss) :
    ss = [] :=
  concrete_stmtLowers_nop_core (krate := krate) (bundle := bundle) (fd := fd)
    (argCount := argCount) (pfLocals? := some pfLocals) h

theorem concrete_stmtLowers_nop {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount : Nat} {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowers argCount .Nop ss) :
    ss = [] :=
  concrete_stmtLowers_nop_core (krate := krate) (bundle := bundle) (fd := fd)
    (argCount := argCount) (pfLocals? := none) h

private theorem concrete_stmtLowers_storageLive_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount loc : Nat} {ss : List PolyStatement} {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : concreteStmtLowers krate bundle concreteDefaultFuel argCount (.StorageLive loc) ss
      (cMinSynthLocal fd) pfLocals? = true) :
    (if loc == 0 || loc ≤ argCount then ss = [] else ss = [.StorageLive loc]) := by
  simp only [concreteStmtLowers] at h
  split at h
  · rename_i hskip
    simp only [hskip, ↓reduceIte]
    exact List.isEmpty_iff.mp h
  · rename_i hkeep
    simp only [hkeep]
    cases ss with
    | nil => simp [polyStmtListEqb] at h
    | cons st tl =>
      cases tl with
      | cons => simp [polyStmtListEqb] at h
      | nil =>
        cases st <;> simp [polyStmtListEqb, polyStmtEqb] at h
        subst h
        rfl

theorem concrete_stmtLowers_storageLive_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {argCount loc : Nat} {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowersWithLocals pfLocals argCount
      (.StorageLive loc) ss) :
    (if loc == 0 || loc ≤ argCount then ss = [] else ss = [.StorageLive loc]) :=
  concrete_stmtLowers_storageLive_core (krate := krate) (bundle := bundle) (fd := fd)
    (pfLocals? := some pfLocals) h

theorem concrete_stmtLowers_storageLive {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount loc : Nat} {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowers argCount (.StorageLive loc) ss) :
    (if loc == 0 || loc ≤ argCount then ss = [] else ss = [.StorageLive loc]) :=
  concrete_stmtLowers_storageLive_core (krate := krate) (bundle := bundle) (fd := fd)
    (pfLocals? := none) h

private theorem concrete_stmtLowers_storageDead_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount loc : Nat} {ss : List PolyStatement} {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : concreteStmtLowers krate bundle concreteDefaultFuel argCount (.StorageDead loc) ss
      (cMinSynthLocal fd) pfLocals? = true) :
    (if loc == 0 || loc ≤ argCount then ss = [] else ss = [.StorageDead loc]) := by
  simp only [concreteStmtLowers] at h
  split at h
  · rename_i hskip
    simp only [hskip, ↓reduceIte]
    exact List.isEmpty_iff.mp h
  · rename_i hkeep
    simp only [hkeep]
    cases ss with
    | nil => simp [polyStmtListEqb] at h
    | cons st tl =>
      cases tl with
      | cons => simp [polyStmtListEqb] at h
      | nil =>
        cases st <;> simp [polyStmtListEqb, polyStmtEqb] at h
        subst h
        rfl

theorem concrete_stmtLowers_storageDead_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {argCount loc : Nat} {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowersWithLocals pfLocals argCount
      (.StorageDead loc) ss) :
    (if loc == 0 || loc ≤ argCount then ss = [] else ss = [.StorageDead loc]) :=
  concrete_stmtLowers_storageDead_core (krate := krate) (bundle := bundle) (fd := fd)
    (pfLocals? := some pfLocals) h

theorem concrete_stmtLowers_storageDead {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount loc : Nat} {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowers argCount (.StorageDead loc) ss) :
    (if loc == 0 || loc ≤ argCount then ss = [] else ss = [.StorageDead loc]) :=
  concrete_stmtLowers_storageDead_core (krate := krate) (bundle := bundle) (fd := fd)
    (pfLocals? := none) h

private theorem concrete_stmtLowers_setDiscriminant_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount : Nat} {dest : LLBCPlace} {vid : VariantId} {ss : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : concreteStmtLowers krate bundle concreteDefaultFuel argCount (.SetDiscriminant dest vid) ss
      (cMinSynthLocal fd) pfLocals? = true) :
    ∃ ref pp, dest.ty = .Adt ref ∧
      placeMatchesPoly krate bundle concreteDefaultFuel dest pp = true ∧
      ss = [.SetDiscriminant pp ref.id vid] := by
  simp only [concreteStmtLowers] at h
  cases hty : dest.ty <;> simp [hty] at h
  case Adt ref =>
    cases ss with
    | nil => simp at h
    | cons st tl =>
      cases tl with
      | cons => simp at h
      | nil =>
        cases st <;> simp at h
        case SetDiscriminant pp adtId pvid =>
          rcases h with ⟨⟨rfl, rfl⟩, hp⟩
          exact ⟨ref, pp, rfl, hp, rfl⟩

theorem concrete_stmtLowers_setDiscriminant_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {argCount : Nat} {dest : LLBCPlace} {vid : VariantId}
    {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowersWithLocals pfLocals argCount
      (.SetDiscriminant dest vid) ss) :
    ∃ ref pp, dest.ty = .Adt ref ∧
      placeMatchesPoly krate bundle concreteDefaultFuel dest pp = true ∧
      ss = [.SetDiscriminant pp ref.id vid] :=
  concrete_stmtLowers_setDiscriminant_core (fd := fd) (argCount := argCount) (pfLocals? := some pfLocals) h

theorem concrete_stmtLowers_setDiscriminant {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount : Nat} {dest : LLBCPlace} {vid : VariantId} {ss : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtLowers argCount
      (.SetDiscriminant dest vid) ss) :
    ∃ ref pp, dest.ty = .Adt ref ∧
      placeMatchesPoly krate bundle concreteDefaultFuel dest pp = true ∧
      ss = [.SetDiscriminant pp ref.id vid] :=
  concrete_stmtLowers_setDiscriminant_core (fd := fd) (argCount := argCount) (pfLocals? := none) h

private theorem concrete_stmtLowers_assign_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount : Nat} {dest : LLBCPlace} {rval : Rvalue} {ss : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (hnonBox : (match rval with
      | .Aggregate (.Adt _ none none) _ => cIsLoweredBoxTy krate dest.ty
      | _ => false) = false)
    (h : concreteStmtLowers krate bundle concreteDefaultFuel argCount (.Assign dest rval) ss
      (cMinSynthLocal fd) pfLocals? = true) :
    ∃ d r rest,
      ss = .Assign d r :: rest ∧
      placeMatchesPoly krate bundle concreteDefaultFuel dest d = true ∧
      rvalueMatchesPoly krate bundle concreteDefaultFuel rval dest.ty r = true ∧
      (rest = [] ∨ rest = [.Validate d false]) := by
  simp only [concreteStmtLowers] at h
  rw [hnonBox] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases ss with
  | nil => simp at h
  | cons st rest =>
    cases st <;> simp at h
    case Assign d r =>
      rcases h with ⟨⟨hd, hr⟩, hret⟩
      refine ⟨d, r, rest, rfl, hd, hr, ?_⟩
      cases rest with
      | nil => exact Or.inl rfl
      | cons s2 tl2 =>
        cases tl2 with
        | cons => simp [cCheckRetagValidate] at hret
        | nil =>
          cases s2 with
          | Validate p b =>
            cases b with
            | false =>
              simp only [cCheckRetagValidate, Bool.and_eq_true] at hret
              have hpd : p = d := polyPlaceEqb_eq hret.2
              subst hpd
              exact Or.inr rfl
            | true => simp [cCheckRetagValidate] at hret
          | _ => simp [cCheckRetagValidate] at hret

theorem concrete_stmtLowers_assign_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {argCount : Nat} {dest : LLBCPlace} {rval : Rvalue}
    {ss : List PolyStatement}
    (hnonBox : (match rval with
      | .Aggregate (.Adt _ none none) _ => cIsLoweredBoxTy krate dest.ty
      | _ => false) = false)
    (h : (concreteLoweringOracle krate bundle fd).stmtLowersWithLocals pfLocals argCount
      (.Assign dest rval) ss) :
    ∃ d r rest,
      ss = .Assign d r :: rest ∧
      placeMatchesPoly krate bundle concreteDefaultFuel dest d = true ∧
      rvalueMatchesPoly krate bundle concreteDefaultFuel rval dest.ty r = true ∧
      (rest = [] ∨ rest = [.Validate d false]) :=
  concrete_stmtLowers_assign_core (argCount := argCount) (pfLocals? := some pfLocals) hnonBox h

theorem concrete_stmtLowers_assign {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount : Nat} {dest : LLBCPlace} {rval : Rvalue} {ss : List PolyStatement}
    (hnonBox : (match rval with
      | .Aggregate (.Adt _ none none) _ => cIsLoweredBoxTy krate dest.ty
      | _ => false) = false)
    (h : (concreteLoweringOracle krate bundle fd).stmtLowers argCount
      (.Assign dest rval) ss) :
    ∃ d r rest,
      ss = .Assign d r :: rest ∧
      placeMatchesPoly krate bundle concreteDefaultFuel dest d = true ∧
      rvalueMatchesPoly krate bundle concreteDefaultFuel rval dest.ty r = true ∧
      (rest = [] ∨ rest = [.Validate d false]) :=
  concrete_stmtLowers_assign_core (argCount := argCount) (pfLocals? := none) hnonBox h

theorem concrete_stmtLowers_boxAssign_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {argCount : Nat} {dest : LLBCPlace}
    {ref : TypeDeclRef} {ops : List Operand} {ss : List PolyStatement}
    (hbox : cIsLoweredBoxTy krate dest.ty = true)
    (h : (concreteLoweringOracle krate bundle fd).stmtLowersWithLocals pfLocals argCount
      (.Assign dest (.Aggregate (.Adt ref none none) ops)) ss) :
    cCheckBoxAggregateStmts krate bundle concreteDefaultFuel [] dest ops ss
      (cMinSynthLocal fd) [] (some pfLocals) = true := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, LoweringOracle.stmtLowersWithLocals,
    concreteStmtLowers, hbox] at h
  exact h

theorem concrete_stmtLowers_boxAssign {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {argCount : Nat} {dest : LLBCPlace} {ref : TypeDeclRef} {ops : List Operand}
    {ss : List PolyStatement}
    (hbox : cIsLoweredBoxTy krate dest.ty = true)
    (h : (concreteLoweringOracle krate bundle fd).stmtLowers argCount
      (.Assign dest (.Aggregate (.Adt ref none none) ops)) ss) :
    cCheckBoxAggregateStmts krate bundle concreteDefaultFuel [] dest ops ss (cMinSynthLocal fd) = true := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, concreteStmtLowers, hbox] at h
  exact h

theorem concrete_localsLowers_mem {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {sbLocals : List LLBCLocal} {pfLocals : List (Nat × PolyTyId)} {loc : LLBCLocal}
    (hmem : loc ∈ sbLocals)
    (h : (concreteLoweringOracle krate bundle fd).localsLowers sbLocals pfLocals) :
    ∃ tyId, (loc.index, tyId) ∈ pfLocals ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel loc.ty tyId = true := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, concreteLocalsLowers, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨hfind, hall⟩ := h loc hmem
  cases hf : pfLocals.find? (fun x => x.1 == loc.index) with
  | none => rw [hf] at hfind; simp at hfind
  | some p =>
    rcases p with ⟨idx, tyId⟩
    have hmemP : (idx, tyId) ∈ pfLocals := List.mem_of_find?_eq_some hf
    have hf' := List.find?_some hf
    simp only [beq_iff_eq] at hf'
    subst hf'
    have hty := hall (loc.index, tyId) hmemP
    simp only [bne_self_eq_false, Bool.false_or] at hty
    exact ⟨tyId, hmemP, hty⟩

private theorem cSplitLast?_append {α : Type} :
    ∀ {xs ys : List α} {x : α}, cSplitLast? xs = some (ys, x) → xs = ys ++ [x]
  | [], _, _, h => by simp [cSplitLast?] at h
  | [a], ys, x, h => by
    simp only [cSplitLast?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | a :: b :: rest, ys, x, h => by
    simp only [cSplitLast?] at h
    cases hs : cSplitLast? (b :: rest) with
    | none => rw [hs] at h; simp at h
    | some p =>
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := cSplitLast?_append hs
      simp [ih]

theorem concrete_hoistSplitLowers_spec {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {s : LLBCStmt} {steps : List (List PolyStatement × PolyTerminator)}
    (h : (concreteLoweringOracle krate bundle fd).hoistSplitLowers s steps) :
    ∃ hoistTmps,
      cCheckHoistSteps krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) = some hoistTmps := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, concreteHoistSplitLowers] at h
  cases hc : cCheckHoistSteps krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) with
  | none => rw [hc] at h; simp at h
  | some hoistTmps => exact ⟨hoistTmps, rfl⟩

private theorem concrete_stmtSplitLowers_ptrExpose_usize_core {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {argCount : Nat} {dest : LLBCPlace} {op : Operand}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (hty : dest.ty = .Scalar (.Integer (.Unsigned .Usize)))
    (h : concreteStmtSplitLowers krate bundle concreteDefaultFuel argCount
      (.Assign dest (.UnaryOp (.Cast (.Other "PtrExposeProvenance")) op)) steps postStmts
      (cMinSynthLocal fd) pfLocals? = true) :
    ∃ hoistSteps preStmts arg ret nextBb hoistState availState,
      steps = hoistSteps ++ [(preStmts, .Intrinsic .PointerExposeProvenance [arg] ret (some nextBb))] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts pfLocals? = some availState ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op arg = true ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel availState.avail dest ret = true ∧
      cHoistStateUsedOk availState (cPolyExprLocalsUsed arg ++ cPolyPlaceLocalsUsed ret) = true ∧
      isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts = true ∧
      cAllLiveFreed availState.avail postStmts = true := by
  simp only [concreteStmtSplitLowers] at h
  cases hsp : cSplitLast? steps with
  | none => rw [hsp] at h; simp at h
  | some p =>
    rcases p with ⟨hoistSteps, ⟨preStmts, term⟩⟩
    rw [hsp] at h
    cases term <;> try (simp at h; done)
    case Intrinsic iop args ret nextOpt =>
      cases iop <;> try (simp at h; done)
      cases args with
      | nil => simp at h
      | cons arg argsTl =>
        cases argsTl with
        | cons => simp at h
        | nil =>
          cases nextOpt with
          | none => simp at h
          | some nextBb =>
            dsimp only at h
            cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) pfLocals? with
            | none => rw [hchk] at h; simp at h
            | some hoistState =>
              rw [hchk] at h
              rcases dest with ⟨dk, dty⟩
              dsimp only at hty
              subst hty
              dsimp only at h
              cases hprep : cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts pfLocals? with
              | none => rw [hprep] at h; simp at h
              | some availState =>
                rw [hprep] at h
                simp only [Bool.and_eq_true] at h
                rcases h with ⟨⟨⟨⟨harg, hret⟩, hused⟩, hpost⟩, hfreed⟩
                exact ⟨hoistSteps, preStmts, arg, ret, nextBb, hoistState, availState,
                  cSplitLast?_append hsp, hchk, hprep, harg, hret, hused, hpost, hfreed⟩

theorem concrete_stmtSplitLowers_ptrExpose_usize_withLocals {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {pfLocals : List (Nat × PolyTyId)} {argCount : Nat} {dest : LLBCPlace} {op : Operand}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    (hty : dest.ty = .Scalar (.Integer (.Unsigned .Usize)))
    (h : (concreteLoweringOracle krate bundle fd).stmtSplitLowersWithLocals pfLocals argCount
      (.Assign dest (.UnaryOp (.Cast (.Other "PtrExposeProvenance")) op)) steps postStmts) :
    ∃ hoistSteps preStmts arg ret nextBb hoistState availState,
      steps = hoistSteps ++ [(preStmts, .Intrinsic .PointerExposeProvenance [arg] ret (some nextBb))] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts (some pfLocals) = some availState ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op arg = true ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel availState.avail dest ret = true ∧
      cHoistStateUsedOk availState (cPolyExprLocalsUsed arg ++ cPolyPlaceLocalsUsed ret) = true ∧
      isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts = true ∧
      cAllLiveFreed availState.avail postStmts = true :=
  concrete_stmtSplitLowers_ptrExpose_usize_core (argCount := argCount) (pfLocals? := some pfLocals) hty h

theorem concrete_stmtSplitLowers_ptrExpose_usize {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {argCount : Nat} {dest : LLBCPlace} {op : Operand}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    (hty : dest.ty = .Scalar (.Integer (.Unsigned .Usize)))
    (h : (concreteLoweringOracle krate bundle fd).stmtSplitLowers argCount
      (.Assign dest (.UnaryOp (.Cast (.Other "PtrExposeProvenance")) op)) steps postStmts) :
    ∃ hoistSteps preStmts arg ret nextBb hoistState availState,
      steps = hoistSteps ++ [(preStmts, .Intrinsic .PointerExposeProvenance [arg] ret (some nextBb))] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) = some hoistState ∧
      cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts = some availState ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op arg = true ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel availState.avail dest ret = true ∧
      cHoistStateUsedOk availState (cPolyExprLocalsUsed arg ++ cPolyPlaceLocalsUsed ret) = true ∧
      isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts = true ∧
      cAllLiveFreed availState.avail postStmts = true :=
  concrete_stmtSplitLowers_ptrExpose_usize_core (argCount := argCount) (pfLocals? := none) hty h

private theorem concrete_stmtSplitLowers_ptrWithExposed_core {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {argCount : Nat} {dest : LLBCPlace} {op : Operand}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : concreteStmtSplitLowers krate bundle concreteDefaultFuel argCount
      (.Assign dest (.UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) op)) steps postStmts
      (cMinSynthLocal fd) pfLocals? = true) :
    ∃ hoistSteps preStmts arg ret nextBb hoistState availState,
      steps = hoistSteps ++ [(preStmts, .Intrinsic .PointerWithExposedProvenance [arg] ret (some nextBb))] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts pfLocals? = some availState ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel availState.avail dest ret = true ∧
      cHoistStateUsedOk availState (cPolyPlaceLocalsUsed ret ++ cPolyExprLocalsUsed arg) = true ∧
      isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts = true ∧
      cAllLiveFreed availState.avail postStmts = true ∧
      (match cOperandTy op with
       | .Scalar (.Integer (.Unsigned .Usize)) =>
         operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op arg = true
       | .Scalar (.Integer _) =>
         ∃ rawArg,
           arg = .UnOp (.Cast (.IntToInt { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ })) rawArg ∧
           operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op rawArg = true
       | _ => False) := by
  simp only [concreteStmtSplitLowers] at h
  cases hsp : cSplitLast? steps with
  | none => rw [hsp] at h; simp at h
  | some p =>
    rcases p with ⟨hoistSteps, ⟨preStmts, term⟩⟩
    rw [hsp] at h
    cases term <;> try (simp at h; done)
    case Intrinsic iop args ret nextOpt =>
      cases iop <;> try (simp at h; done)
      cases args with
      | nil => simp at h
      | cons arg argsTl =>
        cases argsTl with
        | cons => simp at h
        | nil =>
          cases nextOpt with
          | none => simp at h
          | some nextBb =>
            dsimp only at h
            cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) pfLocals? with
            | none => rw [hchk] at h; simp at h
            | some hoistState =>
              rw [hchk] at h; dsimp only at h
              cases hprep : cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts pfLocals? with
              | none => rw [hprep] at h; simp at h
              | some availState =>
                rw [hprep] at h; dsimp only at h
                simp only [Bool.and_eq_true] at h
                rcases h with ⟨⟨⟨⟨hret, hused⟩, hpost⟩, hfreed⟩, harg⟩
                refine ⟨hoistSteps, preStmts, arg, ret, nextBb, hoistState, availState,
                  cSplitLast?_append hsp, hchk, hprep, hret, hused, hpost, hfreed, ?_⟩
                cases hty : cOperandTy op <;> simp [hty] at harg ⊢
                case Scalar sty =>
                  cases sty with
                  | Bool | Char | Float _ => simp at harg
                  | Integer it =>
                    cases it with
                    | Unsigned us =>
                      cases us <;> simp at harg ⊢
                      · exact harg
                      all_goals
                        (cases arg <;> try (simp at harg; done)
                         case UnOp uop rawArg =>
                           cases uop <;> try (simp at harg; done)
                           case Cast ck =>
                             cases ck <;> try (simp at harg; done)
                             case IntToInt mt =>
                               simp only [Bool.and_eq_true] at harg
                               exact ⟨rawArg, by rw [intType_beq_eq harg.1], harg.2⟩)
                    | Signed =>
                      simp at harg ⊢
                      cases arg <;> try (simp at harg; done)
                      case UnOp uop rawArg =>
                        cases uop <;> try (simp at harg; done)
                        case Cast ck =>
                          cases ck <;> try (simp at harg; done)
                          case IntToInt mt =>
                            simp only [Bool.and_eq_true] at harg
                            exact ⟨rawArg, by rw [intType_beq_eq harg.1], harg.2⟩

theorem concrete_stmtSplitLowers_ptrWithExposed_withLocals {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {pfLocals : List (Nat × PolyTyId)} {argCount : Nat} {dest : LLBCPlace} {op : Operand}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtSplitLowersWithLocals pfLocals argCount
      (.Assign dest (.UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) op)) steps postStmts) :
    ∃ hoistSteps preStmts arg ret nextBb hoistState availState,
      steps = hoistSteps ++ [(preStmts, .Intrinsic .PointerWithExposedProvenance [arg] ret (some nextBb))] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts (some pfLocals) = some availState ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel availState.avail dest ret = true ∧
      cHoistStateUsedOk availState (cPolyPlaceLocalsUsed ret ++ cPolyExprLocalsUsed arg) = true ∧
      isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts = true ∧
      cAllLiveFreed availState.avail postStmts = true ∧
      (match cOperandTy op with
       | .Scalar (.Integer (.Unsigned .Usize)) =>
         operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op arg = true
       | .Scalar (.Integer _) =>
         ∃ rawArg,
           arg = .UnOp (.Cast (.IntToInt { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ })) rawArg ∧
           operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op rawArg = true
       | _ => False) :=
  concrete_stmtSplitLowers_ptrWithExposed_core (argCount := argCount) (pfLocals? := some pfLocals) h

theorem concrete_stmtSplitLowers_ptrWithExposed {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {argCount : Nat} {dest : LLBCPlace} {op : Operand}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).stmtSplitLowers argCount
      (.Assign dest (.UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) op)) steps postStmts) :
    ∃ hoistSteps preStmts arg ret nextBb hoistState availState,
      steps = hoistSteps ++ [(preStmts, .Intrinsic .PointerWithExposedProvenance [arg] ret (some nextBb))] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) = some hoistState ∧
      cStepHoistPrepCore krate bundle concreteDefaultFuel (cMinSynthLocal fd) hoistState preStmts = some availState ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel availState.avail dest ret = true ∧
      cHoistStateUsedOk availState (cPolyPlaceLocalsUsed ret ++ cPolyExprLocalsUsed arg) = true ∧
      isStorageDeadListOf (cHoistEnvLocals availState.avail) postStmts = true ∧
      cAllLiveFreed availState.avail postStmts = true ∧
      (match cOperandTy op with
       | .Scalar (.Integer (.Unsigned .Usize)) =>
         operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op arg = true
       | .Scalar (.Integer _) =>
         ∃ rawArg,
           arg = .UnOp (.Cast (.IntToInt { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ })) rawArg ∧
           operandMatchesPolyH krate bundle concreteDefaultFuel availState.avail op rawArg = true
       | _ => False) :=
  concrete_stmtSplitLowers_ptrWithExposed_core (argCount := argCount) (pfLocals? := none) h

private theorem concrete_stmtSplitLowers_assign_core {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {argCount : Nat} {dest : LLBCPlace} {rval : Rvalue}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (hnonPtr : match rval with
      | .UnaryOp (.Cast (.Other "PtrExposeProvenance")) _ => False
      | .UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) _ => False
      | _ => True)
    (h : concreteStmtSplitLowers krate bundle concreteDefaultFuel argCount (.Assign dest rval)
      steps postStmts (cMinSynthLocal fd) pfLocals? = true) :
    concreteStmtSplitLowers krate bundle concreteDefaultFuel argCount (.Assign dest rval)
      steps postStmts (cMinSynthLocal fd) pfLocals? = true ∧ steps ≠ [] := by
  refine ⟨h, ?_⟩
  intro hnil
  subst hnil
  simp only [concreteStmtSplitLowers] at h
  cases rval with
  | UnaryOp uop _ =>
    cases uop with
    | Cast ck =>
      cases ck with
      | Other tag =>
        by_cases h1 : tag = "PtrExposeProvenance"
        · subst h1; exact hnonPtr
        · by_cases h2 : tag = "PtrWithExposedProvenance"
          · subst h2; exact hnonPtr
          · simp [h1, h2] at h
      | _ => simp at h
    | _ => simp at h
  | _ => simp at h

theorem concrete_stmtSplitLowers_assign_withLocals {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {pfLocals : List (Nat × PolyTyId)} {argCount : Nat}
    {dest : LLBCPlace} {rval : Rvalue}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    (hnonPtr : match rval with
      | .UnaryOp (.Cast (.Other "PtrExposeProvenance")) _ => False
      | .UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) _ => False
      | _ => True)
    (h : (concreteLoweringOracle krate bundle fd).stmtSplitLowersWithLocals pfLocals argCount
      (.Assign dest rval) steps postStmts) :
    concreteStmtSplitLowers krate bundle concreteDefaultFuel argCount (.Assign dest rval)
      steps postStmts (cMinSynthLocal fd) (some pfLocals) = true ∧ steps ≠ [] :=
  concrete_stmtSplitLowers_assign_core hnonPtr h

theorem concrete_stmtSplitLowers_assign {krate : Crate} {bundle : PolyBundle}
    {fd : FunDecl} {argCount : Nat} {dest : LLBCPlace} {rval : Rvalue}
    {steps : List (List PolyStatement × PolyTerminator)} {postStmts : List PolyStatement}
    (hnonPtr : match rval with
      | .UnaryOp (.Cast (.Other "PtrExposeProvenance")) _ => False
      | .UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) _ => False
      | _ => True)
    (h : (concreteLoweringOracle krate bundle fd).stmtSplitLowers argCount
      (.Assign dest rval) steps postStmts) :
    concreteStmtSplitLowers krate bundle concreteDefaultFuel argCount (.Assign dest rval)
      steps postStmts (cMinSynthLocal fd) = true ∧ steps ≠ [] :=
  concrete_stmtSplitLowers_assign_core hnonPtr h

theorem concrete_callIndLowers_move {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace} {fnPlace : LLBCPlace}
    {fnVal : PolyValueExpr} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {retPlace : PolyPlaceExpr}
    (hfunc : c.func = .Move fnPlace)
    (hunp : placePackedMinAlignTotal? krate bundle.targetTriple dest = none)
    (h : (concreteLoweringOracle krate bundle fd).callIndLowers c dest fnVal cc args retPlace) :
    ∃ pp,
      fnVal = .Load pp ∧
      placeMatchesPoly krate bundle concreteDefaultFuel fnPlace pp = true ∧
      (match fnPlace.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
      (match fnPlace.ty, c.args with
       | .FnPtr _ (some dstRecvTy), arg0 :: _ =>
         cFindDynLeafPath? krate (cOperandTy arg0) dstRecvTy 16 = none
       | _, _ => True) ∧
      cCallArgsMatchPoly krate bundle concreteDefaultFuel c.args args = true ∧
      placeMatchesPoly krate bundle concreteDefaultFuel dest retPlace = true := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, concreteCallIndLowers, hfunc, hunp] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hfn, hargs⟩, _⟩, hret⟩
  cases fnVal <;> try (simp at hfn; done)
  case Load pp =>
    rcases hfn with ⟨⟨habi, hpp⟩, hnoUp⟩
    refine ⟨pp, rfl, hpp, ?_, ?_, hargs, hret⟩
    · cases hty : fnPlace.ty <;> simp [hty] at habi
      case FnPtr abi _ => exact habi
      all_goals (cases cc <;> first | rfl | exact absurd habi (by decide))
    · cases hty : fnPlace.ty with
      | FnPtr abi recv? =>
        cases recv? with
        | none => trivial
        | some dstRecvTy =>
          cases hca : c.args with
          | nil => trivial
          | cons arg0 arest =>
            simp only [hty, hca, Option.isNone_iff_eq_none] at hnoUp
            exact hnoUp
      | _ => trivial

theorem concrete_callIndLowers_const {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace} {fnConst : ConstExpr}
    {fnVal : PolyValueExpr} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {retPlace : PolyPlaceExpr}
    (hfunc : c.func = .Const fnConst)
    (hunp : placePackedMinAlignTotal? krate bundle.targetTriple dest = none)
    (h : (concreteLoweringOracle krate bundle fd).callIndLowers c dest fnVal cc args retPlace) :
    (match fnConst.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
    operandMatchesPoly krate bundle concreteDefaultFuel (.Const fnConst) fnVal = true ∧
    cCallArgsMatchPoly krate bundle concreteDefaultFuel c.args args = true ∧
    placeMatchesPoly krate bundle concreteDefaultFuel dest retPlace = true := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, concreteCallIndLowers, hfunc, hunp] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hfn, hargs⟩, _⟩, hret⟩
  rcases hfn with ⟨habi, hval⟩
  refine ⟨?_, hval, hargs, hret⟩
  cases hty : fnConst.ty <;> simp [hty] at habi
  case FnPtr abi _ => exact habi
  all_goals (cases cc <;> first | rfl | exact absurd habi (by decide))

theorem concreteCallPostOk_unpack {krate : Crate} {bundle : PolyBundle} {fuel : Nat}
    {dest : LLBCPlace} {retPlace : PolyPlaceExpr} {info : CallPreInfo}
    {postStmts : List PolyStatement}
    (h : concreteCallPostOk krate bundle fuel dest retPlace info postStmts = true) :
    let allowedDeads := info.preDeadTmps ++ cHoistEnvLocals info.availTmps
    let checkDeads := fun deads =>
      isStorageDeadListOf allowedDeads deads = true ∧
      (∀ t ∈ info.preDeadTmps, ∃ st ∈ deads, st = .StorageDead t) ∧
      cAllLiveFreed info.availTmps deads = true
    (match placePackedMinAlignTotal? krate bundle.targetTriple dest with
     | some _ =>
       ∃ retTmp d deads,
         retPlace = .Local retTmp ∧
         placeMatchesPolyH krate bundle fuel info.availTmps dest d = true ∧
         checkDeads deads ∧
         (if !cTyDefinitelyNoRetag krate dest.ty 12 then
            postStmts = .Validate (.Local retTmp) false :: .Assign d (.Load (.Local retTmp)) :: .StorageDead retTmp :: deads
          else
            postStmts = .Assign d (.Load (.Local retTmp)) :: .StorageDead retTmp :: deads)
     | none =>
       if !cTyDefinitelyNoRetag krate dest.ty 12 then
         ∃ d deads,
           postStmts = .Validate d false :: deads ∧
           placeMatchesPolyH krate bundle fuel info.availTmps dest d = true ∧
           checkDeads deads
       else
         checkDeads postStmts) := by
  unfold concreteCallPostOk at h
  dsimp only at h
  have mkCheckDeads : ∀ deads,
      isStorageDeadListOf (info.preDeadTmps ++ cHoistEnvLocals info.availTmps) deads = true →
      (info.preDeadTmps.all fun t => deads.any fun st => match st with | .StorageDead l => l == t | _ => false) = true →
      cAllLiveFreed info.availTmps deads = true →
      isStorageDeadListOf (info.preDeadTmps ++ cHoistEnvLocals info.availTmps) deads = true ∧
      (∀ t ∈ info.preDeadTmps, ∃ st ∈ deads, st = .StorageDead t) ∧
      cAllLiveFreed info.availTmps deads = true := by
    intro deads hcd1 hcd2 hcd3
    simp only [List.all_eq_true, List.any_eq_true] at hcd2
    refine ⟨hcd1, fun t ht => ?_, hcd3⟩
    obtain ⟨st, hst, hm⟩ := hcd2 t ht
    cases st <;> simp at hm
    case StorageDead l => subst hm; exact ⟨.StorageDead l, hst, rfl⟩
  cases hpack : placePackedMinAlignTotal? krate bundle.targetTriple dest with
  | some packN =>
    simp only [hpack, Option.isSome_some, ↓reduceIte] at h
    cases retPlace with
    | Local retTmp =>
      dsimp only at h
      by_cases hret : (!cTyDefinitelyNoRetag krate dest.ty 12) = true
      · simp only [hret, ↓reduceIte] at h ⊢
        cases postStmts with
        | nil => simp at h
        | cons s0 rest0 =>
          cases s0 <;> try (simp at h; done)
          case Validate p0 b0 =>
            cases b0 with
            | true => simp at h
            | false =>
              cases p0 <;> try (simp at h; done)
              case Local r0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at h
                rcases h with ⟨hr0, htail⟩
                subst hr0
                cases rest0 with
                | nil => simp at htail
                | cons s1 rest1 =>
                  cases s1 <;> try (simp at htail; done)
                  case Assign d v =>
                    cases v <;> try (simp at htail; done)
                    case Load pl =>
                      cases pl <;> try (simp at htail; done)
                      case Local r1 =>
                        cases rest1 with
                        | nil => simp at htail
                        | cons s2 deads =>
                          cases s2 <;> try (simp at htail; done)
                          case StorageDead r2 =>
                            simp only [Bool.and_eq_true, beq_iff_eq] at htail
                            rcases htail with ⟨⟨⟨hr1, hr2⟩, hd⟩, ⟨hcd1, hcd2⟩, hcd3⟩
                            rw [hr1, hr2]
                            exact ⟨r0, d, deads, rfl, hd, mkCheckDeads deads hcd1 hcd2 hcd3, rfl⟩
      · simp only [hret, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases postStmts with
        | nil => simp at h
        | cons s1 rest1 =>
          cases s1 <;> try (simp at h; done)
          case Assign d v =>
            cases v <;> try (simp at h; done)
            case Load pl =>
              cases pl <;> try (simp at h; done)
              case Local r1 =>
                cases rest1 with
                | nil => simp at h
                | cons s2 deads =>
                  cases s2 <;> try (simp at h; done)
                  case StorageDead r2 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at h
                    rcases h with ⟨⟨⟨hr1, hr2⟩, hd⟩, ⟨hcd1, hcd2⟩, hcd3⟩
                    rw [hr1, hr2]
                    exact ⟨retTmp, d, deads, rfl, hd, mkCheckDeads deads hcd1 hcd2 hcd3, rfl⟩
    | _ => simp at h
  | none =>
    simp only [hpack, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hret : (!cTyDefinitelyNoRetag krate dest.ty 12) = true
    · simp only [hret, ↓reduceIte] at h ⊢
      cases postStmts with
      | nil => simp at h
      | cons s0 deads =>
        cases s0 <;> try (simp at h; done)
        case Validate d b0 =>
          cases b0 with
          | true => simp at h
          | false =>
            simp only [Bool.and_eq_true] at h
            exact ⟨d, deads, rfl, h.1, mkCheckDeads deads h.2.1.1 h.2.1.2 h.2.2⟩
    · simp only [hret, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [Bool.and_eq_true] at h
      exact mkCheckDeads postStmts h.1.1 h.1.2 h.2

theorem concrete_callWrapLowers_spec {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace}
    {steps : List (List PolyStatement × PolyTerminator)}
    {preStmts : List PolyStatement} {retPlace : PolyPlaceExpr} {postStmts : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).callWrapLowers
      c dest steps preStmts retPlace postStmts) :
    ∃ hoistSteps vtSteps hoistState info,
      cSplitCallHoistAndVtSteps steps = (hoistSteps, vtSteps) ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) = some hoistState ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace
        hoistState vtSteps preStmts (cMinSynthLocal fd) = some info ∧
      concreteCallPostOk krate bundle concreteDefaultFuel dest retPlace info postStmts = true := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel] at h
  unfold concreteCallWrapLowers at h
  cases hs : cSplitCallHoistAndVtSteps steps with
  | mk hoistSteps vtSteps =>
    rw [hs] at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) with
    | none => rw [hchk] at h2; simp at h2
    | some hoistState =>
      rw [hchk] at h2
      dsimp only at h2
      cases hpre : cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace
          hoistState vtSteps preStmts (cMinSynthLocal fd) with
      | none => rw [hpre] at h2; simp at h2
      | some info =>
        rw [hpre] at h2
        exact ⟨hoistSteps, vtSteps, hoistState, info, rfl, hchk, hpre, h2⟩

private theorem concrete_callFullLowers_regular_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace} {fp : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {preStmts : List PolyStatement} {callee : PolyCallee} {cc : CallingConvention}
    {args : List PolyArgumentExpr} {retPlace : PolyPlaceExpr} {postStmts uwDeads : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (hfunc : c.func = .Regular fp)
    (h : concreteCallFullLowers krate bundle concreteDefaultFuel c dest steps preStmts callee cc
      args retPlace postStmts uwDeads (cMinSynthLocal fd) pfLocals? = true) :
    ∃ hoistState info,
      (cSplitCallHoistAndVtSteps steps).2 = [] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel (cSplitCallHoistAndVtSteps steps).1 (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace hoistState [] preStmts (cMinSynthLocal fd) pfLocals? = some info ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fp callee = true ∧
      cCalleeAbiMatches krate bundle fp cc = true ∧
      cCallArgsMatchPolyH krate bundle concreteDefaultFuel info.availTmps info.packedArgMap info.upcastTmp? c.args args = true ∧
      ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome = true ∨
       placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps dest retPlace = true) ∧
      concreteCallPostOk krate bundle concreteDefaultFuel dest retPlace info postStmts = true ∧
      cHoistStateUsedOk { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
        (cCallUsedHoistLocals none args retPlace (cSplitCallHoistAndVtSteps steps).2 info.nonPrepPreStmts postStmts) = true ∧
      cCallUwDeadsOk info uwDeads = true := by
  simp only [concreteCallFullLowers, hfunc] at h
  cases hs : cSplitCallHoistAndVtSteps steps with
  | mk hoistSteps vtSteps =>
    rw [hs] at h; dsimp only at h
    cases vtSteps with
    | cons => simp at h
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) pfLocals? with
      | none => rw [hchk] at h; simp at h
      | some hoistState =>
        rw [hchk] at h; dsimp only at h
        cases hpre : cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace
            hoistState [] preStmts (cMinSynthLocal fd) pfLocals? with
        | none => rw [hpre] at h; simp at h
        | some info =>
          rw [hpre] at h; dsimp only at h
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          rcases h with ⟨⟨⟨⟨⟨⟨hfp, habi⟩, hargs⟩, hdest⟩, hpost⟩, hused⟩, huw⟩
          exact ⟨hoistState, info, rfl, rfl, hpre, hfp, habi, hargs, hdest, hpost, hused, huw⟩

theorem concrete_callFullLowers_regular_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {c : LLBCCall} {dest : LLBCPlace} {fp : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {preStmts : List PolyStatement} {callee : PolyCallee} {cc : CallingConvention}
    {args : List PolyArgumentExpr} {retPlace : PolyPlaceExpr} {postStmts uwDeads : List PolyStatement}
    (hfunc : c.func = .Regular fp)
    (h : (concreteLoweringOracle krate bundle fd).callFullLowersWithLocals pfLocals
      c dest steps preStmts callee cc args retPlace postStmts uwDeads) :
    ∃ hoistState info,
      (cSplitCallHoistAndVtSteps steps).2 = [] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel (cSplitCallHoistAndVtSteps steps).1 (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace hoistState [] preStmts (cMinSynthLocal fd) (some pfLocals) = some info ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fp callee = true ∧
      cCalleeAbiMatches krate bundle fp cc = true ∧
      cCallArgsMatchPolyH krate bundle concreteDefaultFuel info.availTmps info.packedArgMap info.upcastTmp? c.args args = true ∧
      ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome = true ∨
       placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps dest retPlace = true) ∧
      concreteCallPostOk krate bundle concreteDefaultFuel dest retPlace info postStmts = true ∧
      cHoistStateUsedOk { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
        (cCallUsedHoistLocals none args retPlace (cSplitCallHoistAndVtSteps steps).2 info.nonPrepPreStmts postStmts) = true ∧
      cCallUwDeadsOk info uwDeads = true :=
  concrete_callFullLowers_regular_core hfunc h

theorem concrete_callFullLowers_regular {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace} {fp : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {preStmts : List PolyStatement} {callee : PolyCallee} {cc : CallingConvention}
    {args : List PolyArgumentExpr} {retPlace : PolyPlaceExpr} {postStmts uwDeads : List PolyStatement}
    (hfunc : c.func = .Regular fp)
    (h : (concreteLoweringOracle krate bundle fd).callFullLowers
      c dest steps preStmts callee cc args retPlace postStmts uwDeads) :
    ∃ hoistState info,
      (cSplitCallHoistAndVtSteps steps).2 = [] ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel (cSplitCallHoistAndVtSteps steps).1 (cMinSynthLocal fd) = some hoistState ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace hoistState [] preStmts (cMinSynthLocal fd) = some info ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fp callee = true ∧
      cCalleeAbiMatches krate bundle fp cc = true ∧
      cCallArgsMatchPolyH krate bundle concreteDefaultFuel info.availTmps info.packedArgMap info.upcastTmp? c.args args = true ∧
      ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome = true ∨
       placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps dest retPlace = true) ∧
      concreteCallPostOk krate bundle concreteDefaultFuel dest retPlace info postStmts = true ∧
      cHoistStateUsedOk { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
        (cCallUsedHoistLocals none args retPlace (cSplitCallHoistAndVtSteps steps).2 info.nonPrepPreStmts postStmts) = true ∧
      cCallUwDeadsOk info uwDeads = true :=
  concrete_callFullLowers_regular_core hfunc h

private theorem concrete_callIndFullLowers_spec_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace}
    {steps : List (List PolyStatement × PolyTerminator)}
    {preStmts : List PolyStatement} {fnVal : PolyValueExpr} {cc : CallingConvention}
    {args : List PolyArgumentExpr} {retPlace : PolyPlaceExpr} {postStmts uwDeads : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : concreteCallIndFullLowers krate bundle concreteDefaultFuel c dest steps preStmts fnVal cc
      args retPlace postStmts uwDeads (cMinSynthLocal fd) pfLocals? = true) :
    ∃ hoistSteps vtSteps hoistState info,
      cSplitCallHoistAndVtSteps steps = (hoistSteps, vtSteps) ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace hoistState vtSteps preStmts (cMinSynthLocal fd) pfLocals? = some info ∧
      (match c.func with
       | .Move fnPlace =>
         (match fnPlace.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
         ∃ pp, fnVal = .Load pp ∧ placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps fnPlace pp = true
       | .Const fnConst =>
         (match fnConst.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
         operandMatchesPolyH krate bundle concreteDefaultFuel info.availTmps (.Const fnConst) fnVal = true
       | .Regular _ => False) ∧
      cCallArgsMatchPolyH krate bundle concreteDefaultFuel info.availTmps info.packedArgMap info.upcastTmp? c.args args = true ∧
      ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome = true ∨
       placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps dest retPlace = true) ∧
      concreteCallPostOk krate bundle concreteDefaultFuel dest retPlace info postStmts = true ∧
      cHoistStateUsedOk { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
        (cCallUsedHoistLocals (some fnVal) args retPlace vtSteps info.nonPrepPreStmts postStmts) = true ∧
      cCallUwDeadsOk info uwDeads = true := by
  simp only [concreteCallIndFullLowers] at h
  cases hs : cSplitCallHoistAndVtSteps steps with
  | mk hoistSteps vtSteps =>
    rw [hs] at h; dsimp only at h
    simp only [Bool.and_eq_true] at h
    have hrest := h.2
    cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) pfLocals? with
    | none => rw [hchk] at hrest; simp at hrest
    | some hoistState =>
      rw [hchk] at hrest; dsimp only at hrest
      cases hpre : cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace
          hoistState vtSteps preStmts (cMinSynthLocal fd) pfLocals? with
      | none => rw [hpre] at hrest; simp at hrest
      | some info =>
        rw [hpre] at hrest; dsimp only at hrest
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hrest
        rcases hrest with ⟨⟨⟨⟨⟨hfn, hargs⟩, hdest⟩, hpost⟩, hused⟩, huw⟩
        refine ⟨hoistSteps, vtSteps, hoistState, info, rfl, hchk, hpre, ?_, hargs, hdest, hpost, hused, huw⟩
        cases hcf : c.func with
        | Regular _ => simp [hcf] at hfn
        | Move fnPlace =>
          simp only [hcf, Bool.and_eq_true] at hfn
          rcases hfn with ⟨habi, hval⟩
          refine ⟨?_, ?_⟩
          · cases hty : fnPlace.ty <;> simp [hty] at habi
            case FnPtr abi _ => exact habi
            all_goals (cases cc <;> first | rfl | exact absurd habi (by decide))
          · cases fnVal <;> try (simp at hval; done)
            case Load pp => exact ⟨pp, rfl, hval⟩
        | Const fnConst =>
          simp only [hcf, Bool.and_eq_true] at hfn
          rcases hfn with ⟨habi, hval⟩
          refine ⟨?_, hval⟩
          cases hty : fnConst.ty <;> simp [hty] at habi
          case FnPtr abi _ => exact habi
          all_goals (cases cc <;> first | rfl | exact absurd habi (by decide))

theorem concrete_callIndFullLowers_spec_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {c : LLBCCall} {dest : LLBCPlace}
    {steps : List (List PolyStatement × PolyTerminator)}
    {preStmts : List PolyStatement} {fnVal : PolyValueExpr} {cc : CallingConvention}
    {args : List PolyArgumentExpr} {retPlace : PolyPlaceExpr} {postStmts uwDeads : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).callIndFullLowersWithLocals pfLocals
      c dest steps preStmts fnVal cc args retPlace postStmts uwDeads) :
    ∃ hoistSteps vtSteps hoistState info,
      cSplitCallHoistAndVtSteps steps = (hoistSteps, vtSteps) ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace hoistState vtSteps preStmts (cMinSynthLocal fd) (some pfLocals) = some info ∧
      (match c.func with
       | .Move fnPlace =>
         (match fnPlace.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
         ∃ pp, fnVal = .Load pp ∧ placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps fnPlace pp = true
       | .Const fnConst =>
         (match fnConst.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
         operandMatchesPolyH krate bundle concreteDefaultFuel info.availTmps (.Const fnConst) fnVal = true
       | .Regular _ => False) ∧
      cCallArgsMatchPolyH krate bundle concreteDefaultFuel info.availTmps info.packedArgMap info.upcastTmp? c.args args = true ∧
      ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome = true ∨
       placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps dest retPlace = true) ∧
      concreteCallPostOk krate bundle concreteDefaultFuel dest retPlace info postStmts = true ∧
      cHoistStateUsedOk { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
        (cCallUsedHoistLocals (some fnVal) args retPlace vtSteps info.nonPrepPreStmts postStmts) = true ∧
      cCallUwDeadsOk info uwDeads = true :=
  concrete_callIndFullLowers_spec_core h

theorem concrete_callIndFullLowers_spec {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace}
    {steps : List (List PolyStatement × PolyTerminator)}
    {preStmts : List PolyStatement} {fnVal : PolyValueExpr} {cc : CallingConvention}
    {args : List PolyArgumentExpr} {retPlace : PolyPlaceExpr} {postStmts uwDeads : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).callIndFullLowers
      c dest steps preStmts fnVal cc args retPlace postStmts uwDeads) :
    ∃ hoistSteps vtSteps hoistState info,
      cSplitCallHoistAndVtSteps steps = (hoistSteps, vtSteps) ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel hoistSteps (cMinSynthLocal fd) = some hoistState ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace hoistState vtSteps preStmts (cMinSynthLocal fd) = some info ∧
      (match c.func with
       | .Move fnPlace =>
         (match fnPlace.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
         ∃ pp, fnVal = .Load pp ∧ placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps fnPlace pp = true
       | .Const fnConst =>
         (match fnConst.ty with | .FnPtr abi _ => abiMatchesCc abi cc = true | _ => cc = .Rust) ∧
         operandMatchesPolyH krate bundle concreteDefaultFuel info.availTmps (.Const fnConst) fnVal = true
       | .Regular _ => False) ∧
      cCallArgsMatchPolyH krate bundle concreteDefaultFuel info.availTmps info.packedArgMap info.upcastTmp? c.args args = true ∧
      ((placePackedMinAlignTotal? krate bundle.targetTriple dest).isSome = true ∨
       placeMatchesPolyH krate bundle concreteDefaultFuel info.availTmps dest retPlace = true) ∧
      concreteCallPostOk krate bundle concreteDefaultFuel dest retPlace info postStmts = true ∧
      cHoistStateUsedOk { avail := info.availTmps, seen := info.hoistSeen, deps := info.hoistDeps }
        (cCallUsedHoistLocals (some fnVal) args retPlace vtSteps info.nonPrepPreStmts postStmts) = true ∧
      cCallUwDeadsOk info uwDeads = true :=
  concrete_callIndFullLowers_spec_core h

private theorem concrete_dropPackedLowers_spec_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {needStageCond : PolyValueExpr} {callee : PolyCallee}
    {directArg : PolyArgumentExpr} {retLoc : Nat}
    {stagedStmts : List PolyStatement} {stagedArg : PolyArgumentExpr} {tmpLoc : Nat}
    {directDeadTail stagedDeadTail uwDirectDeads uwStagedDeads : List PolyStatement}
    {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : (match placePackedMinAlignTotal? krate bundle.targetTriple place with
      | none => false
      | some packN =>
        match cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? with
        | none => false
        | some hoistState =>
          let tempsOk :=
            retLoc ≥ cMinSynthLocal fd && tmpLoc ≥ cMinSynthLocal fd && retLoc != tmpLoc &&
            !cHoistEnvHas hoistState.avail retLoc && !cHoistEnvHas hoistState.avail tmpLoc &&
            !hoistState.seen.contains retLoc && !hoistState.seen.contains tmpLoc
          let usizeInt : IntType := { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }
          let condOk := match needStageCond with
            | .UnOp (.Cast (.Transmute u8Id))
                (.BinOp (.Rel .Gt) (.AlignOf pt) (.Constant (.Int nVal uInt) usizeId)) =>
              cIsU8PolyTy bundle u8Id &&
              tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt &&
              nVal == Int.ofNat packN &&
              uInt == usizeInt &&
              cIsUsizePolyTy bundle usizeId
            | _ => false
          let calleeOk := fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee
          let directArgOk := match directArg with
            | .ByValue (.AddrOf pp ptrTy) =>
              placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp &&
              match bundle.polyTypes[ptrTy]? with
              | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt
              | _ => false
            | _ => false
          let stagedArgOk := match stagedArg with
            | .ByValue (.AddrOf (.Local tLoc) ptrTy) =>
              tLoc == tmpLoc &&
              match bundle.polyTypes[ptrTy]? with
              | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt
              | _ => false
            | _ => false
          let stagedStmtsOk := match stagedStmts with
            | .StorageLive t0 :: .Assign (.Local t1) stageLoad :: deinitStmts =>
              t0 == tmpLoc && t1 == tmpLoc &&
              (match cPackedSubsliceInfo? krate bundle.targetTriple place with
               | some (base, fromIdx, count) =>
                 (match stageLoad with
                  | .Tuple loads pt =>
                    tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt &&
                    loads.length == count &&
                    (loads.zipIdx).all fun (ld, i) => match ld with
                      | .Load (.Index mBase (.Constant (.Int iv uInt) uId)) =>
                        iv == Int.ofNat (fromIdx + i) && uInt == usizeInt &&
                        cIsUsizePolyTy bundle uId && placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase
                      | _ => false
                  | _ => false) &&
                 deinitStmts.length == count &&
                 (deinitStmts.zipIdx).all fun (ds, i) => match ds with
                   | .Deinit (.Index mBase (.Constant (.Int iv uInt) uId)) =>
                     iv == Int.ofNat (fromIdx + i) && uInt == usizeInt &&
                     cIsUsizePolyTy bundle uId && placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase
                   | _ => false
               | none =>
                 match stageLoad, deinitStmts with
                 | .Load p0, [.Deinit p1] =>
                   placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place p0 && polyPlaceEqb p0 p1
                 | _, _ => false)
            | _ => false
          let usedLocals := cPolyArgLocalsUsed directArg ++ (stagedStmts.flatMap cPolyStmtExprLocalsUsed)
          tempsOk && condOk && calleeOk && directArgOk && stagedArgOk && stagedStmtsOk &&
          cHoistStateUsedOk hoistState usedLocals &&
          isStorageDeadListOf (cHoistEnvLocals hoistState.avail) directDeadTail &&
          cAllLiveFreed hoistState.avail directDeadTail &&
          isStorageDeadListOf (cHoistEnvLocals hoistState.avail) stagedDeadTail &&
          cAllLiveFreed hoistState.avail stagedDeadTail &&
          isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDirectDeads &&
          isStorageDeadListOf (tmpLoc :: retLoc :: cHoistEnvLocals hoistState.avail) uwStagedDeads) = true) :
    ∃ packN hoistState u8Id pt usizeId pp dPtrTy dPt sPtrTy sPt stageLoad deinitStmts,
      placePackedMinAlignTotal? krate bundle.targetTriple place = some packN ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      retLoc ≥ cMinSynthLocal fd ∧ tmpLoc ≥ cMinSynthLocal fd ∧ retLoc ≠ tmpLoc ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee = true ∧
      needStageCond = .UnOp (.Cast (.Transmute u8Id))
        (.BinOp (.Rel .Gt) (.AlignOf pt)
          (.Constant (.Int (Int.ofNat packN) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) usizeId)) ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt = true ∧
      cIsUsizePolyTy bundle usizeId = true ∧
      directArg = .ByValue (.AddrOf pp dPtrTy) ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp = true ∧
      bundle.polyTypes[dPtrTy]? = some (.RawPtr dPt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty dPt = true ∧
      stagedArg = .ByValue (.AddrOf (.Local tmpLoc) sPtrTy) ∧
      bundle.polyTypes[sPtrTy]? = some (.RawPtr sPt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty sPt = true ∧
      stagedStmts = .StorageLive tmpLoc :: .Assign (.Local tmpLoc) stageLoad :: deinitStmts ∧
      (match cPackedSubsliceInfo? krate bundle.targetTriple place with
       | some (base, fromIdx, count) =>
         ∃ loads sPt',
           stageLoad = .Tuple loads sPt' ∧
           tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty sPt' = true ∧
           loads.length = count ∧
           (∀ (ld : PolyValueExpr) (i : Nat), (ld, i) ∈ loads.zipIdx →
             ∃ mBase uId,
               ld = .Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) uId)) ∧
               cIsUsizePolyTy bundle uId = true ∧
               placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase = true) ∧
           deinitStmts.length = count ∧
           (∀ (ds : PolyStatement) (i : Nat), (ds, i) ∈ deinitStmts.zipIdx →
             ∃ mBase uId,
               ds = .Deinit (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) uId)) ∧
               cIsUsizePolyTy bundle uId = true ∧
               placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase = true)
       | none =>
         ∃ p0,
           stageLoad = .Load p0 ∧
           deinitStmts = [.Deinit p0] ∧
           placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place p0 = true) ∧
      cHoistStateUsedOk hoistState (cPolyArgLocalsUsed directArg ++ (stagedStmts.flatMap cPolyStmtExprLocalsUsed)) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) directDeadTail = true ∧
      cAllLiveFreed hoistState.avail directDeadTail = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) stagedDeadTail = true ∧
      cAllLiveFreed hoistState.avail stagedDeadTail = true ∧
      isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDirectDeads = true ∧
      isStorageDeadListOf (tmpLoc :: retLoc :: cHoistEnvLocals hoistState.avail) uwStagedDeads = true := by
  cases hpack : placePackedMinAlignTotal? krate bundle.targetTriple place with
  | none => rw [hpack] at h; simp at h
  | some packN =>
    rw [hpack] at h
    cases hsteps : cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? with
    | none => rw [hsteps] at h; simp at h
    | some hoistState =>
      rw [hsteps] at h
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htemps, hcond⟩, hcal⟩, hdArg⟩, hsArg⟩, hstaged⟩, hused⟩, hdeadD⟩, hfreedD⟩, hdeadS⟩, hfreedS⟩, huwD⟩, huwS⟩
      simp only [bne_iff_ne, decide_eq_true_eq] at htemps
      rcases htemps with ⟨⟨⟨⟨⟨⟨hretGe, htmpGe⟩, hne⟩, _⟩, _⟩, _⟩, _⟩
      rcases needStageCond with _ | _ | _ | _ | _ | _ | _ | _ | ⟨uop, inner⟩ <;>
        try (simp at hcond; done)
      rcases uop with _ | _ | ck | _ | _ | _ | _ | _ | _ <;>
        try (simp at hcond; done)
      rcases ck with _ | u8Id | _ <;> try (simp at hcond; done)
      rcases inner with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨bop, lhs, rhs⟩ | _ | _ <;>
        try (simp at hcond; done)
      rcases bop with _ | _ | _ | _ | _ | rop | _ | _ | _ <;>
        try (simp at hcond; done)
      rcases rop with _ | gt | _ | _ | _ | _ | _ <;>
        try (simp at hcond; done)
      · rcases lhs with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | pt <;>
          try (simp at hcond; done)
        rcases rhs with ⟨pc, usizeId⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          try (simp at hcond; done)
        rcases pc with _ | ⟨nVal, uInt⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          try (simp at hcond; done)
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hu8, hpt⟩, hnVal⟩, huInt⟩, husize⟩
        have huInt' : uInt = { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } :=
          intType_beq_eq huInt
        subst hnVal; subst huInt'
        rcases directArg with ⟨dv⟩ | _ <;> try (simp at hdArg; done)
        rcases dv with _ | _ | _ | _ | _ | _ | _ | ⟨pp, dPtrTy⟩ | _ | _ | _ | _ <;>
          try (simp at hdArg; done)
        simp only [Bool.and_eq_true] at hdArg
        rcases hdArg with ⟨hpp, hdPtr⟩
        cases hdPoly : bundle.polyTypes[dPtrTy]? with
        | none => rw [hdPoly] at hdPtr; simp at hdPtr
        | some dpdef =>
          cases dpdef <;> try (rw [hdPoly] at hdPtr; simp at hdPtr; done)
          case RawPtr dPt =>
            rw [hdPoly] at hdPtr; dsimp only at hdPtr
            rcases stagedArg with ⟨sv⟩ | _ <;> try (simp at hsArg; done)
            rcases sv with _ | _ | _ | _ | _ | _ | _ | ⟨sp, sPtrTy⟩ | _ | _ | _ | _ <;>
              try (simp at hsArg; done)
            rcases sp with tLoc | _ | _ | _ | _ | _ <;> try (simp at hsArg; done)
            simp only [Bool.and_eq_true, beq_iff_eq] at hsArg
            rcases hsArg with ⟨htLoc, hsPtr⟩
            subst htLoc
            cases hsPoly : bundle.polyTypes[sPtrTy]? with
            | none => rw [hsPoly] at hsPtr; simp at hsPtr
            | some spdef =>
              cases spdef <;> try (rw [hsPoly] at hsPtr; simp at hsPtr; done)
              case RawPtr sPt =>
                rw [hsPoly] at hsPtr; dsimp only at hsPtr
                rcases stagedStmts with _ | ⟨s0, srest0⟩ <;> try (simp at hstaged; done)
                rcases s0 with _ | _ | _ | _ | _ | t0 | _ <;> try (simp at hstaged; done)
                rcases srest0 with _ | ⟨s1, deinitStmts⟩ <;> try (simp at hstaged; done)
                rcases s1 with ⟨p1, stageLoad⟩ | _ | _ | _ | _ | _ | _ <;> try (simp at hstaged; done)
                rcases p1 with t1 | _ | _ | _ | _ | _ <;> try (simp at hstaged; done)
                simp only [Bool.and_eq_true, beq_iff_eq] at hstaged
                rcases hstaged with ⟨⟨rfl, rfl⟩, hsub⟩
                refine ⟨packN, hoistState, u8Id, pt, usizeId, pp, dPtrTy, dPt, sPtrTy, sPt,
                  stageLoad, deinitStmts, rfl, rfl, hretGe, htmpGe, hne, hcal, rfl, cIsU8PolyTy_eq hu8, hpt, husize,
                  rfl, hpp, hdPoly, hdPtr, rfl, hsPoly, hsPtr, rfl, ?_, hused, hdeadD, hfreedD, hdeadS, hfreedS, huwD, huwS⟩
                cases hsubInfo : cPackedSubsliceInfo? krate bundle.targetTriple place with
                | none =>
                  rw [hsubInfo] at hsub; dsimp only at hsub
                  cases stageLoad <;> try (simp at hsub; done)
                  case Load p0 =>
                    cases deinitStmts with
                    | nil => simp at hsub
                    | cons ds0 dstl =>
                      cases dstl with
                      | cons => simp at hsub
                      | nil =>
                        cases ds0 <;> try (simp at hsub; done)
                        case Deinit p1 =>
                          simp only [Bool.and_eq_true] at hsub
                          have hp01 : p0 = p1 := polyPlaceEqb_eq hsub.2
                          subst hp01
                          exact ⟨p0, rfl, rfl, hsub.1⟩
                | some info =>
                  rcases info with ⟨base, fromIdx, count⟩
                  rw [hsubInfo] at hsub; dsimp only at hsub
                  simp only [Bool.and_eq_true, beq_iff_eq] at hsub
                  rcases hsub with ⟨⟨hld, hlen⟩, hdeinits⟩
                  cases stageLoad <;> try (simp at hld; done)
                  case Tuple loads sPt' =>
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hld
                    rcases hld with ⟨⟨hsPt', hloadsLen⟩, hloadsAll⟩
                    simp only [List.all_eq_true] at hdeinits
                    refine ⟨loads, sPt', rfl, hsPt', hloadsLen, ?_, hlen, ?_⟩
                    · intro ld i hmem
                      have hl := hloadsAll (ld, i) hmem
                      cases ld <;> try (simp at hl; done)
                      case Load lp =>
                        cases lp <;> try (simp at hl; done)
                        case Index mBase idxExpr =>
                          cases idxExpr <;> try (simp at hl; done)
                          case Constant ic uId =>
                            cases ic <;> try (simp at hl; done)
                            case Int iv uInt =>
                              simp only [Bool.and_eq_true, beq_iff_eq] at hl
                              rcases hl with ⟨⟨⟨hiv, huInt''⟩, huId⟩, hmBase⟩
                              have huInt''' : uInt = { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } :=
                                intType_beq_eq huInt''
                              subst hiv; subst huInt'''
                              exact ⟨mBase, uId, rfl, huId, hmBase⟩
                    · intro ds i hmem
                      have hd := hdeinits (ds, i) hmem
                      cases ds <;> try (simp at hd; done)
                      case Deinit dp =>
                        cases dp <;> try (simp at hd; done)
                        case Index mBase idxExpr =>
                          cases idxExpr <;> try (simp at hd; done)
                          case Constant ic uId =>
                            cases ic <;> try (simp at hd; done)
                            case Int iv uInt =>
                              simp only [Bool.and_eq_true, beq_iff_eq] at hd
                              rcases hd with ⟨⟨⟨hiv, huInt''⟩, huId⟩, hmBase⟩
                              have huInt''' : uInt = { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } :=
                                intType_beq_eq huInt''
                              subst hiv; subst huInt'''
                              exact ⟨mBase, uId, rfl, huId, hmBase⟩
      all_goals (simp at hcond)

theorem concrete_dropPackedLowers_spec_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {needStageCond : PolyValueExpr} {callee : PolyCallee}
    {directArg : PolyArgumentExpr} {retLoc : Nat}
    {stagedStmts : List PolyStatement} {stagedArg : PolyArgumentExpr} {tmpLoc : Nat}
    {directDeadTail stagedDeadTail uwDirectDeads uwStagedDeads : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).dropPackedLowersWithLocals pfLocals
      place fnPtr steps needStageCond callee directArg retLoc
      stagedStmts stagedArg tmpLoc directDeadTail stagedDeadTail uwDirectDeads uwStagedDeads) :
    (∃ packN hoistState u8Id pt usizeId pp dPtrTy dPt sPtrTy sPt stageLoad deinitStmts,
      placePackedMinAlignTotal? krate bundle.targetTriple place = some packN ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      retLoc ≥ cMinSynthLocal fd ∧ tmpLoc ≥ cMinSynthLocal fd ∧ retLoc ≠ tmpLoc ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee = true ∧
      needStageCond = .UnOp (.Cast (.Transmute u8Id))
        (.BinOp (.Rel .Gt) (.AlignOf pt)
          (.Constant (.Int (Int.ofNat packN) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) usizeId)) ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt = true ∧
      cIsUsizePolyTy bundle usizeId = true ∧
      directArg = .ByValue (.AddrOf pp dPtrTy) ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp = true ∧
      bundle.polyTypes[dPtrTy]? = some (.RawPtr dPt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty dPt = true ∧
      stagedArg = .ByValue (.AddrOf (.Local tmpLoc) sPtrTy) ∧
      bundle.polyTypes[sPtrTy]? = some (.RawPtr sPt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty sPt = true ∧
      stagedStmts = .StorageLive tmpLoc :: .Assign (.Local tmpLoc) stageLoad :: deinitStmts ∧
      (match cPackedSubsliceInfo? krate bundle.targetTriple place with
       | some (base, fromIdx, count) =>
         ∃ loads sPt',
           stageLoad = .Tuple loads sPt' ∧
           tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty sPt' = true ∧
           loads.length = count ∧
           (∀ (ld : PolyValueExpr) (i : Nat), (ld, i) ∈ loads.zipIdx →
             ∃ mBase uId,
               ld = .Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) uId)) ∧
               cIsUsizePolyTy bundle uId = true ∧
               placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase = true) ∧
           deinitStmts.length = count ∧
           (∀ (ds : PolyStatement) (i : Nat), (ds, i) ∈ deinitStmts.zipIdx →
             ∃ mBase uId,
               ds = .Deinit (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) uId)) ∧
               cIsUsizePolyTy bundle uId = true ∧
               placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase = true)
       | none =>
         ∃ p0,
           stageLoad = .Load p0 ∧
           deinitStmts = [.Deinit p0] ∧
           placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place p0 = true) ∧
      cHoistStateUsedOk hoistState (cPolyArgLocalsUsed directArg ++ (stagedStmts.flatMap cPolyStmtExprLocalsUsed)) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) directDeadTail = true ∧
      cAllLiveFreed hoistState.avail directDeadTail = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) stagedDeadTail = true ∧
      cAllLiveFreed hoistState.avail stagedDeadTail = true ∧
      isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDirectDeads = true ∧
      isStorageDeadListOf (tmpLoc :: retLoc :: cHoistEnvLocals hoistState.avail) uwStagedDeads = true) ∧
    (∃ retTyId, (retLoc, retTyId) ∈ pfLocals ∧ cIsUnitPolyTy krate bundle retTyId = true) ∧
    (∃ tmpTyId, (tmpLoc, tmpTyId) ∈ pfLocals ∧ tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty tmpTyId = true) := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, LoweringOracle.dropPackedLowersWithLocals,
    concreteDropPackedLowers, Bool.and_eq_true] at h
  rcases h with ⟨⟨hcore, hret⟩, htmp⟩
  refine ⟨concrete_dropPackedLowers_spec_core hcore, ?_, ?_⟩
  · cases hl : cLookupPfLocalTy? pfLocals retLoc with
    | none => simp [hl] at hret
    | some retTyId =>
      simp only [hl] at hret
      exact ⟨retTyId, cLookupPfLocalTy?_mem hl, hret⟩
  · simp only [cCheckSynthLocalMatchesTy] at htmp
    cases hl : cLookupPfLocalTy? pfLocals tmpLoc with
    | none => simp [hl] at htmp
    | some tmpTyId =>
      simp only [hl] at htmp
      exact ⟨tmpTyId, cLookupPfLocalTy?_mem hl, htmp⟩

theorem concrete_dropPackedLowers_spec {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {needStageCond : PolyValueExpr} {callee : PolyCallee}
    {directArg : PolyArgumentExpr} {retLoc : Nat}
    {stagedStmts : List PolyStatement} {stagedArg : PolyArgumentExpr} {tmpLoc : Nat}
    {directDeadTail stagedDeadTail uwDirectDeads uwStagedDeads : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).dropPackedLowers
      place fnPtr steps needStageCond callee directArg retLoc
      stagedStmts stagedArg tmpLoc directDeadTail stagedDeadTail uwDirectDeads uwStagedDeads) :
    ∃ packN hoistState u8Id pt usizeId pp dPtrTy dPt sPtrTy sPt stageLoad deinitStmts,
      placePackedMinAlignTotal? krate bundle.targetTriple place = some packN ∧
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) = some hoistState ∧
      retLoc ≥ cMinSynthLocal fd ∧ tmpLoc ≥ cMinSynthLocal fd ∧ retLoc ≠ tmpLoc ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee = true ∧
      needStageCond = .UnOp (.Cast (.Transmute u8Id))
        (.BinOp (.Rel .Gt) (.AlignOf pt)
          (.Constant (.Int (Int.ofNat packN) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) usizeId)) ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt = true ∧
      cIsUsizePolyTy bundle usizeId = true ∧
      directArg = .ByValue (.AddrOf pp dPtrTy) ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp = true ∧
      bundle.polyTypes[dPtrTy]? = some (.RawPtr dPt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty dPt = true ∧
      stagedArg = .ByValue (.AddrOf (.Local tmpLoc) sPtrTy) ∧
      bundle.polyTypes[sPtrTy]? = some (.RawPtr sPt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty sPt = true ∧
      stagedStmts = .StorageLive tmpLoc :: .Assign (.Local tmpLoc) stageLoad :: deinitStmts ∧
      (match cPackedSubsliceInfo? krate bundle.targetTriple place with
       | some (base, fromIdx, count) =>
         ∃ loads sPt',
           stageLoad = .Tuple loads sPt' ∧
           tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty sPt' = true ∧
           loads.length = count ∧
           (∀ (ld : PolyValueExpr) (i : Nat), (ld, i) ∈ loads.zipIdx →
             ∃ mBase uId,
               ld = .Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) uId)) ∧
               cIsUsizePolyTy bundle uId = true ∧
               placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase = true) ∧
           deinitStmts.length = count ∧
           (∀ (ds : PolyStatement) (i : Nat), (ds, i) ∈ deinitStmts.zipIdx →
             ∃ mBase uId,
               ds = .Deinit (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) uId)) ∧
               cIsUsizePolyTy bundle uId = true ∧
               placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail base mBase = true)
       | none =>
         ∃ p0,
           stageLoad = .Load p0 ∧
           deinitStmts = [.Deinit p0] ∧
           placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place p0 = true) ∧
      cHoistStateUsedOk hoistState (cPolyArgLocalsUsed directArg ++ (stagedStmts.flatMap cPolyStmtExprLocalsUsed)) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) directDeadTail = true ∧
      cAllLiveFreed hoistState.avail directDeadTail = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) stagedDeadTail = true ∧
      cAllLiveFreed hoistState.avail stagedDeadTail = true ∧
      isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDirectDeads = true ∧
      isStorageDeadListOf (tmpLoc :: retLoc :: cHoistEnvLocals hoistState.avail) uwStagedDeads = true :=
  concrete_dropPackedLowers_spec_core h

private theorem concrete_assertWithStepsLowers_spec_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCAssertData} {onUnwind : LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)} {cond : PolyValueExpr}
    {okDeads failStmts : List PolyStatement} {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : concreteAssertWithStepsLowers krate bundle concreteDefaultFuel data onUnwind steps cond
      okDeads failStmts (cMinSynthLocal fd) pfLocals? = true) :
    ∃ hoistState u8Id inner,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      cond = .UnOp (.Cast (.Transmute u8Id)) inner ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail data.cond inner = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed inner) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) okDeads = true ∧
      cAllLiveFreed hoistState.avail okDeads = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) failStmts = true ∧
      cAllLiveFreed hoistState.avail failStmts = true := by
  simp only [concreteAssertWithStepsLowers] at h
  cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? with
  | none => rw [hchk] at h; simp at h
  | some hoistState =>
    rw [hchk] at h; dsimp only at h
    cases cond with
    | UnOp op inner =>
      cases op with
      | Cast ck =>
        cases ck with
        | Transmute u8Id =>
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨⟨⟨⟨⟨⟨hu8, hop⟩, hused⟩, hok⟩, hokf⟩, hfail⟩, hfailf⟩
          exact ⟨hoistState, u8Id, inner, rfl, rfl, cIsU8PolyTy_eq hu8, hop, hused, hok, hokf, hfail, hfailf⟩
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h

theorem concrete_assertWithStepsLowers_spec_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {data : LLBCAssertData} {onUnwind : LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)} {cond : PolyValueExpr}
    {okDeads failStmts : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).assertWithStepsLowersWithLocals pfLocals
      data onUnwind steps cond okDeads failStmts) :
    ∃ hoistState u8Id inner,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      cond = .UnOp (.Cast (.Transmute u8Id)) inner ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail data.cond inner = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed inner) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) okDeads = true ∧
      cAllLiveFreed hoistState.avail okDeads = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) failStmts = true ∧
      cAllLiveFreed hoistState.avail failStmts = true :=
  concrete_assertWithStepsLowers_spec_core (onUnwind := onUnwind) (pfLocals? := some pfLocals) h

theorem concrete_assertWithStepsLowers_spec {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCAssertData} {onUnwind : LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)} {cond : PolyValueExpr}
    {okDeads failStmts : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).assertWithStepsLowers
      data onUnwind steps cond okDeads failStmts) :
    ∃ hoistState u8Id inner,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) = some hoistState ∧
      cond = .UnOp (.Cast (.Transmute u8Id)) inner ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail data.cond inner = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed inner) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) okDeads = true ∧
      cAllLiveFreed hoistState.avail okDeads = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) failStmts = true ∧
      cAllLiveFreed hoistState.avail failStmts = true :=
  concrete_assertWithStepsLowers_spec_core (onUnwind := onUnwind) (pfLocals? := none) h

theorem concrete_assertLowers_spec {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCAssertData} {cond : PolyValueExpr}
    (h : (concreteLoweringOracle krate bundle fd).assertLowers data cond) :
    ∃ u8Id inner,
      cond = .UnOp (.Cast (.Transmute u8Id)) inner ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPoly krate bundle concreteDefaultFuel data.cond inner = true := by
  have h' : (concreteLoweringOracle krate bundle fd).assertWithStepsLowers data { statements := [] } [] cond [] [] := h
  obtain ⟨hoistState, u8Id, inner, hchk, hcond, hu8, hop, _, _, _, _, _⟩ :=
    concrete_assertWithStepsLowers_spec h'
  simp [cCheckHoistStepsCore, cCheckHoistStepsAux] at hchk
  subst hchk
  exact ⟨u8Id, inner, hcond, hu8, hop⟩

private theorem concrete_switchWithStepsLowers_bool_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCSwitchData} {branches : List LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)}
    {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    {branchDeads : List (List PolyStatement)} {pfLocals? : Option (List (Nat × PolyTyId))}
    (hbool : cOperandTy data.scrutinee = .Scalar .Bool)
    (hnonEnum : match data.scrutinee with
      | .Copy p | .Move p =>
        match p.ty with | .Adt _ => False | _ => True
      | .Const _ => True)
    (h : concreteSwitchWithStepsLowers krate bundle concreteDefaultFuel data branches steps scrut
      casePairs branchDeads (cMinSynthLocal fd) pfLocals? = true) :
    ∃ hoistState u8Id rawVal,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      scrut = .UnOp (.Cast (.Transmute u8Id)) rawVal ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail data.scrutinee rawVal = true ∧
      (allPairwise data.branches casePairs fun (c, brIdx) (iv, brIdx') =>
        brIdx == brIdx' && cConstSwitchInt? krate c == some iv) = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed scrut) = true ∧
      (branchDeads.all fun ds =>
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) ds &&
        cAllLiveFreed hoistState.avail ds) = true := by
  simp only [concreteSwitchWithStepsLowers] at h
  cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? with
  | none => rw [hchk] at h; simp at h
  | some hoistState =>
    rw [hchk] at h; dsimp only at h
    have hne : (match data.scrutinee with
        | .Copy p | .Move p =>
          if (match p.ty with
              | .Adt ref =>
                match cGetTypeDecl? krate ref.id with
                | some td => match td.kind with | .Enum _ => true | _ => false
                | none => false
              | _ => false) then some p else none
        | .Const _ => none) = none := by
      cases hsc : data.scrutinee with
      | Const _ => rfl
      | Copy p =>
        rw [hsc] at hnonEnum
        cases hp : p.ty <;> simp [hp] at hnonEnum ⊢
      | Move p =>
        rw [hsc] at hnonEnum
        cases hp : p.ty <;> simp [hp] at hnonEnum ⊢
    have hnec : (match data.scrutinee with
        | .Const c =>
          if (match c.ty with
              | .Adt ref =>
                match cGetTypeDecl? krate ref.id with
                | some td => match td.kind with | .Enum _ => true | _ => false
                | none => false
              | _ => false) then some c else none
        | _ => none) = none := by
      cases hsc : data.scrutinee with
      | Copy _ | Move _ => rfl
      | Const c =>
        rw [hsc] at hbool
        simp only [cOperandTy] at hbool
        simp [hbool]
    rw [hne, hnec] at h
    dsimp only at h
    rw [hbool] at h
    cases scrut with
    | UnOp op rawVal =>
      cases op with
      | Cast ck =>
        cases ck with
        | Transmute u8Id =>
          simp only [Bool.and_eq_true] at h
          exact ⟨hoistState, u8Id, rawVal, rfl, rfl, cIsU8PolyTy_eq h.1.1.1.1, h.1.1.1.2,
            h.1.1.2, h.1.2, h.2⟩
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h

theorem concrete_switchWithStepsLowers_bool_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {data : LLBCSwitchData} {branches : List LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)}
    {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    {branchDeads : List (List PolyStatement)}
    (hbool : cOperandTy data.scrutinee = .Scalar .Bool)
    (hnonEnum : match data.scrutinee with
      | .Copy p | .Move p =>
        match p.ty with | .Adt _ => False | _ => True
      | .Const _ => True)
    (h : (concreteLoweringOracle krate bundle fd).switchWithStepsLowersWithLocals pfLocals
      data branches steps scrut casePairs branchDeads) :
    ∃ hoistState u8Id rawVal,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      scrut = .UnOp (.Cast (.Transmute u8Id)) rawVal ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail data.scrutinee rawVal = true ∧
      (allPairwise data.branches casePairs fun (c, brIdx) (iv, brIdx') =>
        brIdx == brIdx' && cConstSwitchInt? krate c == some iv) = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed scrut) = true ∧
      (branchDeads.all fun ds =>
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) ds &&
        cAllLiveFreed hoistState.avail ds) = true :=
  concrete_switchWithStepsLowers_bool_core (branches := branches) (pfLocals? := some pfLocals)
    hbool hnonEnum h

theorem concrete_switchWithStepsLowers_bool {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCSwitchData} {branches : List LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)}
    {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    {branchDeads : List (List PolyStatement)}
    (hbool : cOperandTy data.scrutinee = .Scalar .Bool)
    (hnonEnum : match data.scrutinee with
      | .Copy p | .Move p =>
        match p.ty with | .Adt _ => False | _ => True
      | .Const _ => True)
    (h : (concreteLoweringOracle krate bundle fd).switchWithStepsLowers
      data branches steps scrut casePairs branchDeads) :
    ∃ hoistState u8Id rawVal,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) = some hoistState ∧
      scrut = .UnOp (.Cast (.Transmute u8Id)) rawVal ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail data.scrutinee rawVal = true := by
  have ⟨hoistState, u8Id, rawVal, hchk, hscr, hu8, hop, _, _, _⟩ :=
    concrete_switchWithStepsLowers_bool_core (branches := branches) (pfLocals? := none)
      hbool hnonEnum h
  exact ⟨hoistState, u8Id, rawVal, hchk, hscr, hu8, hop⟩

theorem concrete_switchLowers_bool {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCSwitchData} {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    (hbool : cOperandTy data.scrutinee = .Scalar .Bool)
    (hnonEnum : match data.scrutinee with
      | .Copy p | .Move p =>
        match p.ty with | .Adt _ => False | _ => True
      | .Const _ => True)
    (h : (concreteLoweringOracle krate bundle fd).switchLowers data scrut casePairs) :
    ∃ u8Id rawVal,
      scrut = .UnOp (.Cast (.Transmute u8Id)) rawVal ∧
      bundle.polyTypes[u8Id]? = some (.Int cU8IntTy) ∧
      operandMatchesPoly krate bundle concreteDefaultFuel data.scrutinee rawVal = true := by
  have h' : (concreteLoweringOracle krate bundle fd).switchWithStepsLowers data [] [] scrut casePairs [] := h
  obtain ⟨hoistState, u8Id, rawVal, hchk, hscr, hu8, hop⟩ :=
    concrete_switchWithStepsLowers_bool hbool hnonEnum h'
  simp [cCheckHoistStepsCore, cCheckHoistStepsAux] at hchk
  subst hchk
  exact ⟨u8Id, rawVal, hscr, hu8, hop⟩

private theorem concrete_switchWithStepsLowers_enum_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCSwitchData} {branches : List LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)}
    {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    {branchDeads : List (List PolyStatement)} {pfLocals? : Option (List (Nat × PolyTyId))}
    {p : LLBCPlace} {ref : TypeDeclRef} {td : TypeDecl} {vs : List VariantDecl}
    (hplace : data.scrutinee = .Copy p ∨ data.scrutinee = .Move p)
    (hty : p.ty = .Adt ref)
    (htd : cGetTypeDecl? krate ref.id = some td)
    (he : td.kind = .Enum vs)
    (h : concreteSwitchWithStepsLowers krate bundle concreteDefaultFuel data branches steps scrut
      casePairs branchDeads (cMinSynthLocal fd) pfLocals? = true) :
    ∃ hoistState pp,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      scrut = .GetDiscriminant pp none ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail p pp = true ∧
      (allPairwise data.branches casePairs fun (c, brIdx) (iv, brIdx') =>
        brIdx == brIdx' && cConstSwitchInt? krate c == some iv) = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed scrut) = true ∧
      (branchDeads.all fun ds =>
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) ds &&
        cAllLiveFreed hoistState.avail ds) = true := by
  simp only [concreteSwitchWithStepsLowers] at h
  cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? with
  | none => rw [hchk] at h; simp at h
  | some hoistState =>
    rw [hchk] at h; dsimp only at h
    rcases hplace with hsc | hsc
    · rw [hsc] at h
      simp only [hty, htd, he] at h
      cases scrut <;> try (simp at h; done)
      case GetDiscriminant pp opt =>
        cases opt with
        | some _ => simp at h
        | none =>
          simp only [Bool.and_eq_true] at h
          exact ⟨hoistState, pp, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    · rw [hsc] at h
      simp only [hty, htd, he] at h
      cases scrut <;> try (simp at h; done)
      case GetDiscriminant pp opt =>
        cases opt with
        | some _ => simp at h
        | none =>
          simp only [Bool.and_eq_true] at h
          exact ⟨hoistState, pp, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem concrete_switchWithStepsLowers_enum_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {data : LLBCSwitchData} {branches : List LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)}
    {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    {branchDeads : List (List PolyStatement)}
    {p : LLBCPlace} {ref : TypeDeclRef} {td : TypeDecl} {vs : List VariantDecl}
    (hplace : data.scrutinee = .Copy p ∨ data.scrutinee = .Move p)
    (hty : p.ty = .Adt ref)
    (htd : cGetTypeDecl? krate ref.id = some td)
    (he : td.kind = .Enum vs)
    (h : (concreteLoweringOracle krate bundle fd).switchWithStepsLowersWithLocals pfLocals
      data branches steps scrut casePairs branchDeads) :
    ∃ hoistState pp,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      scrut = .GetDiscriminant pp none ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail p pp = true ∧
      (allPairwise data.branches casePairs fun (c, brIdx) (iv, brIdx') =>
        brIdx == brIdx' && cConstSwitchInt? krate c == some iv) = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed scrut) = true ∧
      (branchDeads.all fun ds =>
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) ds &&
        cAllLiveFreed hoistState.avail ds) = true :=
  concrete_switchWithStepsLowers_enum_core (branches := branches) (pfLocals? := some pfLocals)
    hplace hty htd he h

theorem concrete_switchWithStepsLowers_enum {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCSwitchData} {branches : List LLBCBlock}
    {steps : List (List PolyStatement × PolyTerminator)}
    {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    {branchDeads : List (List PolyStatement)}
    {p : LLBCPlace} {ref : TypeDeclRef} {td : TypeDecl} {vs : List VariantDecl}
    (hplace : data.scrutinee = .Copy p ∨ data.scrutinee = .Move p)
    (hty : p.ty = .Adt ref)
    (htd : cGetTypeDecl? krate ref.id = some td)
    (he : td.kind = .Enum vs)
    (h : (concreteLoweringOracle krate bundle fd).switchWithStepsLowers
      data branches steps scrut casePairs branchDeads) :
    ∃ hoistState pp,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) = some hoistState ∧
      scrut = .GetDiscriminant pp none ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail p pp = true := by
  have ⟨hoistState, pp, hchk, hscr, hpp, _, _, _⟩ :=
    concrete_switchWithStepsLowers_enum_core (branches := branches) (pfLocals? := none)
      hplace hty htd he h
  exact ⟨hoistState, pp, hchk, hscr, hpp⟩

theorem concrete_switchLowers_enum {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {data : LLBCSwitchData} {scrut : PolyValueExpr} {casePairs : List (Int × Nat)}
    {p : LLBCPlace} {ref : TypeDeclRef} {td : TypeDecl} {vs : List VariantDecl}
    (hplace : data.scrutinee = .Copy p ∨ data.scrutinee = .Move p)
    (hty : p.ty = .Adt ref)
    (htd : cGetTypeDecl? krate ref.id = some td)
    (he : td.kind = .Enum vs)
    (h : (concreteLoweringOracle krate bundle fd).switchLowers data scrut casePairs) :
    ∃ pp, scrut = .GetDiscriminant pp none ∧
      placeMatchesPoly krate bundle concreteDefaultFuel p pp = true := by
  have h' : (concreteLoweringOracle krate bundle fd).switchWithStepsLowers data [] [] scrut casePairs [] := h
  obtain ⟨hoistState, pp, hchk, hscr, hpp⟩ :=
    concrete_switchWithStepsLowers_enum hplace hty htd he h'
  simp [cCheckHoistStepsCore, cCheckHoistStepsAux] at hchk
  subst hchk
  exact ⟨pp, hscr, hpp⟩

theorem concrete_callLowers_regular {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {c : LLBCCall} {dest : LLBCPlace} {fp : LLBCFnPtr}
    {callee : PolyCallee} {cc : CallingConvention} {args : List PolyArgumentExpr}
    {retPlace : PolyPlaceExpr}
    (hfunc : c.func = .Regular fp)
    (hunp : placePackedMinAlignTotal? krate bundle.targetTriple dest = none)
    (h : (concreteLoweringOracle krate bundle fd).callLowers c dest callee cc args retPlace) :
    fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fp callee = true ∧
    cCalleeAbiMatches krate bundle fp cc = true ∧
    cCallArgsMatchPoly krate bundle concreteDefaultFuel c.args args = true ∧
    placeMatchesPoly krate bundle concreteDefaultFuel dest retPlace = true := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, concreteCallLowers, hfunc, hunp, Option.isNone_none] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hfp, habi⟩, hargs⟩, _⟩, hret⟩
  exact ⟨hfp, habi, hargs, hret⟩

theorem concrete_dropLowers_cond {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    (h : (concreteLoweringOracle krate bundle fd).dropLowers place fnPtr .Conditional none) :
    ∃ tr mid ps assocs ic, fnPtr.kind = .Trait tr mid ∧
      tr.kind = .BuiltinOrAuto true ps assocs ic := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, concreteDropLowers] at h
  cases hfk : fnPtr.kind with
  | Fun _ | Builtin _ => simp [hfk] at h
  | Trait tr mid =>
    rw [hfk] at h
    rcases tr with ⟨tk, tdid, tg⟩
    cases tk with
    | BuiltinOrAuto isNoop ps assocs ic =>
      cases isNoop
      · simp at h
      · exact ⟨{ kind := .BuiltinOrAuto true ps assocs ic, traitDeclId := tdid, traitGenerics := tg },
          mid, ps, assocs, ic, rfl, rfl⟩
    | _ => simp at h

private theorem concrete_dropPreciseWithStepsLowers_spec_core {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {sl : PolyStatement} {callee : PolyCallee} {arg : PolyArgumentExpr} {retLoc : Nat}
    {tail uwDeads : List PolyStatement} {pfLocals? : Option (List (Nat × PolyTyId))}
    (h : (match cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals?, sl with
      | some hoistState, .StorageLive retLoc' =>
        retLoc == retLoc' && retLoc ≥ cMinSynthLocal fd &&
        !cHoistEnvHas hoistState.avail retLoc && !hoistState.seen.contains retLoc &&
        (placePackedMinAlignTotal? krate bundle.targetTriple place).isNone &&
        fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee &&
        (match arg with
         | .ByValue (.AddrOf pp ptrTy) =>
           placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp &&
           match bundle.polyTypes[ptrTy]? with
           | some (.RawPtr pt) => tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt
           | _ => false
         | _ => false) &&
        cHoistStateUsedOk hoistState (cPolyArgLocalsUsed arg) &&
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) tail &&
        cAllLiveFreed hoistState.avail tail &&
        isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDeads
      | _, _ => false) = true) :
    ∃ hoistState pp ptrTy pt,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? = some hoistState ∧
      sl = .StorageLive retLoc ∧
      retLoc ≥ cMinSynthLocal fd ∧
      placePackedMinAlignTotal? krate bundle.targetTriple place = none ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee = true ∧
      arg = .ByValue (.AddrOf pp ptrTy) ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp = true ∧
      bundle.polyTypes[ptrTy]? = some (.RawPtr pt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt = true ∧
      cHoistStateUsedOk hoistState (cPolyArgLocalsUsed arg) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) tail = true ∧
      cAllLiveFreed hoistState.avail tail = true ∧
      isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDeads = true := by
  cases hchk : cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) pfLocals? with
  | none => rw [hchk] at h; simp at h
  | some hoistState =>
    rw [hchk] at h
    cases sl <;> try (simp at h; done)
    case StorageLive l =>
      dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hretGe⟩, _⟩, _⟩, hunp⟩, hcal⟩, harg⟩, hused⟩, htail⟩, hfreed⟩, huw⟩
      cases arg with
      | ByValue v =>
        cases v with
        | AddrOf pp ptrTy =>
          simp only [Bool.and_eq_true] at harg
          rcases harg with ⟨hpp, hpt⟩
          cases hty : bundle.polyTypes[ptrTy]? with
          | none => simp [hty] at hpt
          | some pdef =>
            cases pdef with
            | RawPtr pt =>
              simp only [hty] at hpt
              exact ⟨hoistState, pp, ptrTy, pt, rfl, rfl, hretGe, hunp, hcal, rfl, hpp, hty, hpt,
                hused, htail, hfreed, huw⟩
            | _ => simp [hty] at hpt
        | _ => simp at harg
      | _ => simp at harg

theorem concrete_dropPreciseWithStepsLowers_spec_withLocals {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {pfLocals : List (Nat × PolyTyId)} {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {sl : PolyStatement} {callee : PolyCallee} {arg : PolyArgumentExpr} {retLoc : Nat}
    {tail uwDeads : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).dropPreciseWithStepsLowersWithLocals pfLocals
      place fnPtr steps sl callee arg retLoc tail uwDeads) :
    (∃ hoistState pp ptrTy pt,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      sl = .StorageLive retLoc ∧
      retLoc ≥ cMinSynthLocal fd ∧
      placePackedMinAlignTotal? krate bundle.targetTriple place = none ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee = true ∧
      arg = .ByValue (.AddrOf pp ptrTy) ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp = true ∧
      bundle.polyTypes[ptrTy]? = some (.RawPtr pt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt = true ∧
      cHoistStateUsedOk hoistState (cPolyArgLocalsUsed arg) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) tail = true ∧
      cAllLiveFreed hoistState.avail tail = true ∧
      isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDeads = true) ∧
    (∃ retTyId, (retLoc, retTyId) ∈ pfLocals ∧ cIsUnitPolyTy krate bundle retTyId = true) := by
  simp only [concreteLoweringOracle, DecLoweringOracle.toOracle, concreteDecLoweringOracle,
    concreteDecLoweringOracleWithFuel, LoweringOracle.dropPreciseWithStepsLowersWithLocals,
    concreteDropPreciseWithStepsLowers, Bool.and_eq_true] at h
  rcases h with ⟨hcore, hret⟩
  refine ⟨concrete_dropPreciseWithStepsLowers_spec_core hcore, ?_⟩
  cases hl : cLookupPfLocalTy? pfLocals retLoc with
  | none => simp [hl] at hret
  | some retTyId =>
    simp only [hl] at hret
    exact ⟨retTyId, cLookupPfLocalTy?_mem hl, hret⟩

theorem concrete_dropPreciseWithStepsLowers_spec {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List PolyStatement × PolyTerminator)}
    {sl : PolyStatement} {callee : PolyCallee} {arg : PolyArgumentExpr} {retLoc : Nat}
    {tail uwDeads : List PolyStatement}
    (h : (concreteLoweringOracle krate bundle fd).dropPreciseWithStepsLowers
      place fnPtr steps sl callee arg retLoc tail uwDeads) :
    ∃ hoistState pp ptrTy pt,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) = some hoistState ∧
      sl = .StorageLive retLoc ∧
      retLoc ≥ cMinSynthLocal fd ∧
      placePackedMinAlignTotal? krate bundle.targetTriple place = none ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee = true ∧
      arg = .ByValue (.AddrOf pp ptrTy) ∧
      placeMatchesPolyH krate bundle concreteDefaultFuel hoistState.avail place pp = true ∧
      bundle.polyTypes[ptrTy]? = some (.RawPtr pt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt = true ∧
      cHoistStateUsedOk hoistState (cPolyArgLocalsUsed arg) = true ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) tail = true ∧
      cAllLiveFreed hoistState.avail tail = true ∧
      isStorageDeadListOf (retLoc :: cHoistEnvLocals hoistState.avail) uwDeads = true :=
  concrete_dropPreciseWithStepsLowers_spec_core h

theorem concrete_dropLowers_precise {krate : Crate} {bundle : PolyBundle} {fd : FunDecl}
    {place : LLBCPlace} {fnPtr : LLBCFnPtr} {sl : PolyStatement}
    {callee : PolyCallee} {arg : PolyArgumentExpr} {retLoc : Nat}
    (h : (concreteLoweringOracle krate bundle fd).dropLowers place fnPtr .Precise
      (some (sl, callee, arg, retLoc))) :
    ∃ pp ptrTy pt,
      sl = .StorageLive retLoc ∧
      placePackedMinAlignTotal? krate bundle.targetTriple place = none ∧
      fnPtrMatchesPolyCallee krate bundle concreteDefaultFuel fnPtr callee = true ∧
      arg = .ByValue (.AddrOf pp ptrTy) ∧
      placeMatchesPoly krate bundle concreteDefaultFuel place pp = true ∧
      bundle.polyTypes[ptrTy]? = some (.RawPtr pt) ∧
      tyMatchesPolyTyId krate bundle concreteDefaultFuel place.ty pt = true := by
  have h' : (concreteLoweringOracle krate bundle fd).dropPreciseWithStepsLowers
      place fnPtr [] sl callee arg retLoc [] [] := h
  obtain ⟨hoistState, pp, ptrTy, pt, hchk, hsl, _, hunp, hcal, harg, hpp, hty, hpt, _, _, _, _⟩ :=
    concrete_dropPreciseWithStepsLowers_spec h'
  simp [cCheckHoistStepsCore, cCheckHoistStepsAux] at hchk
  subst hchk
  exact ⟨pp, ptrTy, pt, hsl, hunp, hcal, harg, hpp, hty, hpt⟩

end ExtractionLemmas

/-! ## Section 5: Kernel-Verified Unit Tests (`decide` / `rfl`) -/

section UnitTests

private def u64LLBC : MiniRust.LLBC.Ty :=
  .Scalar (.Integer (.Unsigned .U64))

private def boolLLBC : MiniRust.LLBC.Ty :=
  .Scalar .Bool

private def unitRefLLBC : TypeDeclRef :=
  { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }

private def unitLLBC : MiniRust.LLBC.Ty :=
  .Adt unitRefLLBC

private def u64ZeroConst : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := u64LLBC }

private def u64LitConst (v : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .U64, value := v }, ty := u64LLBC }

private def boolFalseConst : ConstExpr :=
  { kind := .Bool false, ty := boolLLBC }

private def mkLocalPlace (i : Nat) (ty : MiniRust.LLBC.Ty) : Place :=
  { kind := .Local i, ty }

/-- Verbatim `gcd::gcd` LLBC `FunDecl` from `LLBC/Showcases/rust_gcd/gcd.llbc`. -/
private def gcdLlbcFunDecl : FunDecl :=
  { id := 0
    itemMeta := { name := "gcd::gcd", shortName := "gcd", isLocal := true }
    generics := {}
    signature := { inputs := [u64LLBC, u64LLBC], output := u64LLBC }
    body := some
      { argCount := 2
        locals :=
          [ { index := 0, ty := u64LLBC }
          , { index := 1, name := some "a", ty := u64LLBC }
          , { index := 2, name := some "b", ty := u64LLBC }
          , { index := 3, ty := boolLLBC }
          , { index := 4, ty := u64LLBC }
          , { index := 5, name := some "r", ty := u64LLBC }
          , { index := 6, ty := u64LLBC }
          , { index := 7, ty := u64LLBC }
          , { index := 8, ty := boolLLBC }
          , { index := 9, ty := u64LLBC }
          , { index := 10, ty := u64LLBC } ]
        body :=
          { statements :=
              [ .StorageLive 0
              , .StorageLive 8
              , .Loop
                  { statements :=
                      [ .StorageLive 3
                      , .StorageLive 4
                      , .Assign (mkLocalPlace 4 u64LLBC)
                          (.Use (.Copy (mkLocalPlace 2 u64LLBC)) true)
                      , .Assign (mkLocalPlace 3 boolLLBC)
                          (.BinaryOp .Ne (.Move (mkLocalPlace 4 u64LLBC)) (.Const u64ZeroConst))
                      , .Switch
                          { scrutinee := .Move (mkLocalPlace 3 boolLLBC)
                            branches := [(boolFalseConst, 1)]
                            fallback := 0 }
                          [ { statements :=
                                [ .StorageDead 4
                                , .StorageLive 5
                                , .StorageLive 6
                                , .Assign (mkLocalPlace 6 u64LLBC)
                                    (.Use (.Copy (mkLocalPlace 1 u64LLBC)) true)
                                , .StorageLive 7
                                , .Assign (mkLocalPlace 7 u64LLBC)
                                    (.Use (.Copy (mkLocalPlace 2 u64LLBC)) true)
                                , .Assign (mkLocalPlace 8 boolLLBC)
                                    (.BinaryOp .Eq (.Copy (mkLocalPlace 7 u64LLBC))
                                      (.Const u64ZeroConst))
                                , .Assert
                                    { cond := .Move (mkLocalPlace 8 boolLLBC), expected := false }
                                    { statements := [.UndefinedBehavior] }
                                , .Assign (mkLocalPlace 5 u64LLBC)
                                    (.BinaryOp (.Rem .UB)
                                      (.Move (mkLocalPlace 6 u64LLBC))
                                      (.Move (mkLocalPlace 7 u64LLBC)))
                                , .StorageDead 7
                                , .StorageDead 6
                                , .StorageLive 9
                                , .Assign (mkLocalPlace 9 u64LLBC)
                                    (.Use (.Copy (mkLocalPlace 2 u64LLBC)) true)
                                , .Assign (mkLocalPlace 1 u64LLBC)
                                    (.Use (.Move (mkLocalPlace 9 u64LLBC)) true)
                                , .StorageDead 9
                                , .StorageLive 10
                                , .Assign (mkLocalPlace 10 u64LLBC)
                                    (.Use (.Copy (mkLocalPlace 5 u64LLBC)) true)
                                , .Assign (mkLocalPlace 2 u64LLBC)
                                    (.Use (.Move (mkLocalPlace 10 u64LLBC)) true)
                                , .StorageDead 10
                                , .StorageDead 5
                                , .StorageDead 3 ] }
                          , { statements := [.Break 0] } ]
                      , .Continue 0 ] }
              , .StorageDead 4
              , .StorageDead 3
              , .Assign (mkLocalPlace 0 u64LLBC) (.Use (.Copy (mkLocalPlace 1 u64LLBC)) true)
              , .Return ] } } }

/-- Verbatim `gcd::main` LLBC `FunDecl` from `LLBC/Showcases/rust_gcd/gcd.llbc`. -/
private def gcdMainLlbcFunDecl : FunDecl :=
  { id := 1
    itemMeta := { name := "gcd::main", shortName := "main", isLocal := true }
    generics := {}
    signature := { inputs := [], output := unitLLBC }
    body := some
      { argCount := 0
        locals :=
          [ { index := 0, ty := unitLLBC }
          , { index := 1, name := some "g", ty := u64LLBC }
          , { index := 2, ty := unitLLBC }
          , { index := 3, ty := u64LLBC } ]
        body :=
          { statements :=
              [ .StorageLive 0
              , .StorageLive 1
              , .Call
                  { func := .Regular
                      { kind := .Fun 0
                        generics := { types := [], constGenerics := [], traitRefs := [] } }
                    args := [.Const (u64LitConst 48), .Const (u64LitConst 18)] }
                  (mkLocalPlace 1 u64LLBC)
                  { statements := [.UndefinedBehavior] }
              , .StorageLive 2
              , .StorageLive 3
              , .Assign (mkLocalPlace 3 u64LLBC) (.Use (.Copy (mkLocalPlace 1 u64LLBC)) true)
              , .Call
                  { func := .Regular
                      { kind := .Fun 2
                        generics := { types := [], constGenerics := [], traitRefs := [] } }
                    args := [.Move (mkLocalPlace 3 u64LLBC)] }
                  (mkLocalPlace 2 unitLLBC)
                  { statements := [.UndefinedBehavior] }
              , .StorageDead 3
              , .StorageDead 2
              , .Assign (mkLocalPlace 0 unitLLBC)
                  (.Aggregate (.Adt unitRefLLBC none none) [])
              , .StorageDead 1
              , .Return ] } } }

private def gcdPrintLlbcFunDecl : FunDecl :=
  { id := 2
    itemMeta := { name := "gcd::minirust_print", shortName := "minirust_print", isLocal := true }
    generics := {}
    signature := { abi := "C", inputs := [u64LLBC], output := unitLLBC }
    body := none }

private def gcdUnitTypeDecl : TypeDecl :=
  { id := 0
    itemMeta := { name := "()", shortName := "Tuple0", isBuiltinTuple := true }
    generics := {}
    kind := .Struct []
    layouts := []
    monoLayouts := [] }

private def gcdCrate : Crate :=
  { crateName := "gcd"
    targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }]
    typeDecls := #[some gcdUnitTypeDecl]
    funDecls := #[some gcdLlbcFunDecl, some gcdMainLlbcFunDecl, some gcdPrintLlbcFunDecl]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

private def gcdPolyFun : PolyFunction :=
  { id := 0
    name := "gcd::gcd"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 4), (1, 4), (2, 4), (3, 5), (4, 4), (5, 4), (6, 4), (7, 4), (8, 5), (9, 4), (10, 4)]
    args := [1, 2]
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true, .Validate (.Local 2) true, .StorageLive 8]
              terminator := .Goto 1, kind := .Regular })
      , (1, { statements :=
                [ .StorageLive 3, .StorageLive 4
                , .Assign (.Local 4) (.Load (.Local 2))
                , .Assign (.Local 3)
                    (.BinOp (.Rel .Ne) (.Load (.Local 4))
                      (.Constant (.Int 0 { signed := .Unsigned, size := ⟨8⟩ }) 4)) ]
              terminator := .Switch (.UnOp (.Cast (.Transmute 6)) (.Load (.Local 3))) [(0, 3)] 2
              kind := .Regular })
      , (8, { statements := []
              terminator := .Intrinsic .Abort [] (.Local 0) none
              kind := .Regular })
      , (2, { statements :=
                [ .StorageDead 4, .StorageLive 5, .StorageLive 6
                , .Assign (.Local 6) (.Load (.Local 1))
                , .StorageLive 7
                , .Assign (.Local 7) (.Load (.Local 2))
                , .Assign (.Local 8)
                    (.BinOp (.Rel .Eq) (.Load (.Local 7))
                      (.Constant (.Int 0 { signed := .Unsigned, size := ⟨8⟩ }) 4)) ]
              terminator := .Switch (.UnOp (.Cast (.Transmute 6)) (.Load (.Local 8))) [(0, 4)] 8
              kind := .Regular })
      , (3, { statements := [], terminator := .Goto 6, kind := .Regular })
      , (4, { statements :=
                [ .Assign (.Local 5) (.BinOp (.Int .Rem) (.Load (.Local 6)) (.Load (.Local 7)))
                , .StorageDead 7, .StorageDead 6, .StorageLive 9
                , .Assign (.Local 9) (.Load (.Local 2))
                , .Assign (.Local 1) (.Load (.Local 9))
                , .StorageDead 9, .StorageLive 10
                , .Assign (.Local 10) (.Load (.Local 5))
                , .Assign (.Local 2) (.Load (.Local 10))
                , .StorageDead 10, .StorageDead 5, .StorageDead 3 ]
              terminator := .Goto 7, kind := .Regular })
      , (5, { statements := [], terminator := .Unreachable, kind := .Cleanup })
      , (6, { statements :=
                [ .StorageDead 4, .StorageDead 3
                , .Assign (.Local 0) (.Load (.Local 1)) ]
              terminator := .Return, kind := .Regular })
      , (7, { statements := [], terminator := .Goto 1, kind := .Regular }) ] }

private def gcdMainPolyFun : PolyFunction :=
  { id := 1
    name := "gcd::main"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 3), (1, 4), (2, 3), (3, 4)]
    args := []
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.StorageLive 1]
              terminator := .Call
                (.Fun { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }) .Rust
                [ .ByValue (.Constant (.Int 48 { signed := .Unsigned, size := ⟨8⟩ }) 4)
                , .ByValue (.Constant (.Int 18 { signed := .Unsigned, size := ⟨8⟩ }) 4) ]
                (.Local 1) (some 1) (some 2)
              kind := .Regular })
      , (1, { statements :=
                [ .StorageLive 2, .StorageLive 3
                , .Assign (.Local 3) (.Load (.Local 1)) ]
              terminator := .Call
                (.Fun { funId := 2, typeArgs := [], constArgs := [], traitRefs := [] }) .C
                [.InPlace (.Local 3)]
                (.Local 2) (some 3) (some 4)
              kind := .Regular })
      , (2, { statements := [], terminator := .Unreachable, kind := .Cleanup })
      , (3, { statements :=
                [ .StorageDead 3, .StorageDead 2
                , .Assign (.Local 0) (.Tuple [] 3)
                , .StorageDead 1 ]
              terminator := .Return, kind := .Regular })
      , (4, { statements := [], terminator := .Unreachable, kind := .Cleanup }) ] }

private def gcdBundle : PolyBundle :=
  { crateName := "gcd"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes :=
      #[ .TypeVar 0 0
       , .Ref .Immutable 0
       , .Ref .Mutable 0
       , .Adt 0 [] [] []
       , .Int { signed := .Unsigned, size := ⟨8⟩ }
       , .Bool
       , .Int cU8IntTy
       , .RawPtr 6
       , .Never ]
    monoTypes := #[]
    traitRefs := #[]
    oracle := { entries := [] }
    adts := #[]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[gcdPolyFun, gcdMainPolyFun]
    startFn := some 1 }

private def gcdCert : LowerCert :=
  LowerCert.ofList
    [ .basic 0
    , .basic 1
    , .loop 1 (some 6)
        (LowerCert.ofList
          [ .basic 1
          , .basic 1
          , .basic 1
          , .basic 1
          , .switch [(0, 1)] [2, 3] (some 7)
              (LowerBranchCerts.ofList
                [ [ .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1
                  , .assert 4 8
                  , .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1
                  , .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1 ]
                , [ .brk 6 ] ])
          , .cont 1 ])
    , .basic 1
    , .basic 1
    , .basic 1
    , .ret ]

private def gcdMainCert : LowerCert :=
  LowerCert.ofList
    [ .basic 0
    , .basic 1
    , .call 1 (some 2) (LowerCert.ofList [.ub])
    , .basic 1
    , .basic 1
    , .basic 1
    , .call 3 (some 4) (LowerCert.ofList [.ub])
    , .basic 1
    , .basic 1
    , .basic 1
    , .basic 1
    , .ret ]

/-- Positive test: verbatim `gcd::gcd` certified by `checkConcreteLowersToFun_sound`. -/
theorem gcd_concrete_lowers :
    LowersToFun (concreteLoweringOracle gcdCrate gcdBundle gcdLlbcFunDecl)
      gcdLlbcFunDecl gcdPolyFun :=
  checkConcreteLowersToFun_sound gcdCrate gcdBundle gcdLlbcFunDecl gcdPolyFun gcdCert (by decide)

/-- Positive test: verbatim `gcd::main` certified by `checkConcreteLowersToFun_sound`. -/
theorem gcd_main_concrete_lowers :
    LowersToFun (concreteLoweringOracle gcdCrate gcdBundle gcdMainLlbcFunDecl)
      gcdMainLlbcFunDecl gcdMainPolyFun :=
  checkConcreteLowersToFun_sound gcdCrate gcdBundle gcdMainLlbcFunDecl gcdMainPolyFun
    gcdMainCert (by decide)

/-- Negative test 1 (non-vacuity): mutating an arithmetic opcode (`Rem` → `Div`) in `gcdPolyFun`
    causes `checkConcreteLowersToFun` to return `false`. -/
private def gcdPolyFunBadOp : PolyFunction :=
  { gcdPolyFun with
    blocks := gcdPolyFun.blocks.map fun (bid, blk) =>
      if bid == 4 then
        (bid, { blk with
          statements := blk.statements.map fun st => match st with
            | .Assign (.Local 5) (.BinOp (.Int .Rem) l r) => .Assign (.Local 5) (.BinOp (.Int .Div) l r)
            | other => other })
      else (bid, blk) }

example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdLlbcFunDecl gcdPolyFunBadOp gcdCert = false := by
  decide

/-- Negative test 2 (non-vacuity): mutating a local ID (`Local 1` → `Local 2`) in `gcdPolyFun`
    causes `checkConcreteLowersToFun` to return `false`. -/
private def gcdPolyFunBadLocal : PolyFunction :=
  { gcdPolyFun with
    blocks := gcdPolyFun.blocks.map fun (bid, blk) =>
      if bid == 6 then
        (bid, { blk with
          statements := blk.statements.map fun st => match st with
            | .Assign (.Local 0) (.Load (.Local 1)) => .Assign (.Local 0) (.Load (.Local 2))
            | other => other })
      else (bid, blk) }

example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdLlbcFunDecl gcdPolyFunBadLocal gcdCert = false := by
  decide

/-- Negative test 3 (non-vacuity): mutating callee `funId` (`0` → `2`) in `gcdMainPolyFun`
    causes `checkConcreteLowersToFun` to return `false`. -/
private def gcdMainPolyFunBadCallee : PolyFunction :=
  { gcdMainPolyFun with
    blocks := gcdMainPolyFun.blocks.map fun (bid, blk) =>
      if bid == 0 then
        (bid, { blk with
          terminator := .Call
            (.Fun { funId := 2, typeArgs := [], constArgs := [], traitRefs := [] }) .Rust
            [ .ByValue (.Constant (.Int 48 { signed := .Unsigned, size := ⟨8⟩ }) 4)
            , .ByValue (.Constant (.Int 18 { signed := .Unsigned, size := ⟨8⟩ }) 4) ]
            (.Local 1) (some 1) (some 2) })
      else (bid, blk) }

example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdMainLlbcFunDecl gcdMainPolyFunBadCallee
      gcdMainCert = false := by
  decide

/-- Positive test: packed struct `.Drop .Precise` (`dropPrecisePacked`) + `checkConcreteLowersToFun`. -/
private def packedStructTypeDecl : TypeDecl :=
  { id := 1
    itemMeta := { name := "Packed", shortName := "Packed" }
    generics := {}
    kind := .Struct [{ name := "x", ty := u64LLBC }]
    layouts :=
      [ ("x86_64-unknown-linux-gnu",
          { size := some 8
            align := some 1
            discriminator := none
            inhabited := .True
            variantLayouts := []
            unionChunks := none
            repr := { reprAlgo := .Rust, alignModif := some (.Pack 1) } }) ]
    monoLayouts := [] }

private def packedTyLLBC : MiniRust.LLBC.Ty :=
  .Adt { id := 1, generics := { types := [], constGenerics := [], traitRefs := [] } }

private def dropInPlaceFnPtr : FnPtr :=
  { kind := .Fun 1, generics := { types := [u64LLBC], constGenerics := [], traitRefs := [] } }

private def dropPackedLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "drop_packed", shortName := "drop_packed" }
    generics := {}
    signature := { inputs := [packedTyLLBC], output := unitLLBC }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := unitLLBC }, { index := 1, ty := packedTyLLBC }]
        body :=
          { statements :=
              [ .Drop
                  { kind := .Projection (mkLocalPlace 1 packedTyLLBC) (.Field none 0), ty := u64LLBC }
                  dropInPlaceFnPtr .Precise { statements := [] }
              , .Assign (mkLocalPlace 0 unitLLBC) (.Aggregate (.Adt unitRefLLBC none none) [])
              , .Return ] } } }

private def dropPackedCrate : Crate :=
  { crateName := "packed_test"
    targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }]
    typeDecls := #[some gcdUnitTypeDecl, some packedStructTypeDecl]
    funDecls := #[some dropPackedLlbcFun]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

private def dropPackedPolyFun : PolyFunction :=
  { id := 0
    name := "drop_packed"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 0), (1, 1), (2, 0), (3, 2)]
    args := [1]
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true]
              terminator := .Switch
                (.UnOp (.Cast (.Transmute 4))
                  (.BinOp (.Rel .Gt) (.AlignOf 2)
                    (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 5)))
                [(1, 3)] 2
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 0) (.Tuple [] 0)]
              terminator := .Return, kind := .Regular })
      , (2, { statements := [.StorageLive 2]
              terminator := .Call
                (.Fun { funId := 1, typeArgs := [2], constArgs := [], traitRefs := [] }) .Rust
                [.ByValue (.AddrOf (.Field (.Local 1) 0) 3)] (.Local 2) (some 4) none
              kind := .Regular })
      , (3, { statements :=
                [ .StorageLive 3
                , .Assign (.Local 3) (.Load (.Field (.Local 1) 0))
                , .Deinit (.Field (.Local 1) 0)
                , .StorageLive 2 ]
              terminator := .Call
                (.Fun { funId := 1, typeArgs := [2], constArgs := [], traitRefs := [] }) .Rust
                [.ByValue (.AddrOf (.Local 3) 3)] (.Local 2) (some 5) none
              kind := .Regular })
      , (4, { statements := [.StorageDead 2], terminator := .Goto 1, kind := .Regular })
      , (5, { statements := [.StorageDead 3, .StorageDead 2], terminator := .Goto 1, kind := .Regular }) ] }

private def dropPackedBundle : PolyBundle :=
  { crateName := "packed_test"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes :=
      #[ .Adt 0 [] [] []
       , .Adt 1 [] [] []
       , .Int { signed := .Unsigned, size := ⟨8⟩ }
       , .RawPtr 2
       , .Int cU8IntTy
       , .Int { signed := .Unsigned, size := ⟨8⟩ } ]
    monoTypes := #[]
    traitRefs := #[]
    oracle := { entries := [] }
    adts := #[]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[]
    startFn := some 0 }

example :
    LowersToFun (concreteLoweringOracle dropPackedCrate dropPackedBundle dropPackedLlbcFun)
      dropPackedLlbcFun dropPackedPolyFun :=
  checkConcreteLowersToFun_sound dropPackedCrate dropPackedBundle dropPackedLlbcFun
    dropPackedPolyFun
    (LowerCert.ofList
      [ .dropPrecisePacked 2 4 3 5 1 2 3 none none .nil
      , .basic 1
      , .ret ])
    (by decide)

/-- Negative test 4 (P1-3): setting `specialOp? := some "SizeOf"` in `gcdPolyFun`
    is rejected by `checkConcreteLowersToFun`. -/
example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdLlbcFunDecl
      { gcdPolyFun with specialOp? := some "SizeOf" } gcdCert = false := by
  decide

/-- Negative test 5 (P1-3): mutating a local's `PolyTyId` in `gcdPolyFun.locals` (`u64` → `bool`)
    is rejected by `checkConcreteLowersToFun`. -/
example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdLlbcFunDecl
      { gcdPolyFun with locals := gcdPolyFun.locals.map fun (i, t) => if i == 1 then (i, 5) else (i, t) }
      gcdCert = false := by
  decide

/-- Negative test 6 (P1-3): dropping an LLBC local from `gcdPolyFun.locals`
    is rejected by `checkConcreteLowersToFun`. -/
example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdLlbcFunDecl
      { gcdPolyFun with locals := gcdPolyFun.locals.filter fun (i, _) => i != 5 }
      gcdCert = false := by
  decide

/-- Negative test 7 (P1-3): flipping `implicitWrites` (`true` → `false`) when `noWritable = false`
    is rejected by `checkConcreteLowersToFun`. -/
example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdLlbcFunDecl
      { gcdPolyFun with implicitWrites := false } gcdCert = false := by
  decide

private def testHoistCrate : Crate :=
  { crateName := "hoist_test"
    targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }]
    typeDecls := #[some gcdUnitTypeDecl]
    funDecls :=
      #[ some { id := 0, itemMeta := { name := "caller", shortName := "caller" }, generics := {},
                signature := { output := u64LLBC } }
       , some { id := 1, itemMeta := { name := "const_init", shortName := "const_init", isPromotedConst := true },
                generics := {}, signature := { output := u64LLBC }, isGlobalInitializer := true }
       , some { id := 2, itemMeta := { name := "non_init_fn", shortName := "non_init_fn" },
                generics := {}, signature := { output := u64LLBC } } ]
    globalDecls :=
      #[ some { id := 0, itemMeta := { name := "C_U64", shortName := "C_U64" },
                ty := u64LLBC, isStatic := false, initFun? := some 1 } ]
    traitDecls := #[]
    traitImpls := #[] }

private def testHoistBundle : PolyBundle :=
  { crateName := "hoist_test"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes := #[ .Adt 0 [] [] [], .Int { signed := .Unsigned, size := ⟨8⟩ }, .FnPtr, .RawPtr 1 ]
    monoTypes := #[]
    traitRefs := #[]
    oracle := { entries := [] }
    adts := #[]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[]
    startFn := none }

private def testConstGlobalExpr : ConstExpr :=
  { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC }

/-- Negative test 8 (P1-1): unknown `Fun` callee (id 99) in a hoist split call is rejected. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const testConstGlobalExpr) false))
      [([.StorageLive 5], .Call (.Fun { funId := 99, typeArgs := [], constArgs := [], traitRefs := [] })
        .Rust [] (.Local 5) (some 1) none)]
      [.Assign (.Local 0) (.Load (.Local 5)), .StorageDead 5] = false := by
  decide

/-- Negative test 9 (P1-1): non-initializer `Fun` callee (id 2) in a hoist split call is rejected. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const testConstGlobalExpr) false))
      [([.StorageLive 5], .Call (.Fun { funId := 2, typeArgs := [], constArgs := [], traitRefs := [] })
        .Rust [] (.Local 5) (some 1) none)]
      [.Assign (.Local 0) (.Load (.Local 5)), .StorageDead 5] = false := by
  decide

/-- Negative test 10 (P1-1): smuggled `.Assign (.Local 0) ...` in hoist step `stmts` is rejected. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const testConstGlobalExpr) false))
      [([.Assign (.Local 0) (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1), .StorageLive 5],
        .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
          .Rust [] (.Local 5) (some 1) none)]
      [.Assign (.Local 0) (.Load (.Local 5)), .StorageDead 5] = false := by
  decide

/-- Negative test 11 (P1-1): mismatched hoisted `tmp` (`Local 5` vs `.Load (.Local 1)`) in split assign is rejected. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const testConstGlobalExpr) false))
      [([.StorageLive 5], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
        .Rust [] (.Local 5) (some 1) none)]
      [.Assign (.Local 0) (.Load (.Local 1)), .StorageDead 5] = false := by
  decide

/-- Positive test (P1-1): direct-to-`d` unpacked const/global-init call in `concreteStmtSplitLowers`. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const testConstGlobalExpr) false))
      [([], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
        .Rust [] (.Local 0) (some 1) none)]
      [] = true := by
  decide

private def testBoxRefLLBC : TypeDeclRef :=
  { id := 1, generics := { types := [u64LLBC], constGenerics := [], traitRefs := [] }, builtin := some .Box }

private def testBoxTyLLBC : MiniRust.LLBC.Ty := .Adt testBoxRefLLBC

private def testBoxBundle : PolyBundle :=
  { crateName := "box_test"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes := #[ .Int { signed := .Unsigned, size := ⟨8⟩ }, .RawPtr 0, .Box 0 none ]
    monoTypes := #[]
    traitRefs := #[]
    oracle := { entries := [] }
    adts := #[]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[]
    startFn := none }

/-- Positive test (P1-1): non-hoisted `Box` aggregate lowering accepted by `concreteStmtLowers`. -/
example :
    concreteStmtLowers gcdCrate testBoxBundle 32 0
      (.Assign (mkLocalPlace 0 testBoxTyLLBC)
        (.Aggregate (.Adt testBoxRefLLBC none none) [.Copy (mkLocalPlace 1 (.RawPtr u64LLBC .Mut))]))
      [ .StorageLive 2
      , .Assign (.Local 2) (.Load (.Local 1))
      , .Assign (.Local 0) (.UnOp (.Cast (.Transmute 2)) (.Load (.Local 2)))
      , .StorageDead 2
      , .Validate (.Local 0) false ] = true := by
  decide

/-- Negative test 12 (P1-1): `Box` aggregate with mismatched `ptrTmp` (`2` vs `3`) is rejected. -/
example :
    concreteStmtLowers gcdCrate testBoxBundle 32 0
      (.Assign (mkLocalPlace 0 testBoxTyLLBC)
        (.Aggregate (.Adt testBoxRefLLBC none none) [.Copy (mkLocalPlace 1 (.RawPtr u64LLBC .Mut))]))
      [ .StorageLive 2
      , .Assign (.Local 2) (.Load (.Local 1))
      , .Assign (.Local 0) (.UnOp (.Cast (.Transmute 2)) (.Load (.Local 3)))
      , .StorageDead 2
      , .Validate (.Local 0) false ] = false := by
  decide

private def testFnPtrConst : ConstExpr :=
  { kind := .FnPtr { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [] } }
    ty := .FnPtr "Rust" none }

private def testIndCall : LLBCCall :=
  { func := .Const testFnPtrConst, args := [] }

/-- Negative test 13 (P1-2): unconditional `.Load (.Local 1)` for non-hoistable `.Const fnConst`
    in `concreteCallIndLowers` is rejected. -/
example :
    concreteCallIndLowers testHoistCrate testHoistBundle 32 testIndCall (mkLocalPlace 0 u64LLBC)
      (.Load (.Local 1)) .Rust [] (.Local 0) = false := by
  decide

/-- Negative test 14 (P1-2): smuggled `.Assign (.Local 0) ...` in `preStmts` of `concreteCallWrapLowers`
    is rejected. -/
example :
    concreteCallWrapLowers testHoistCrate testHoistBundle 32 testIndCall (mkLocalPlace 0 u64LLBC)
      [] [.Assign (.Local 0) (.Constant (.Int 7 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
      (.Local 0) [] = false := by
  decide

/-- Negative test 15 (P2-1): mismatched `Transmute` target type in `PtrMetadata` is rejected. -/
example :
    rvalueMatchesPoly testHoistCrate testHoistBundle 32
      (.UnaryOp .PtrMetadata (.Copy (mkLocalPlace 1 (.Pattern (.RawPtr u64LLBC .Shared) .NotNull))))
      u64LLBC
      (.UnOp (.GetUserMetadata 1) (.UnOp (.Cast (.Transmute 0)) (.Load (.Local 1)))) = false := by
  decide

/-- Negative test 16 (P1-1): forged constant via bogus `VTableMethodLookup` step is rejected. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const (u64LitConst 42)) false))
      [([.StorageLive 5], .CallIndirect (.UnOp (.VTableMethodLookup 0) (.Load (.Local 1)))
        .Rust [] (.Local 5) (some 1) none)]
      [.Assign (.Local 0) (.Load (.Local 5)), .StorageDead 5] = false := by
  decide

/-- Negative test 17 (P1-1): forged constant via wildcard hoist prep `.Assign (.Local 5) (.Constant ...)` is rejected. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const (u64LitConst 42)) false))
      [([.StorageLive 6], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
        .Rust [] (.Local 6) (some 1) none)]
      [ .StorageLive 5
      , .Assign (.Local 5) (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1)
      , .Assign (.Local 0) (.Load (.Local 5))
      , .StorageDead 5
      , .StorageDead 6 ] = false := by
  decide

/-- Negative test 18 (P1-1): hoisted `global 0` temp cannot match plain literal `.Const (Int 42)`. -/
example :
    concreteStmtSplitLowers testHoistCrate testHoistBundle 32 0
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const (u64LitConst 42)) false))
      [([.StorageLive 5], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
        .Rust [] (.Local 5) (some 1) none)]
      [.Assign (.Local 0) (.Load (.Local 5)), .StorageDead 5] = false := by
  decide

private def testPackedArgCall : LLBCCall :=
  { func := .Regular { kind := .Fun 1, generics := { types := [], constGenerics := [], traitRefs := [] } }
    args := [.Move { kind := .Projection (mkLocalPlace 1 packedTyLLBC) (.Field none 0), ty := u64LLBC }] }

/-- Negative test 19 (P1-2): unbound packed arg (`argTmp = 5` in `preStmts` vs `.Local 0` in `args`) is rejected. -/
example :
    concreteCallFullLowers dropPackedCrate dropPackedBundle 32
      testPackedArgCall (mkLocalPlace 0 unitLLBC)
      []
      [ .StorageLive 5
      , .Assign (.Local 5) (.Load (.Field (.Local 1) 0))
      , .Deinit (.Field (.Local 1) 0) ]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      [.InPlace (.Local 0)]
      (.Local 0)
      [.StorageDead 5] = false := by
  decide

private def testTraitConstFnExpr : ConstExpr :=
  { kind := .TraitConst { kind := .SelfId, traitDeclId := 0, traitGenerics := { types := [], constGenerics := [], traitRefs := [] } } 0
    ty := .FnPtr "Rust" none }

/-- Negative test 20 (P1-2): `.TraitConst` with `steps = []` and arbitrary `.Load (.Local 99)` is rejected. -/
example :
    concreteCallIndFullLowers testHoistCrate testHoistBundle 32
      { func := .Const testTraitConstFnExpr, args := [] } (mkLocalPlace 0 u64LLBC)
      [] [] (.Load (.Local 99)) .Rust [] (.Local 0) [] = false := by
  decide

/-- Negative test 21 (P2-2): `constInitKind := .ConstOrPromoted` is rejected by `checkConcreteLowersToFun`. -/
example :
    checkConcreteLowersToFun gcdCrate gcdBundle gcdLlbcFunDecl
      { gcdPolyFun with constInitKind := .ConstOrPromoted } gcdCert = false := by
  decide

/-- Negative test 22 (P2-3): `Bool` `.Not` lowered as `.UnOp (.Int .BitNot)` is rejected. -/
example :
    rvalueMatchesPoly gcdCrate gcdBundle 32
      (.UnaryOp .Not (.Copy (mkLocalPlace 1 boolLLBC)))
      boolLLBC
      (.UnOp (.Int .BitNot) (.Load (.Local 1))) = false := by
  decide

private def testBoxAdtMismatchBundle : PolyBundle :=
  { testBoxBundle with
    polyTypes := #[ .Adt 1 [1] [] [], .Int { signed := .Unsigned, size := ⟨8⟩ } ] }

/-- Negative test 23 (P2-3): `Box<u64>` matched against `.Adt` `PolyTyDef` is rejected. -/
example :
    tyMatchesPolyTyId gcdCrate testBoxAdtMismatchBundle 32 testBoxTyLLBC 0 = false := by
  decide

/-- Negative test 24 (P2-3): pointer `.RawPtr` cast lowered as `.Transmute` is rejected. -/
example :
    rvalueMatchesPoly gcdCrate gcdBundle 32
      (.UnaryOp (.Cast (.RawPtr (.RawPtr u64LLBC .Mut))) (.Copy (mkLocalPlace 1 (.RawPtr u64LLBC .Shared))))
      (.RawPtr u64LLBC .Mut)
      (.UnOp (.Cast (.Transmute 7)) (.Load (.Local 1))) = false := by
  decide

/-! #### Pass 2 Adversarial Counterexample Tests -/

private def p11aLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "id_const", shortName := "id_const", isLocal := true }
    generics := {}
    signature := { inputs := [u64LLBC], output := u64LLBC }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := u64LLBC }, { index := 1, ty := u64LLBC }]
        body :=
          { statements :=
              [ .Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const testConstGlobalExpr) false)
              , .Return ] } } }

private def p11aPolyFun : PolyFunction :=
  { id := 0
    name := "id_const"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 1), (1, 1)]
    args := [1]
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true, .StorageLive 1]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 1) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 0) (.Load (.Local 1)), .StorageDead 1]
              terminator := .Return
              kind := .Regular }) ] }

/-- Negative test 25 (P1-1a): hoist temp `1` clobbering LLBC arg `Local 1` (`< minSynthLocal = 2`)
    is rejected by `checkConcreteLowersToFun` (non-vacuous via `p11aPolyFunGood`). -/
example :
    checkConcreteLowersToFun testHoistCrate testHoistBundle p11aLlbcFun p11aPolyFun
      (LowerCert.ofList
        [ .basicSplit [1] 2
        , .ret ]) = false := by
  decide

private def p11aPolyFunGood : PolyFunction :=
  { p11aPolyFun with
    locals := [(0, 1), (1, 1), (2, 1)]
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true, .StorageLive 2]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 2) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 0) (.Load (.Local 2)), .StorageDead 2]
              terminator := .Return
              kind := .Regular }) ] }

example :
    LowersToFun (concreteLoweringOracle testHoistCrate testHoistBundle p11aLlbcFun)
      p11aLlbcFun p11aPolyFunGood :=
  checkConcreteLowersToFun_sound testHoistCrate testHoistBundle p11aLlbcFun p11aPolyFunGood
    (LowerCert.ofList [.basicSplit [1] 2, .ret]) (by decide)

/-- Negative test 26 (P1-1b): packed dest `retTmp = 1` clobbering LLBC arg `Local 1` (`< minSynthLocal = 2`)
    on a packed field projection is rejected (`= false`), while `retTmp = 2` is accepted (`= true`). -/
private def p11bPackedFieldDest : Place :=
  { kind := .Projection (mkLocalPlace 0 packedTyLLBC) (.Field none 0), ty := u64LLBC }

example :
    concreteCallFullLowers dropPackedCrate dropPackedBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [], constGenerics := [], traitRefs := [] } }
        args := [.Copy (mkLocalPlace 1 u64LLBC)] }
      p11bPackedFieldDest
      []
      [.StorageLive 1]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      [.ByValue (.Load (.Local 1))]
      (.Local 1)
      [.Assign (.Field (.Local 0) 0) (.Load (.Local 1)), .StorageDead 1]
      []
      2 = false := by
  decide

example :
    concreteCallFullLowers dropPackedCrate dropPackedBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [], constGenerics := [], traitRefs := [] } }
        args := [.Copy (mkLocalPlace 1 u64LLBC)] }
      p11bPackedFieldDest
      []
      [.StorageLive 2]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      [.ByValue (.Load (.Local 1))]
      (.Local 2)
      [.Assign (.Field (.Local 0) 0) (.Load (.Local 2)), .StorageDead 2]
      []
      2 = true := by
  decide

/-- Negative test 27 (P1-1c): `dropPrecisePacked` keeping block `0`'s `.Switch` and mutating
    `retLoc`/`tmpLoc` in blocks `2, 3, 4, 5` to `1` (`< minSynthLocal = 2`) OR aliasing
    `retLoc = tmpLoc = 2` (`≥ minSynthLocal`) is rejected (`= false`), complementing positive `dropPackedPolyFun`. -/
private def mkDropPackedMut (retLoc tmpLoc : Nat) : PolyFunction :=
  { dropPackedPolyFun with
    blocks := dropPackedPolyFun.blocks.map fun (bid, blk) =>
      match bid with
      | 2 => (bid, { blk with
          statements := [.StorageLive retLoc]
          terminator := .Call
            (.Fun { funId := 1, typeArgs := [2], constArgs := [], traitRefs := [] }) .Rust
            [.ByValue (.AddrOf (.Field (.Local 1) 0) 3)] (.Local retLoc) (some 4) none })
      | 3 => (bid, { blk with
          statements :=
            [ .StorageLive tmpLoc
            , .Assign (.Local tmpLoc) (.Load (.Field (.Local 1) 0))
            , .Deinit (.Field (.Local 1) 0)
            , .StorageLive retLoc ]
          terminator := .Call
            (.Fun { funId := 1, typeArgs := [2], constArgs := [], traitRefs := [] }) .Rust
            [.ByValue (.AddrOf (.Local tmpLoc) 3)] (.Local retLoc) (some 5) none })
      | 4 => (bid, { blk with statements := [.StorageDead retLoc] })
      | 5 => (bid, { blk with statements := [.StorageDead tmpLoc, .StorageDead retLoc] })
      | _ => (bid, blk) }

example :
    checkConcreteLowersToFun dropPackedCrate dropPackedBundle dropPackedLlbcFun
      (mkDropPackedMut 1 1)
      (LowerCert.ofList
        [ .dropPrecisePacked 2 4 3 5 1 1 1 none none .nil
        , .basic 1
        , .ret ]) = false := by
  decide

example :
    checkConcreteLowersToFun dropPackedCrate dropPackedBundle dropPackedLlbcFun
      (mkDropPackedMut 2 2)
      (LowerCert.ofList
        [ .dropPrecisePacked 2 4 3 5 1 2 2 none none .nil
        , .basic 1
        , .ret ]) = false := by
  decide

/-- Negative test 28 (P1-2): `Switch` wrapper block containing `.StorageDead 2` on live LLBC local
    when `steps = []` is rejected (`= false`), while removing `.StorageDead 2` is accepted (`= true`). -/
private def p12SwitchLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "sw_dead", shortName := "sw_dead", isLocal := true }
    generics := {}
    signature := { inputs := [boolLLBC, u64LLBC], output := u64LLBC }
    body := some
      { argCount := 2
        locals :=
          [ { index := 0, ty := u64LLBC }
          , { index := 1, ty := boolLLBC }
          , { index := 2, ty := u64LLBC } ]
        body :=
          { statements :=
              [ .Switch
                  { scrutinee := .Copy (mkLocalPlace 1 boolLLBC)
                    branches := [(boolFalseConst, 1)]
                    fallback := 0 }
                  [ { statements := [.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Copy (mkLocalPlace 2 u64LLBC)) false)] }
                  , { statements := [.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const (u64LitConst 1)) false)] } ]
              , .Return ] } } }

private def p12SwitchPolyFun : PolyFunction :=
  { id := 0
    name := "sw_dead"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 4), (1, 5), (2, 4)]
    args := [1, 2]
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true, .Validate (.Local 2) true]
              terminator := .Switch (.UnOp (.Cast (.Transmute 6)) (.Load (.Local 1))) [(0, 3)] 4
              kind := .Regular })
      , (3, { statements := [.StorageDead 2], terminator := .Goto 1, kind := .Regular })
      , (4, { statements := [], terminator := .Goto 2, kind := .Regular })
      , (2, { statements := [.Assign (.Local 0) (.Load (.Local 2))], terminator := .Goto 5, kind := .Regular })
      , (1, { statements := [.Assign (.Local 0) (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 4)]
              terminator := .Goto 5, kind := .Regular })
      , (5, { statements := [], terminator := .Return, kind := .Regular }) ] }

private def p12SwitchPolyFunClean : PolyFunction :=
  { p12SwitchPolyFun with
    blocks := p12SwitchPolyFun.blocks.map fun (bid, blk) =>
      if bid == 3 then (bid, { blk with statements := [] }) else (bid, blk) }

private def p12SwitchCert : LowerCert :=
  LowerCert.ofList
    [ .switch [(0, 1)] [2, 1] (some 5)
        (LowerBranchCerts.ofList [[.basic 1], [.basic 1]])
    , .ret ]

example :
    checkConcreteLowersToFun gcdCrate gcdBundle p12SwitchLlbcFun p12SwitchPolyFun p12SwitchCert = false := by
  decide

example :
    LowersToFun (concreteLoweringOracle gcdCrate gcdBundle p12SwitchLlbcFun)
      p12SwitchLlbcFun p12SwitchPolyFunClean :=
  checkConcreteLowersToFun_sound gcdCrate gcdBundle p12SwitchLlbcFun p12SwitchPolyFunClean
    p12SwitchCert (by decide)

/-- Negative test 29 (P1-3a): `Call` `preStmts` injecting UB (`1 / 0`) with fresh local `99` and `steps = []`
    is rejected by `concreteCallFullLowers`. -/
example :
    concreteCallFullLowers testHoistCrate testHoistBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [], constGenerics := [], traitRefs := [] } }
        args := [] }
      (mkLocalPlace 0 u64LLBC)
      []
      [.Assign (.Local 99)
        (.BinOp (.Int .Div)
          (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 1)
          (.Constant (.Int 0 { signed := .Unsigned, size := ⟨8⟩ }) 1))]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      []
      (.Local 0)
      []
      []
      2 = false := by
  decide

/-- Negative test 30 (P1-3b): spurious `.StaticInitAddr 0` hoist step on `id(x) = copy _1`
    with fresh local `99` (unreferenced by matched LLBC statement) is rejected by `concreteStmtSplitLowers`. -/
private def testStaticCrate : Crate :=
  { testHoistCrate with
    globalDecls :=
      #[ some { id := 0, itemMeta := { name := "S_U64", shortName := "S_U64" },
                ty := u64LLBC, isStatic := true, initFun? := some 1 } ] }

example :
    concreteStmtSplitLowers testStaticCrate testHoistBundle 32 1
      (.Assign (mkLocalPlace 0 u64LLBC) (.Use (.Copy (mkLocalPlace 1 u64LLBC)) false))
      [([.StorageLive 99], .Call (.StaticInitAddr 0) .Rust [] (.Local 99) (some 1) none)]
      [.Assign (.Local 0) (.Load (.Local 1)), .StorageDead 99]
      2 = false := by
  decide

/-- Negative test 31 (P2-1): `SmartPtr<dyn Sub>` -> `SmartPtr<dyn Super>` blind `Transmute`
    with `.VTableUpcast []` is rejected by `rvalueMatchesPoly`. -/
private def testDynSubTraitDecl : TraitDecl :=
  { id := 0, itemMeta := { name := "Sub", shortName := "Sub" }, methods := [] }

private def testDynSuperTraitDecl : TraitDecl :=
  { id := 1, itemMeta := { name := "Super", shortName := "Super" }, methods := [] }

private def testSmartPtrDecl : TypeDecl :=
  { id := 2, itemMeta := { name := "SmartPtr", shortName := "SmartPtr" }, generics := {}
    kind := .Struct [], layouts := [], monoLayouts := [] }

private def testDynSubTy : MiniRust.LLBC.Ty := .DynTrait (some 0) [] [] []
private def testDynSuperTy : MiniRust.LLBC.Ty := .DynTrait (some 1) [] [] []

private def testSmartPtrSubTy : MiniRust.LLBC.Ty :=
  .Adt { id := 2, generics := { types := [testDynSubTy], constGenerics := [], traitRefs := [] } }

private def testSmartPtrSuperTy : MiniRust.LLBC.Ty :=
  .Adt { id := 2, generics := { types := [testDynSuperTy], constGenerics := [], traitRefs := [] } }

private def testSmartPtrCrate : Crate :=
  { crateName := "smart_ptr_test"
    targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }]
    typeDecls := #[some gcdUnitTypeDecl, none, some testSmartPtrDecl]
    funDecls := #[]
    globalDecls := #[]
    traitDecls := #[some testDynSubTraitDecl, some testDynSuperTraitDecl]
    traitImpls := #[] }

private def testSmartPtrBundle : PolyBundle :=
  { crateName := "smart_ptr_test"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes :=
      #[ .DynTrait 0 [] true true
       , .DynTrait 1 [] true true
       , .Adt 2 [0] [] []
       , .Adt 2 [1] [] [] ]
    monoTypes := #[]
    traitRefs := #[]
    oracle := { entries := [] }
    adts := #[]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[]
    startFn := none }

example :
    rvalueMatchesPoly testSmartPtrCrate testSmartPtrBundle 32
      (.UnaryOp (.Cast (.Unsize testSmartPtrSuperTy (.VTableUpcast []) []))
        (.Copy (mkLocalPlace 1 testSmartPtrSubTy)))
      testSmartPtrSuperTy
      (.UnOp (.Cast (.Transmute 3)) (.Load (.Local 1))) = false := by
  decide

/-- Positive test (P2-2): `Transmute` prep (`NonNull<&STATIC>`) over a hoisted `&STATIC` in a non-Box
    `concreteStmtSplitLowers` assignment is accepted (`isBoxAgg = false`). -/
private def testNonNullDecl : TypeDecl :=
  { id := 1, itemMeta := { name := "core::ptr::non_null::NonNull", shortName := "NonNull" }, generics := {}
    kind := .Struct [{ name := "pointer", ty := .RawPtr u64LLBC .Shared }]
    layouts := [], monoLayouts := [] }

private def testNonNullRef : TypeDeclRef :=
  { id := 1, generics := { types := [u64LLBC], constGenerics := [], traitRefs := [] } }

private def testNonNullTy : MiniRust.LLBC.Ty := .Adt testNonNullRef

private def testNonNullStaticCrate : Crate :=
  { testStaticCrate with
    typeDecls := #[some gcdUnitTypeDecl, some testNonNullDecl] }

private def testNonNullStaticBundle : PolyBundle :=
  { testHoistBundle with
    polyTypes :=
      #[ .Adt 0 [] [] []
       , .Int { signed := .Unsigned, size := ⟨8⟩ }
       , .FnPtr
       , .RawPtr 1
       , .Pattern 3 (some .PatternedPtrNonNull) ] }

private def testRefStaticConst : ConstExpr :=
  { kind := .RefGlobal 0 { types := [], constGenerics := [], traitRefs := [] }
    ty := .RawPtr u64LLBC .Shared }

private def testNonNullStaticConst : ConstExpr :=
  { kind := .Adt none [testRefStaticConst], ty := testNonNullTy }

example :
    concreteStmtSplitLowers testNonNullStaticCrate testNonNullStaticBundle 32 0
      (.Assign (mkLocalPlace 0 testNonNullTy) (.Use (.Const testNonNullStaticConst) false))
      [([.StorageLive 5], .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none)]
      [ .StorageLive 6
      , .Assign (.Local 6) (.AddrOf (.Deref (.Load (.Local 5)) 1) 3)
      , .StorageDead 5
      , .StorageLive 7
      , .Assign (.Local 7) (.UnOp (.Cast (.Transmute 4)) (.Load (.Local 6)))
      , .StorageDead 6
      , .Assign (.Local 0) (.Load (.Local 7))
      , .StorageDead 7 ]
      2 = true := by
  decide

/-! #### Pass 3 Adversarial Regression Tests (`P1-1`, `P2-1`, `P2-3`) -/

/-- `P1-1` Reproducer 1: spurious `.StaticInitAddr 0` + hoist prep `.Assign (.Local 6) (.Tuple [.Load (.Local 5)] 0)`
    in `Call` `preStmts` (unused by `args`/`retPlace`/`nonPrepPreStmts`/`postStmts`) is rejected (`= false`),
    while the clean call without spurious hoist prep succeeds (`= true`). -/
example :
    concreteCallFullLowers testStaticCrate testHoistBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [], constGenerics := [], traitRefs := [] } }
        args := [] }
      (mkLocalPlace 0 u64LLBC)
      [([.StorageLive 5], .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none)]
      [ .StorageLive 6
      , .Assign (.Local 6) (.Tuple [.Load (.Local 5)] 0) ]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      []
      (.Local 0)
      [ .StorageDead 6
      , .StorageDead 5 ]
      []
      2 = false := by
  decide

example :
    concreteCallFullLowers testStaticCrate testHoistBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [], constGenerics := [], traitRefs := [] } }
        args := [] }
      (mkLocalPlace 0 u64LLBC)
      []
      []
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      []
      (.Local 0)
      []
      []
      2 = true := by
  decide

/-- `P1-1` Reproducer 2: `NonNull(0)` `Transmute` UB injected inside `Call` `preStmts` is rejected (`= false`). -/
example :
    concreteCallFullLowers testNonNullStaticCrate testNonNullStaticBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [], constGenerics := [], traitRefs := [] } }
        args := [] }
      (mkLocalPlace 0 u64LLBC)
      [([.StorageLive 5], .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none)]
      [ .StorageLive 6
      , .Assign (.Local 6)
          (.Tuple
            [ .Load (.Local 5)
            , .UnOp (.Cast (.Transmute 4)) (.Constant (.Int 0 { signed := .Unsigned, size := ⟨8⟩ }) 1) ]
            0) ]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      []
      (.Local 0)
      [ .StorageDead 6
      , .StorageDead 5 ]
      []
      2 = false := by
  decide

/-- `P1-1` Reproducer 3: identical bypass on `CallIndirect` (`s0` hoist prep) and `cCheckVTableUpcastSplit`
    is rejected (`= false`), with positive control (`= true`). -/
private def p11SubTraitWithSlot : TraitDecl :=
  { id := 0
    itemMeta := { name := "Sub", shortName := "Sub" }
    methods := []
    superTraitSlots := [(0, 0, 1)] }

private def p11DynSubRefTy : MiniRust.LLBC.Ty := .Ref (.DynTrait (some 0) [] [] []) .Shared
private def p11DynSuperRefTy : MiniRust.LLBC.Ty := .Ref (.DynTrait (some 1) [] [] []) .Shared

private def p11VTableCrate : Crate :=
  { testStaticCrate with
    traitDecls := #[some p11SubTraitWithSlot, some testDynSuperTraitDecl] }

private def p11VTableBundle : PolyBundle :=
  { crateName := "vtable_hoist_test"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes :=
      #[ .Adt 0 [] [] []
       , .Int { signed := .Unsigned, size := ⟨8⟩ }
       , .DynTrait 0 [] false false
       , .Ref .Immutable 2
       , .DynTrait 1 [] false false
       , .Ref .Immutable 4
       , .FnPtr ]
    monoTypes := #[]
    traitRefs := #[]
    oracle := { entries := [] }
    adts := #[]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[]
    startFn := none }

example :
    concreteStmtSplitLowers p11VTableCrate p11VTableBundle 32 2
      (.Assign (mkLocalPlace 0 p11DynSuperRefTy)
        (.UnaryOp (.Cast (.Unsize p11DynSuperRefTy (.VTableUpcast [0]) []))
          (.Copy (mkLocalPlace 1 p11DynSubRefTy))))
      [ ([.StorageLive 5], .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none)
      , ([ .StorageLive 6
         , .Assign (.Local 6) (.Tuple [.Load (.Local 5)] 0)
         , .StorageLive 7 ],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 2) none) ]
      [ .Assign (.Local 0)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .Validate (.Local 0) false
      , .StorageDead 7
      , .StorageDead 6
      , .StorageDead 5 ]
      2 = false := by
  decide

example :
    concreteStmtSplitLowers p11VTableCrate p11VTableBundle 32 2
      (.Assign (mkLocalPlace 0 p11DynSuperRefTy)
        (.UnaryOp (.Cast (.Unsize p11DynSuperRefTy (.VTableUpcast [0]) []))
          (.Copy (mkLocalPlace 1 p11DynSubRefTy))))
      [ ([.StorageLive 7],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 1) none) ]
      [ .Assign (.Local 0)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .Validate (.Local 0) false
      , .StorageDead 7 ]
      2 = true := by
  decide

example :
    concreteCallIndFullLowers p11VTableCrate p11VTableBundle 32
      { func := .Move (mkLocalPlace 2 (.FnPtr "Rust" (some p11DynSuperRefTy)))
        args := [.Move (mkLocalPlace 1 p11DynSubRefTy)] }
      (mkLocalPlace 0 u64LLBC)
      [ ([.StorageLive 5], .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none)
      , ([ .StorageLive 6
         , .Assign (.Local 6) (.Tuple [.Load (.Local 5)] 0)
         , .StorageLive 7 ],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 2) none) ]
      [ .StorageLive 8
      , .Assign (.Local 8)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .StorageDead 7
      , .Deinit (.Local 1) ]
      (.Load (.Local 2))
      .Rust
      [.InPlace (.Local 8)]
      (.Local 0)
      [ .StorageDead 8
      , .StorageDead 6
      , .StorageDead 5 ]
      []
      3 = false := by
  decide

example :
    concreteCallIndFullLowers p11VTableCrate p11VTableBundle 32
      { func := .Move (mkLocalPlace 2 (.FnPtr "Rust" (some p11DynSuperRefTy)))
        args := [.Move (mkLocalPlace 1 p11DynSubRefTy)] }
      (mkLocalPlace 0 u64LLBC)
      [ ([.StorageLive 7],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 1) none) ]
      [ .StorageLive 8
      , .Assign (.Local 8)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .StorageDead 7
      , .Deinit (.Local 1) ]
      (.Load (.Local 2))
      .Rust
      [.InPlace (.Local 8)]
      (.Local 0)
      [ .StorageDead 8 ]
      []
      3 = true := by
  decide

/-- `P2-1` test: `argCount := 1, locals := []` yields `cMinSynthLocal = 2`, so temp `1` is rejected (`= false`)
    and temp `2` is accepted (`= true`). -/
private def p21EmptyLocalsFun : FunDecl :=
  { p11aLlbcFun with
    body := some
      { argCount := 1
        locals := []
        body :=
          { statements :=
              [ .Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const testConstGlobalExpr) false)
              , .Return ] } } }

example : cMinSynthLocal p21EmptyLocalsFun = 2 := by decide

example :
    checkConcreteLowersToFun testHoistCrate testHoistBundle p21EmptyLocalsFun p11aPolyFun
      (LowerCert.ofList [.basicSplit [1] 2, .ret]) = false := by
  decide

example :
    LowersToFun (concreteLoweringOracle testHoistCrate testHoistBundle p21EmptyLocalsFun)
      p21EmptyLocalsFun p11aPolyFunGood :=
  checkConcreteLowersToFun_sound testHoistCrate testHoistBundle p21EmptyLocalsFun p11aPolyFunGood
    (LowerCert.ofList [.basicSplit [1] 2, .ret]) (by decide)

/-- `P2-3` positive test: `[C_U64; 10]`-style repeated dependency inside a nested compound constant
    does not exhaust `cReachableDeps` fuel and succeeds (`= true`). -/
private def p23ArrayPairBundle : PolyBundle :=
  { testHoistBundle with
    polyTypes :=
      #[ .Adt 0 [] [] []
       , .Int { signed := .Unsigned, size := ⟨8⟩ }
       , .Array 1 (.Int 10 { signed := .Unsigned, size := ⟨8⟩ })
       , .Adt 1 [] [] [] ] }

private def p23PairDecl : TypeDecl :=
  { id := 1, itemMeta := { name := "PairArr", shortName := "PairArr" }, generics := {}
    kind := .Struct
      [ { name := "arr", ty := .Array u64LLBC { kind := .Integer { value := 10, ty := .Unsigned .Usize }, ty := .Scalar (.Integer (.Unsigned .Usize)) } }
      , { name := "tail", ty := u64LLBC } ]
    layouts := [], monoLayouts := [] }

private def p23Crate : Crate :=
  { testHoistCrate with
    typeDecls := #[some gcdUnitTypeDecl, some p23PairDecl]
    globalDecls :=
      #[ some { id := 0, itemMeta := { name := "C_U64", shortName := "C_U64" },
                ty := u64LLBC, isStatic := false, initFun? := some 1 }
       , some { id := 1, itemMeta := { name := "C_U64_2", shortName := "C_U64_2" },
                ty := u64LLBC, isStatic := false, initFun? := some 1 } ] }

private def p23ArrConst : ConstExpr :=
  { kind := .Repeat testConstGlobalExpr { kind := .Integer { value := 10, ty := .Unsigned .Usize }, ty := .Scalar (.Integer (.Unsigned .Usize)) }
    ty := .Array u64LLBC { kind := .Integer { value := 10, ty := .Unsigned .Usize }, ty := .Scalar (.Integer (.Unsigned .Usize)) } }

private def p23PairConst : ConstExpr :=
  { kind := .Adt none [p23ArrConst, { kind := .Global 1 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC }]
    ty := .Adt { id := 1, generics := { types := [], constGenerics := [], traitRefs := [] } } }

example :
    concreteStmtSplitLowers p23Crate p23ArrayPairBundle 32 0
      (.Assign (mkLocalPlace 0 (.Adt { id := 1, generics := { types := [], constGenerics := [], traitRefs := [] } }))
        (.Use (.Const p23PairConst) false))
      [ ([.StorageLive 5], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
          .Rust [] (.Local 5) (some 1) none)
      , ([.StorageLive 6], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
          .Rust [] (.Local 6) (some 2) none) ]
      [ .StorageLive 7
      , .Assign (.Local 7) (.Tuple (List.replicate 10 (.Load (.Local 5))) 2)
      , .StorageLive 8
      , .Assign (.Local 8) (.Tuple [.Load (.Local 7), .Load (.Local 6)] 3)
      , .StorageDead 7
      , .StorageDead 6
      , .StorageDead 5
      , .Assign (.Local 0) (.Load (.Local 8))
      , .StorageDead 8 ]
      2 = true := by
  decide

/-! #### Pass 4 Adversarial Regression Tests (`P1-2` & `P1-3`) -/

private def p12ConcreteEmptyLoopFun : FunDecl :=
  { p11aLlbcFun with
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := u64LLBC }, { index := 1, ty := u64LLBC }]
        body := { statements := [.Loop { statements := [] }] } } }

private def p12ConcreteBadKindPolyFun : PolyFunction :=
  { p11aPolyFun with
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [], terminator := .Goto 2, kind := .Cleanup })
      , (2, { statements := [.Assign (.Local 0) (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return, kind := .Regular }) ] }

/-- `P1-2` end-to-end concrete negative test: `loop {}` with wrong-`BbKind` header block `1`
    is rejected by `checkConcreteLowersToFun` (`= false`). -/
example :
    checkConcreteLowersToFun testHoistCrate testHoistBundle p12ConcreteEmptyLoopFun
      p12ConcreteBadKindPolyFun (LowerCert.ofList [.loopDiverge 1 1 .nil]) = false := by
  decide

private def p13RefBundle : PolyBundle :=
  { testHoistBundle with
    polyTypes := testHoistBundle.polyTypes.push (.Ref .Immutable 1) }

private def p13RefConstLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "ref_const", shortName := "ref_const", isLocal := true }
    generics := {}
    signature := { inputs := [], output := u64LLBC }
    body := some
      { argCount := 0
        locals :=
          [ { index := 0, ty := u64LLBC }
          , { index := 1, ty := .Ref u64LLBC .Shared } ]
        body :=
          { statements :=
              [ .StorageLive 1
              , .Assign (mkLocalPlace 1 (.Ref u64LLBC .Shared))
                  (.Ref { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC } .Shared)
              , .Assign (mkLocalPlace 0 u64LLBC)
                  (.Use (.Copy { kind := .Projection (mkLocalPlace 1 (.Ref u64LLBC .Shared)) .Deref, ty := u64LLBC }) false)
              , .StorageDead 1
              , .Return ] } } }

private def p13UafPolyFun : PolyFunction :=
  { id := 0
    name := "ref_const"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 1), (1, 4), (5, 1)]
    args := []
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements :=
                [ .Assign (.Local 1) (.AddrOf (.Local 5) 4)
                , .StorageDead 5
                , .Assign (.Local 0) (.Load (.Deref (.Load (.Local 1)) 1))
                , .StorageDead 1 ]
              terminator := .Return
              kind := .Regular }) ] }

private def p13GoodPolyFun : PolyFunction :=
  { p13UafPolyFun with
    blocks :=
      [ (0, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements :=
                [ .Assign (.Local 1) (.AddrOf (.Local 5) 4)
                , .Assign (.Local 0) (.Load (.Deref (.Load (.Local 1)) 1))
                , .StorageDead 1 ]
              terminator := .Return
              kind := .Regular }) ] }

/-- `P1-3` negative test: premature `.StorageDead 5` on hoisted referent local `5` whose
    address was taken via `.AddrOf (.Local 5) _` is rejected by `checkConcreteLowersToFun` (`= false`). -/
example :
    checkConcreteLowersToFun testHoistCrate p13RefBundle p13RefConstLlbcFun p13UafPolyFun
      (LowerCert.ofList [.basic 1, .basicSplit [1] 2, .basic 1, .basic 1, .ret]) = false := by
  decide

/-- `P1-3` positive control: exact same crate/function WITHOUT `.StorageDead 5` is accepted (`LowersToFun`). -/
example :
    LowersToFun (concreteLoweringOracle testHoistCrate p13RefBundle p13RefConstLlbcFun)
      p13RefConstLlbcFun p13GoodPolyFun :=
  checkConcreteLowersToFun_sound testHoistCrate p13RefBundle p13RefConstLlbcFun p13GoodPolyFun
    (LowerCert.ofList [.basic 1, .basicSplit [1] 1, .basic 1, .basic 1, .ret]) (by decide)

/-! #### Pass 5 Adversarial Regression Tests (`P1-2` & `P1-3`) -/

/-- `P1-3` hygiene positive check on `dropPackedPolyFun`: single-use `dropPrecisePacked`
    staged temporary `Local 3` is permitted (`concreteBlocksHygiene = true`). -/
example :
    concreteBlocksHygiene dropPackedCrate dropPackedBundle 1
      [{ index := 0, ty := unitLLBC }, { index := 1, ty := packedTyLLBC }]
      dropPackedPolyFun.locals
      dropPackedPolyFun.blocks = true := by
  decide

private def p5TwoRefsCrate : Crate :=
  { testHoistCrate with
    globalDecls :=
      #[ some { id := 0, itemMeta := { name := "C_42", shortName := "C_42" },
                ty := u64LLBC, isStatic := false, initFun? := some 1 }
       , some { id := 1, itemMeta := { name := "C_99", shortName := "C_99" },
                ty := u64LLBC, isStatic := false, initFun? := some 1 } ] }

private def p5RefThenUafLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "ref_then_uaf", shortName := "ref_then_uaf", isLocal := true }
    generics := {}
    signature := { inputs := [], output := u64LLBC }
    body := some
      { argCount := 0
        locals :=
          [ { index := 0, ty := u64LLBC }
          , { index := 1, ty := .Ref u64LLBC .Shared }
          , { index := 2, ty := u64LLBC } ]
        body :=
          { statements :=
              [ .StorageLive 1
              , .Assign (mkLocalPlace 1 (.Ref u64LLBC .Shared))
                  (.Ref { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC } .Shared)
              , .StorageLive 2
              , .Assign (mkLocalPlace 2 u64LLBC)
                  (.Use (.Const { kind := .Global 1 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC }) false)
              , .Assign (mkLocalPlace 0 u64LLBC)
                  (.Use (.Copy { kind := .Projection (mkLocalPlace 1 (.Ref u64LLBC .Shared)) .Deref, ty := u64LLBC }) false)
              , .StorageDead 2
              , .StorageDead 1
              , .Return ] } } }

private def p5RefThenUafBadPolyFun : PolyFunction :=
  { id := 0
    name := "ref_then_uaf"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 1), (1, 4), (2, 1), (5, 1)]
    args := []
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 1) (.AddrOf (.Local 5) 4), .StorageLive 2, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 2) none
              kind := .Regular })
      , (2, { statements :=
                [ .Assign (.Local 2) (.Load (.Local 5))
                , .StorageDead 5
                , .Assign (.Local 0) (.Load (.Deref (.Load (.Local 1)) 1))
                , .StorageDead 2
                , .StorageDead 1 ]
              terminator := .Return
              kind := .Regular }) ] }

private def p5RefThenUafGoodPolyFun : PolyFunction :=
  { p5RefThenUafBadPolyFun with
    locals := [(0, 1), (1, 4), (2, 1), (5, 1), (6, 1)]
    blocks :=
      [ (0, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 1) (.AddrOf (.Local 5) 4), .StorageLive 2, .StorageLive 6]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 6) (some 2) none
              kind := .Regular })
      , (2, { statements :=
                [ .Assign (.Local 2) (.Load (.Local 6))
                , .StorageDead 6
                , .Assign (.Local 0) (.Load (.Deref (.Load (.Local 1)) 1))
                , .StorageDead 2
                , .StorageDead 1 ]
              terminator := .Return
              kind := .Regular }) ] }

private def p5TwoRefsLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "two_refs_clobber", shortName := "two_refs_clobber", isLocal := true }
    generics := {}
    signature := { inputs := [], output := u64LLBC }
    body := some
      { argCount := 0
        locals :=
          [ { index := 0, ty := u64LLBC }
          , { index := 1, ty := .Ref u64LLBC .Shared }
          , { index := 2, ty := .Ref u64LLBC .Shared } ]
        body :=
          { statements :=
              [ .StorageLive 1
              , .Assign (mkLocalPlace 1 (.Ref u64LLBC .Shared))
                  (.Ref { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC } .Shared)
              , .StorageLive 2
              , .Assign (mkLocalPlace 2 (.Ref u64LLBC .Shared))
                  (.Ref { kind := .Global 1 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC } .Shared)
              , .Assign (mkLocalPlace 0 u64LLBC)
                  (.Use (.Copy { kind := .Projection (mkLocalPlace 1 (.Ref u64LLBC .Shared)) .Deref, ty := u64LLBC }) false)
              , .StorageDead 2
              , .StorageDead 1
              , .Return ] } } }

private def p5TwoRefsBadPolyFun : PolyFunction :=
  { id := 0
    name := "two_refs_clobber"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 1), (1, 4), (2, 4), (5, 1)]
    args := []
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 1) (.AddrOf (.Local 5) 4), .StorageLive 2, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 2) none
              kind := .Regular })
      , (2, { statements :=
                [ .Assign (.Local 2) (.AddrOf (.Local 5) 4)
                , .Assign (.Local 0) (.Load (.Deref (.Load (.Local 1)) 1))
                , .StorageDead 2
                , .StorageDead 1 ]
              terminator := .Return
              kind := .Regular }) ] }

private def p5TwoRefsGoodPolyFun : PolyFunction :=
  { p5TwoRefsBadPolyFun with
    locals := [(0, 1), (1, 4), (2, 4), (5, 1), (6, 1)]
    blocks :=
      [ (0, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 1) (.AddrOf (.Local 5) 4), .StorageLive 2, .StorageLive 6]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 6) (some 2) none
              kind := .Regular })
      , (2, { statements :=
                [ .Assign (.Local 2) (.AddrOf (.Local 6) 4)
                , .Assign (.Local 0) (.Load (.Deref (.Load (.Local 1)) 1))
                , .StorageDead 2
                , .StorageDead 1 ]
              terminator := .Return
              kind := .Regular }) ] }

private def p5RefThenUafCert : LowerCert :=
  LowerCert.ofList [.basic 1, .basicSplit [1] 1, .basic 1, .basicSplit [2] 2, .basic 1, .basic 1, .basic 1, .ret]

private def p5TwoRefsCert : LowerCert :=
  LowerCert.ofList [.basic 1, .basicSplit [1] 1, .basic 1, .basicSplit [2] 1, .basic 1, .basic 1, .basic 1, .ret]

/-- Direct kernel-verified `concreteBlocksHygiene` checks on Variant 3a and Variant 3b. -/
example :
    concreteBlocksHygiene p5TwoRefsCrate p13RefBundle 0
      [ { index := 0, ty := u64LLBC }
      , { index := 1, ty := .Ref u64LLBC .Shared }
      , { index := 2, ty := u64LLBC } ]
      p5RefThenUafBadPolyFun.locals
      p5RefThenUafBadPolyFun.blocks = false := by
  decide

example :
    concreteBlocksHygiene p5TwoRefsCrate p13RefBundle 0
      [ { index := 0, ty := u64LLBC }
      , { index := 1, ty := .Ref u64LLBC .Shared }
      , { index := 2, ty := u64LLBC } ]
      p5RefThenUafGoodPolyFun.locals
      p5RefThenUafGoodPolyFun.blocks = true := by
  decide

example :
    concreteBlocksHygiene p5TwoRefsCrate p13RefBundle 0
      [ { index := 0, ty := u64LLBC }
      , { index := 1, ty := .Ref u64LLBC .Shared }
      , { index := 2, ty := .Ref u64LLBC .Shared } ]
      p5TwoRefsBadPolyFun.locals
      p5TwoRefsBadPolyFun.blocks = false := by
  decide

example :
    concreteBlocksHygiene p5TwoRefsCrate p13RefBundle 0
      [ { index := 0, ty := u64LLBC }
      , { index := 1, ty := .Ref u64LLBC .Shared }
      , { index := 2, ty := .Ref u64LLBC .Shared } ]
      p5TwoRefsGoodPolyFun.locals
      p5TwoRefsGoodPolyFun.blocks = true := by
  decide

/-- Positive controls for `p5RefThenUafGoodPolyFun` and `p5TwoRefsGoodPolyFun` under `checkConcreteLowersToFun`. -/
example :
    LowersToFun (concreteLoweringOracle p5TwoRefsCrate p13RefBundle p5RefThenUafLlbcFun)
      p5RefThenUafLlbcFun p5RefThenUafGoodPolyFun :=
  checkConcreteLowersToFun_sound p5TwoRefsCrate p13RefBundle p5RefThenUafLlbcFun
    p5RefThenUafGoodPolyFun p5RefThenUafCert (by decide)

example :
    LowersToFun (concreteLoweringOracle p5TwoRefsCrate p13RefBundle p5TwoRefsLlbcFun)
      p5TwoRefsLlbcFun p5TwoRefsGoodPolyFun :=
  checkConcreteLowersToFun_sound p5TwoRefsCrate p13RefBundle p5TwoRefsLlbcFun
    p5TwoRefsGoodPolyFun p5TwoRefsCert (by decide)

/-- `P1-1` concrete negative: duplicate block ID `0` on `p11aPolyFunGood` is rejected (`= false`). -/
example :
    checkConcreteLowersToFun testHoistCrate testHoistBundle p11aLlbcFun
      { p11aPolyFunGood with
        blocks := p11aPolyFunGood.blocks ++
          [(0, { statements := [], terminator := .Unreachable, kind := .Regular })] }
      (LowerCert.ofList [.basicSplit [1] 2, .ret]) = false := by
  decide

/-- `P1-2` Variant 2a negative: `p11aLlbcFun` with synthetic hoist temp `4294967297` (`2^32 + 1`)
    and `(4294967297, 1)` in `pf.locals` is rejected by `checkConcreteLowersToFun` (`= false`),
    while `p11aPolyFunGood` (`tmp := 2`) succeeds (`LowersToFun`). -/
private def p5OverflowTempPolyFun : PolyFunction :=
  { p11aPolyFun with
    locals := [(0, 1), (1, 1), (4294967297, 1)]
    blocks :=
      [ (0, { statements := [.Validate (.Local 1) true, .StorageLive 4294967297]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 4294967297) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 0) (.Load (.Local 4294967297)), .StorageDead 4294967297]
              terminator := .Return
              kind := .Regular }) ] }

example :
    checkConcreteLowersToFun testHoistCrate testHoistBundle p11aLlbcFun
      p5OverflowTempPolyFun (LowerCert.ofList [.basicSplit [1] 2, .ret]) = false := by
  decide

/-- `P1-2` Variant 2b negative: appending `(4294967296, 0)` (`2^32`) to `pf.locals`
    is rejected by `checkConcreteLowersToFun` (`= false`). -/
example :
    checkConcreteLowersToFun testHoistCrate testHoistBundle p11aLlbcFun
      { p11aPolyFunGood with locals := p11aPolyFunGood.locals ++ [(4294967296, 0)] }
      (LowerCert.ofList [.basicSplit [1] 2, .ret]) = false := by
  decide

/-- `P1-3` Variant 3a negative (`ref_then_uaf`): `let r: &u64 = &C_42; let x: u64 = C_99; return *r;`
    reusing `Local 5` across both statements (`.StorageLive 5` twice + `.StorageDead 5` once)
    is rejected by `checkConcreteLowersToFun` (`= false`). -/
example :
    checkConcreteLowersToFun p5TwoRefsCrate p13RefBundle p5RefThenUafLlbcFun
      p5RefThenUafBadPolyFun p5RefThenUafCert = false := by
  decide

/-- `P1-3` Variant 3b negative (`two_refs_clobber`): `let r1: &u64 = &C_42; let r2: &u64 = &C_99; return *r1;`
    reusing `Local 5` across both `.Ref` statements with zero `.StorageDead 5` anywhere
    is rejected by `checkConcreteLowersToFun` (`= false`). -/
example :
    checkConcreteLowersToFun p5TwoRefsCrate p13RefBundle p5TwoRefsLlbcFun
      p5TwoRefsBadPolyFun p5TwoRefsCert = false := by
  decide

/-! #### Pass 6 Adversarial Regression Tests (`P1-1`, `P1-2`, `P2-1`) -/

/-- `P1-1` negative (`p6LoopRefConstBad`): loop hoisting `&C_42` into synthetic `Local 5`
    with 1 `.StorageLive 5` (inside the loop cycle `1 → 2 → 1`) and 0 `.StorageDead 5`
    is rejected (`= false`) by `concreteBlocksHygiene` and `checkConcreteLowersToFun`. -/
private def p6LoopRefConstLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "loop_ref_const", shortName := "loop_ref_const", isLocal := true }
    generics := {}
    signature := { inputs := [], output := u64LLBC }
    body := some
      { argCount := 0
        locals :=
          [ { index := 0, ty := u64LLBC }
          , { index := 1, ty := .Ref u64LLBC .Shared } ]
        body :=
          { statements :=
              [ .Loop
                  { statements :=
                      [ .StorageLive 1
                      , .Assign (mkLocalPlace 1 (.Ref u64LLBC .Shared))
                          (.Ref { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }
                                  ty := u64LLBC } .Shared)
                      , .StorageDead 1 ] } ] } } }

private def p6LoopRefConstBadPolyFun : PolyFunction :=
  { id := 0
    name := "loop_ref_const"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 1), (1, 4), (5, 1)]
    args := []
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 2) none
              kind := .Regular })
      , (2, { statements := [.Assign (.Local 1) (.AddrOf (.Local 5) 4), .StorageDead 1]
              terminator := .Goto 1
              kind := .Regular }) ] }

private def p6LoopRefConstCert : LowerCert :=
  LowerCert.ofList [.loopDiverge 1 1 (LowerCert.ofList [.basic 1, .basicSplit [2] 1, .basic 1])]

example : cBlockOnCycle p6LoopRefConstBadPolyFun.blocks 1 = true := by decide

example :
    concreteBlocksHygiene testHoistCrate p13RefBundle 0
      [ { index := 0, ty := u64LLBC }, { index := 1, ty := .Ref u64LLBC .Shared } ]
      p6LoopRefConstBadPolyFun.locals
      p6LoopRefConstBadPolyFun.blocks = false := by
  decide

example :
    checkConcreteLowersToFun testHoistCrate p13RefBundle p6LoopRefConstLlbcFun
      p6LoopRefConstBadPolyFun p6LoopRefConstCert = false := by
  decide

/-- Non-vacuity positive control for `p6LoopRefConstBad`: breaking immediately out of the loop
    (so block `1` is acyclic: `0 → 1 → 2 → 3`) is accepted (`LowersToFun`). -/
private def p6LoopRefConstBreakLlbcFun : FunDecl :=
  { p6LoopRefConstLlbcFun with
    body := some
      { argCount := 0
        locals :=
          [ { index := 0, ty := u64LLBC }
          , { index := 1, ty := .Ref u64LLBC .Shared } ]
        body :=
          { statements :=
              [ .Loop
                  { statements :=
                      [ .StorageLive 1
                      , .Assign (mkLocalPlace 1 (.Ref u64LLBC .Shared))
                          (.Ref { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }
                                  ty := u64LLBC } .Shared)
                      , .StorageDead 1
                      , .Break 0 ] }
              , .Assign (mkLocalPlace 0 u64LLBC) (.Use (.Const (u64LitConst 42)) false)
              , .Return ] } } }

private def p6LoopRefConstBreakGoodPolyFun : PolyFunction :=
  { p6LoopRefConstBadPolyFun with
    blocks :=
      [ (0, { statements := [], terminator := .Goto 1, kind := .Regular })
      , (1, { statements := [.StorageLive 1, .StorageLive 5]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 5) (some 2) none
              kind := .Regular })
      , (2, { statements := [.Assign (.Local 1) (.AddrOf (.Local 5) 4), .StorageDead 1]
              terminator := .Goto 3
              kind := .Regular })
      , (3, { statements := [.Assign (.Local 0) (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return
              kind := .Regular }) ] }

example :
    LowersToFun (concreteLoweringOracle testHoistCrate p13RefBundle p6LoopRefConstBreakLlbcFun)
      p6LoopRefConstBreakLlbcFun p6LoopRefConstBreakGoodPolyFun :=
  checkConcreteLowersToFun_sound testHoistCrate p13RefBundle p6LoopRefConstBreakLlbcFun
    p6LoopRefConstBreakGoodPolyFun
    (LowerCert.ofList
      [ .loop 1 (some 3) (LowerCert.ofList [.basic 1, .basicSplit [2] 1, .basic 1, .brk 3])
      , .basic 1
      , .ret ])
    (by decide)

/-- `P1-2` negative (`p6MissingSynthLocalBad`): omitting `(5, 1)` from `p13GoodPolyFun.locals`
    is rejected (`= false`). -/
private def p6MissingSynthLocalBad : PolyFunction :=
  { p13GoodPolyFun with locals := [(0, 1), (1, 4)] }

example :
    checkConcreteLowersToFun testHoistCrate p13RefBundle p13RefConstLlbcFun
      p6MissingSynthLocalBad
      (LowerCert.ofList [.basic 1, .basicSplit [1] 1, .basic 1, .basic 1, .ret]) = false := by
  decide

/-- `P1-2` negative (`p6WrongTySynthLocalBad`): replacing `(5, 1)` with `(5, 5)` (`Bool`)
    in `p13GoodPolyFun.locals`, and wrong `retLoc` type `(2, 2)` on `dropPackedPolyFun`,
    are both rejected (`= false`). -/
private def p6RefBoolBundle : PolyBundle :=
  { p13RefBundle with polyTypes := p13RefBundle.polyTypes.push .Bool }

private def p6WrongTySynthLocalBad : PolyFunction :=
  { p13GoodPolyFun with locals := [(0, 1), (1, 4), (5, 5)] }

example :
    checkConcreteLowersToFun testHoistCrate p13RefBundle p13RefConstLlbcFun
      p6WrongTySynthLocalBad
      (LowerCert.ofList [.basic 1, .basicSplit [1] 1, .basic 1, .basic 1, .ret]) = false := by
  decide

example :
    checkConcreteLowersToFun testHoistCrate p6RefBoolBundle p13RefConstLlbcFun
      p6WrongTySynthLocalBad
      (LowerCert.ofList [.basic 1, .basicSplit [1] 1, .basic 1, .basic 1, .ret]) = false := by
  decide

example :
    checkConcreteLowersToFun dropPackedCrate dropPackedBundle dropPackedLlbcFun
      { dropPackedPolyFun with locals := [(0, 0), (1, 1), (2, 2), (3, 2)] }
      (LowerCert.ofList [.dropPrecisePacked 2 4 3 5 1 2 3 none none .nil, .basic 1, .ret]) = false := by
  decide

/-- `P2-1` positive (`p6DropHoistedConstGood`): `.Drop (.Global 0 []) fnPtr .Precise _` with
    hoisted const temp `Local 1` and `afterBb = [.StorageDead 2, .StorageDead 1]` succeeds (`= true` / `LowersToFun`). -/
private def p6DropHoistCrate : Crate :=
  { crateName := "p6_drop_hoist"
    targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }]
    typeDecls := #[some gcdUnitTypeDecl]
    funDecls :=
      #[ some { id := 0, itemMeta := { name := "caller", shortName := "caller" }, generics := {},
                signature := { output := unitLLBC } }
       , some { id := 1, itemMeta := { name := "const_init", shortName := "const_init", isPromotedConst := true },
                generics := {}, signature := { output := u64LLBC }, isGlobalInitializer := true }
       , some { id := 2, itemMeta := { name := "drop_in_place", shortName := "drop_in_place" },
                generics := { numTypes := 1 },
                signature := { inputs := [.RawPtr (.TypeVar { depth := 0, id := 0 }) .Mut], output := unitLLBC } } ]
    globalDecls :=
      #[ some { id := 0, itemMeta := { name := "C_U64", shortName := "C_U64" },
                ty := u64LLBC, isStatic := false, initFun? := some 1 } ]
    traitDecls := #[]
    traitImpls := #[] }

private def p6DropHoistFnPtr : FnPtr :=
  { kind := .Fun 2, generics := { types := [u64LLBC], constGenerics := [], traitRefs := [] } }

private def p6DropHoistLlbcFun : FunDecl :=
  { id := 0
    itemMeta := { name := "drop_const", shortName := "drop_const", isLocal := true }
    generics := {}
    signature := { inputs := [], output := unitLLBC }
    body := some
      { argCount := 0
        locals := [{ index := 0, ty := unitLLBC }]
        body :=
          { statements :=
              [ .Drop
                  { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }, ty := u64LLBC }
                  p6DropHoistFnPtr .Precise { statements := [] }
              , .Assign (mkLocalPlace 0 unitLLBC) (.Aggregate (.Adt unitRefLLBC none none) [])
              , .Return ] } } }

private def p6DropHoistedConstPolyFun : PolyFunction :=
  { id := 0
    name := "drop_const"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 0), (1, 1), (2, 0)]
    args := []
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements := [.StorageLive 1]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 1) (some 1) none
              kind := .Regular })
      , (1, { statements := [.StorageLive 2]
              terminator := .Call (.Fun { funId := 2, typeArgs := [1], constArgs := [], traitRefs := [] })
                .Rust [.ByValue (.AddrOf (.Local 1) 3)] (.Local 2) (some 2) none
              kind := .Regular })
      , (2, { statements := [.StorageDead 2, .StorageDead 1]
              terminator := .Goto 3
              kind := .Regular })
      , (3, { statements := [.Assign (.Local 0) (.Tuple [] 0)]
              terminator := .Return
              kind := .Regular }) ] }

example :
    LowersToFun (concreteLoweringOracle p6DropHoistCrate testHoistBundle p6DropHoistLlbcFun)
      p6DropHoistLlbcFun p6DropHoistedConstPolyFun :=
  checkConcreteLowersToFun_sound p6DropHoistCrate testHoistBundle p6DropHoistLlbcFun
    p6DropHoistedConstPolyFun
    (LowerCert.ofList [.dropPrecise 2 3 2 none .nil [1], .basic 1, .ret])
    (by decide)

/-- `P2-1` positive (`GetMetadata` exemption): `concreteBlocksHygiene` allows `.StorageDead 5`
    when `.AddrOf (.Local 5) _` only appears inside `.UnOp .GetMetadata (.AddrOf (.Local 5) _)`,
    while rejecting `.UnOp .GetThinPointer (.AddrOf (.Local 5) _)`. -/
example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 1)]
      [ (0, { statements :=
                [ .StorageLive 5
                , .Assign (.Local 0) (.UnOp .GetMetadata (.AddrOf (.Local 5) 3))
                , .StorageDead 5 ]
              terminator := .Return, kind := .Regular }) ] = true := by
  decide

example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 1)]
      [ (0, { statements :=
                [ .StorageLive 5
                , .Assign (.Local 0) (.UnOp .GetThinPointer (.AddrOf (.Local 5) 3))
                , .StorageDead 5 ]
              terminator := .Return, kind := .Regular }) ] = false := by
  decide

/-! #### Pass 7 Adversarial Regression Tests (`P1-1`, `P2-1`, `P2-2`, `P2-3`, `P3-1`) -/

/-- `P1-1` Counterexample A (`Box` aggregate `ptrTmp = .Never`):
    forging `ptrTmp`'s `PolyTyDef` as `.Never` is rejected (`= false`), while `RawPtr` succeeds (`= true`). -/
private def p7BoxNeverBundle : PolyBundle :=
  { testBoxBundle with polyTypes := testBoxBundle.polyTypes.push .Never }

private def p7BoxFun : FunDecl :=
  { id := 0
    itemMeta := { name := "mk_box", shortName := "mk_box", isLocal := true }
    generics := {}
    signature := { inputs := [.RawPtr u64LLBC .Mut], output := testBoxTyLLBC }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := testBoxTyLLBC }, { index := 1, ty := .RawPtr u64LLBC .Mut }]
        body :=
          { statements :=
              [ .Assign (mkLocalPlace 0 testBoxTyLLBC)
                  (.Aggregate (.Adt testBoxRefLLBC none none) [.Copy (mkLocalPlace 1 (.RawPtr u64LLBC .Mut))])
              , .Return ] } } }

private def mkP7BoxPolyFun (ptrTmpTyId : PolyTyId) : PolyFunction :=
  { id := 0
    name := "mk_box"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 2), (1, 1), (2, ptrTmpTyId)]
    args := [1]
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    start := 0
    blocks :=
      [ (0, { statements :=
                [ .Validate (.Local 1) true
                , .StorageLive 2
                , .Assign (.Local 2) (.Load (.Local 1))
                , .Assign (.Local 0) (.UnOp (.Cast (.Transmute 2)) (.Load (.Local 2)))
                , .StorageDead 2
                , .Validate (.Local 0) false ]
              terminator := .Return
              kind := .Regular }) ] }

example :
    checkConcreteLowersToFun gcdCrate p7BoxNeverBundle p7BoxFun (mkP7BoxPolyFun 1)
      (LowerCert.ofList [.basic 5, .ret]) = true := by
  decide

example :
    checkConcreteLowersToFun gcdCrate p7BoxNeverBundle p7BoxFun (mkP7BoxPolyFun 3)
      (LowerCert.ofList [.basic 5, .ret]) = false := by
  decide

/-- `P1-1` Counterexample B (`VTable` supertrait `vtTmp` wrong traitId & `upcastTmp = .Never`):
    `vtTmp` must match `.VTablePtr nextTraitId` (`8`), not `.VTablePtr 0` (`7`) or `u64` (`1`),
    and `upcastTmp` must match the supertrait ref (`5`), not `.Never` (`9`). -/
private def p7VTableBundle : PolyBundle :=
  { p11VTableBundle with
    polyTypes := p11VTableBundle.polyTypes ++ #[.VTablePtr 0, .VTablePtr 1, .Never] }

example :
    concreteStmtSplitLowers p11VTableCrate p7VTableBundle 32 2
      (.Assign (mkLocalPlace 0 p11DynSuperRefTy)
        (.UnaryOp (.Cast (.Unsize p11DynSuperRefTy (.VTableUpcast [0]) []))
          (.Copy (mkLocalPlace 1 p11DynSubRefTy))))
      [ ([.StorageLive 7],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 1) none) ]
      [ .Assign (.Local 0)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .Validate (.Local 0) false
      , .StorageDead 7 ]
      2 (some [(0, 5), (1, 3), (7, 8)]) = true := by
  decide

example :
    concreteStmtSplitLowers p11VTableCrate p7VTableBundle 32 2
      (.Assign (mkLocalPlace 0 p11DynSuperRefTy)
        (.UnaryOp (.Cast (.Unsize p11DynSuperRefTy (.VTableUpcast [0]) []))
          (.Copy (mkLocalPlace 1 p11DynSubRefTy))))
      [ ([.StorageLive 7],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 1) none) ]
      [ .Assign (.Local 0)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .Validate (.Local 0) false
      , .StorageDead 7 ]
      2 (some [(0, 5), (1, 3), (7, 7)]) = false := by
  decide

example :
    concreteCallIndFullLowers p11VTableCrate p7VTableBundle 32
      { func := .Move (mkLocalPlace 2 (.FnPtr "Rust" (some p11DynSuperRefTy)))
        args := [.Move (mkLocalPlace 1 p11DynSubRefTy)] }
      (mkLocalPlace 0 u64LLBC)
      [ ([.StorageLive 7],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 1) none) ]
      [ .StorageLive 8
      , .Assign (.Local 8)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .StorageDead 7
      , .Deinit (.Local 1) ]
      (.Load (.Local 2))
      .Rust
      [.InPlace (.Local 8)]
      (.Local 0)
      [.StorageDead 8]
      []
      3 (some [(0, 1), (1, 3), (2, 6), (7, 8), (8, 5)]) = true := by
  decide

example :
    concreteCallIndFullLowers p11VTableCrate p7VTableBundle 32
      { func := .Move (mkLocalPlace 2 (.FnPtr "Rust" (some p11DynSuperRefTy)))
        args := [.Move (mkLocalPlace 1 p11DynSubRefTy)] }
      (mkLocalPlace 0 u64LLBC)
      [ ([.StorageLive 7],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 1) none) ]
      [ .StorageLive 8
      , .Assign (.Local 8)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .StorageDead 7
      , .Deinit (.Local 1) ]
      (.Load (.Local 2))
      .Rust
      [.InPlace (.Local 8)]
      (.Local 0)
      [.StorageDead 8]
      []
      3 (some [(0, 1), (1, 3), (2, 6), (7, 7), (8, 5)]) = false := by
  decide

example :
    concreteCallIndFullLowers p11VTableCrate p7VTableBundle 32
      { func := .Move (mkLocalPlace 2 (.FnPtr "Rust" (some p11DynSuperRefTy)))
        args := [.Move (mkLocalPlace 1 p11DynSubRefTy)] }
      (mkLocalPlace 0 u64LLBC)
      [ ([.StorageLive 7],
         .CallIndirect (.UnOp (.VTableMethodLookup 0) (.UnOp .GetMetadata (.Load (.Local 1))))
           .Rust [] (.Local 7) (some 1) none) ]
      [ .StorageLive 8
      , .Assign (.Local 8)
          (.BinOp (.ConstructWidePointer 5 false)
            (.UnOp .GetThinPointer (.Load (.Local 1)))
            (.Load (.Local 7)))
      , .StorageDead 7
      , .Deinit (.Local 1) ]
      (.Load (.Local 2))
      .Rust
      [.InPlace (.Local 8)]
      (.Local 0)
      [.StorageDead 8]
      []
      3 (some [(0, 1), (1, 3), (2, 6), (7, 8), (8, 9)]) = false := by
  decide

/-- `P1-1` Counterexample C (hoist-prep `.Never`, packed `argTmp = .Never`, generic `.Fun` / `.Trait`
    packed `retTmp = .Never`): all are rejected when `pfLocals` assigns `.Never`, and pass on exact types. -/
private def p7ArrNeverBundle : PolyBundle :=
  { p23ArrayPairBundle with polyTypes := p23ArrayPairBundle.polyTypes.push .Never }

example :
    concreteStmtSplitLowers p23Crate p7ArrNeverBundle 32 0
      (.Assign (mkLocalPlace 0 (.Adt { id := 1, generics := { types := [], constGenerics := [], traitRefs := [] } }))
        (.Use (.Const p23PairConst) false))
      [ ([.StorageLive 5], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
          .Rust [] (.Local 5) (some 1) none)
      , ([.StorageLive 6], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
          .Rust [] (.Local 6) (some 2) none) ]
      [ .StorageLive 7
      , .Assign (.Local 7) (.Tuple (List.replicate 10 (.Load (.Local 5))) 2)
      , .StorageLive 8
      , .Assign (.Local 8) (.Tuple [.Load (.Local 7), .Load (.Local 6)] 3)
      , .StorageDead 7
      , .StorageDead 6
      , .StorageDead 5
      , .Assign (.Local 0) (.Load (.Local 8))
      , .StorageDead 8 ]
      2 (some [(0, 3), (5, 1), (6, 1), (7, 2), (8, 3)]) = true := by
  decide

example :
    concreteStmtSplitLowers p23Crate p7ArrNeverBundle 32 0
      (.Assign (mkLocalPlace 0 (.Adt { id := 1, generics := { types := [], constGenerics := [], traitRefs := [] } }))
        (.Use (.Const p23PairConst) false))
      [ ([.StorageLive 5], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
          .Rust [] (.Local 5) (some 1) none)
      , ([.StorageLive 6], .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
          .Rust [] (.Local 6) (some 2) none) ]
      [ .StorageLive 7
      , .Assign (.Local 7) (.Tuple (List.replicate 10 (.Load (.Local 5))) 2)
      , .StorageLive 8
      , .Assign (.Local 8) (.Tuple [.Load (.Local 7), .Load (.Local 6)] 3)
      , .StorageDead 7
      , .StorageDead 6
      , .StorageDead 5
      , .Assign (.Local 0) (.Load (.Local 8))
      , .StorageDead 8 ]
      2 (some [(0, 3), (5, 1), (6, 1), (7, 4), (8, 3)]) = false := by
  decide

private def p7PackedNeverBundle : PolyBundle :=
  { dropPackedBundle with
    polyTypes := dropPackedBundle.polyTypes.push .Never
    traitRefs := #[.TraitImpl 0 0 [] [] []] }

example :
    concreteCallFullLowers dropPackedCrate p7PackedNeverBundle 32
      testPackedArgCall (mkLocalPlace 0 unitLLBC)
      []
      [ .StorageLive 5
      , .Assign (.Local 5) (.Load (.Field (.Local 1) 0))
      , .Deinit (.Field (.Local 1) 0) ]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      [.InPlace (.Local 5)]
      (.Local 0)
      [.StorageDead 5]
      [] 2 (some [(0, 0), (1, 1), (5, 2)]) = true := by
  decide

example :
    concreteCallFullLowers dropPackedCrate p7PackedNeverBundle 32
      testPackedArgCall (mkLocalPlace 0 unitLLBC)
      []
      [ .StorageLive 5
      , .Assign (.Local 5) (.Load (.Field (.Local 1) 0))
      , .Deinit (.Field (.Local 1) 0) ]
      (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
      .Rust
      [.InPlace (.Local 5)]
      (.Local 0)
      [.StorageDead 5]
      [] 2 (some [(0, 0), (1, 1), (5, 6)]) = false := by
  decide

example :
    concreteCallFullLowers dropPackedCrate p7PackedNeverBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [u64LLBC], constGenerics := [], traitRefs := [] } }
        args := [.Copy (mkLocalPlace 1 u64LLBC)] }
      p11bPackedFieldDest
      []
      [.StorageLive 2]
      (.Fun { funId := 1, typeArgs := [2], constArgs := [], traitRefs := [] })
      .Rust
      [.ByValue (.Load (.Local 1))]
      (.Local 2)
      [.Assign (.Field (.Local 0) 0) (.Load (.Local 2)), .StorageDead 2]
      [] 2 (some [(0, 1), (1, 2), (2, 2)]) = true := by
  decide

example :
    concreteCallFullLowers dropPackedCrate p7PackedNeverBundle 32
      { func := .Regular { kind := .Fun 1, generics := { types := [u64LLBC], constGenerics := [], traitRefs := [] } }
        args := [.Copy (mkLocalPlace 1 u64LLBC)] }
      p11bPackedFieldDest
      []
      [.StorageLive 2]
      (.Fun { funId := 1, typeArgs := [2], constArgs := [], traitRefs := [] })
      .Rust
      [.ByValue (.Load (.Local 1))]
      (.Local 2)
      [.Assign (.Field (.Local 0) 0) (.Load (.Local 2)), .StorageDead 2]
      [] 2 (some [(0, 1), (1, 2), (2, 6)]) = false := by
  decide

private def p7TraitCall : LLBCCall :=
  { func := .Regular
      { kind := .Trait { kind := .TraitImpl { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] } }
                         traitDeclId := 0
                         traitGenerics := { types := [], constGenerics := [], traitRefs := [] } } 0
        generics := { types := [], constGenerics := [], traitRefs := [] } }
    args := [.Copy (mkLocalPlace 1 u64LLBC)] }

example :
    concreteCallFullLowers dropPackedCrate p7PackedNeverBundle 32
      p7TraitCall
      p11bPackedFieldDest
      []
      [.StorageLive 2]
      (.Trait 0 0 [] [] [] none)
      .Rust
      [.ByValue (.Load (.Local 1))]
      (.Local 2)
      [.Assign (.Field (.Local 0) 0) (.Load (.Local 2)), .StorageDead 2]
      [] 2 (some [(0, 1), (1, 2), (2, 2)]) = true := by
  decide

example :
    concreteCallFullLowers dropPackedCrate p7PackedNeverBundle 32
      p7TraitCall
      p11bPackedFieldDest
      []
      [.StorageLive 2]
      (.Trait 0 0 [] [] [] none)
      .Rust
      [.ByValue (.Load (.Local 1))]
      (.Local 2)
      [.Assign (.Field (.Local 0) 0) (.Load (.Local 2)), .StorageDead 2]
      [] 2 (some [(0, 1), (1, 2), (2, 6)]) = false := by
  decide

/-- `P1-1` Generic `.Fun` hoisted const temporary typing (direct `.AddrOf (.Local 1)` and projected
    `.AddrOf (.Field (.Local 1) 0)`): wrong hoisted local type is rejected (`= false`), exact type passes (`= true`). -/
private def p7HoistNeverBundle : PolyBundle :=
  { testHoistBundle with polyTypes := testHoistBundle.polyTypes.push .Never }

example :
    checkConcreteLowersToFun p6DropHoistCrate p7HoistNeverBundle p6DropHoistLlbcFun
      { p6DropHoistedConstPolyFun with locals := [(0, 0), (1, 4), (2, 0)] }
      (LowerCert.ofList [.dropPrecise 2 3 2 none .nil [1], .basic 1, .ret]) = false := by
  decide

private def p7PairTyLLBC : MiniRust.LLBC.Ty :=
  .Adt { id := 1, generics := { types := [], constGenerics := [], traitRefs := [] } }

private def p7ProjDropCrate : Crate :=
  { p6DropHoistCrate with
    typeDecls := #[some gcdUnitTypeDecl, some p23PairDecl]
    funDecls :=
      #[ some { id := 0, itemMeta := { name := "caller", shortName := "caller" }, generics := {},
                signature := { output := unitLLBC } }
       , some { id := 1, itemMeta := { name := "pair_init", shortName := "pair_init", isPromotedConst := true },
                generics := {}, signature := { output := p7PairTyLLBC }, isGlobalInitializer := true }
       , some { id := 2, itemMeta := { name := "drop_in_place", shortName := "drop_in_place" },
                generics := { numTypes := 1 },
                signature := { inputs := [.RawPtr (.TypeVar { depth := 0, id := 0 }) .Mut], output := unitLLBC } } ]
    globalDecls :=
      #[ some { id := 0, itemMeta := { name := "C_PAIR", shortName := "C_PAIR" },
                ty := p7PairTyLLBC, isStatic := false, initFun? := some 1 } ] }

private def p7ProjDropBundle : PolyBundle :=
  { testHoistBundle with
    polyTypes := #[ .Adt 0 [] [] []
                  , .Int { signed := .Unsigned, size := ⟨8⟩ }
                  , .FnPtr
                  , .RawPtr 1
                  , .Adt 1 [] [] []
                  , .Never ] }

private def p7ProjDropLlbcFun : FunDecl :=
  { p6DropHoistLlbcFun with
    body := some
      { argCount := 0
        locals := [{ index := 0, ty := unitLLBC }]
        body :=
          { statements :=
              [ .Drop
                  { kind := .Projection
                      { kind := .Global 0 { types := [], constGenerics := [], traitRefs := [] }, ty := p7PairTyLLBC }
                      (.Field none 1)
                    ty := u64LLBC }
                  p6DropHoistFnPtr .Precise { statements := [] }
              , .Assign (mkLocalPlace 0 unitLLBC) (.Aggregate (.Adt unitRefLLBC none none) [])
              , .Return ] } } }

private def mkP7ProjDropPolyFun (constTmpTyId : PolyTyId) : PolyFunction :=
  { p6DropHoistedConstPolyFun with
    locals := [(0, 0), (1, constTmpTyId), (2, 0)]
    blocks :=
      [ (0, { statements := [.StorageLive 1]
              terminator := .Call (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })
                .Rust [] (.Local 1) (some 1) none
              kind := .Regular })
      , (1, { statements := [.StorageLive 2]
              terminator := .Call (.Fun { funId := 2, typeArgs := [1], constArgs := [], traitRefs := [] })
                .Rust [.ByValue (.AddrOf (.Field (.Local 1) 1) 3)] (.Local 2) (some 2) none
              kind := .Regular })
      , (2, { statements := [.StorageDead 2, .StorageDead 1]
              terminator := .Goto 3
              kind := .Regular })
      , (3, { statements := [.Assign (.Local 0) (.Tuple [] 0)]
              terminator := .Return
              kind := .Regular }) ] }

example :
    checkConcreteLowersToFun p7ProjDropCrate p7ProjDropBundle p7ProjDropLlbcFun (mkP7ProjDropPolyFun 4)
      (LowerCert.ofList [.dropPrecise 2 3 2 none .nil [1], .basic 1, .ret]) = true := by
  decide

example :
    checkConcreteLowersToFun p7ProjDropCrate p7ProjDropBundle p7ProjDropLlbcFun (mkP7ProjDropPolyFun 5)
      (LowerCert.ofList [.dropPrecise 2 3 2 none .nil [1], .basic 1, .ret]) = false := by
  decide

example :
    checkConcreteLowersToFun p7ProjDropCrate p7ProjDropBundle p7ProjDropLlbcFun (mkP7ProjDropPolyFun 1)
      (LowerCert.ofList [.dropPrecise 2 3 2 none .nil [1], .basic 1, .ret]) = false := by
  decide

/-- `P2-1` negative (`l < minSynth` OOB `PolyTyId`): unused gap local `1 < minSynth` holding OOB
    `PolyTyId = 99` is rejected by `concreteBlocksHygiene` (`= false`). -/
example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (1, 99)]
      [ (0, { statements := [.Assign (.Local 0) (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return, kind := .Regular }) ] = false := by
  decide

/-- `P2-2` positive & negative (transient `.Load (.Deref ...)` on hoisted const-temp projection):
    reading through a transient `.Load (.Deref ...)` (`Cast Transmute`, `PtrOffset`,
    `ConstructWidePointer _ false`) allows `.StorageDead 5` (`= true`), whereas writing through `.Deref`
    or setting `ConstructWidePointer _ true` followed by `.StorageDead 5` is rejected (`= false`). -/
example :
    concreteBlocksHygiene p7ProjDropCrate p7ProjDropBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 4)]
      [ (0, { statements :=
                [ .StorageLive 5
                , .Assign (.Local 0)
                    (.Load (.Deref (.UnOp (.Cast (.Transmute 3))
                      (.UnOp .GetThinPointer (.AddrOf (.Field (.Local 5) 1) 3))) 1))
                , .StorageDead 5 ]
              terminator := .Return, kind := .Regular }) ] = true := by
  decide

example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 1)]
      [ (0, { statements :=
                [ .StorageLive 5
                , .Assign (.Local 0)
                    (.Load (.Deref (.BinOp (.ConstructWidePointer 3 false)
                      (.BinOp (.PtrOffset true)
                        (.UnOp .GetThinPointer (.AddrOf (.Local 5) 3))
                        (.Constant (.Int 0 { signed := .Unsigned, size := ⟨8⟩ }) 1))
                      (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 1)) 1))
                , .StorageDead 5 ]
              terminator := .Return, kind := .Regular }) ] = true := by
  decide

example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 1)]
      [ (0, { statements :=
                [ .StorageLive 5
                , .Assign
                    (.Deref (.UnOp (.Cast (.Transmute 3))
                      (.UnOp .GetThinPointer (.AddrOf (.Local 5) 3))) 1)
                    (.Constant (.Int 42 { signed := .Unsigned, size := ⟨8⟩ }) 1)
                , .StorageDead 5 ]
              terminator := .Return, kind := .Regular }) ] = false := by
  decide

example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 1)]
      [ (0, { statements :=
                [ .StorageLive 5
                , .Assign (.Local 0)
                    (.Load (.Deref (.BinOp (.ConstructWidePointer 3 true)
                      (.BinOp (.PtrOffset true)
                        (.UnOp .GetThinPointer (.AddrOf (.Local 5) 3))
                        (.Constant (.Int 0 { signed := .Unsigned, size := ⟨8⟩ }) 1))
                      (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 1)) 1))
                , .StorageDead 5 ]
              terminator := .Return, kind := .Regular }) ] = false := by
  decide

/-- `P2-3` positive (duplicate `PolyTyDef`s in `bundle.polyTypes`): hoisted synth local `5` typed at
    a duplicate `u64` `PolyTyId` (`4`) distinct from `.Call` destination annotation (`1`) passes (`= true`). -/
private def p7DupTyBundle : PolyBundle :=
  { testHoistBundle with polyTypes := testHoistBundle.polyTypes.push (.Int { signed := .Unsigned, size := ⟨8⟩ }) }

example :
    checkConcreteLowersToFun testHoistCrate p7DupTyBundle p11aLlbcFun
      { p11aPolyFunGood with locals := [(0, 1), (1, 1), (2, 4)] }
      (LowerCert.ofList [.basicSplit [1] 2, .ret]) = true := by
  decide

/-- `P3-1` negative (duplicate block ID in standalone `concreteBlocksHygiene`): rejected (`= false`). -/
example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1)]
      [ (0, { statements := [.Assign (.Local 0) (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return, kind := .Regular })
      , (0, { statements := [.Assign (.Local 0) (.Constant (.Int 2 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return, kind := .Regular }) ] = false := by
  decide

/-- Pass 8 `P3-1` negative (duplicate local ID in standalone `concreteBlocksHygiene`): rejected (`= false`). -/
example :
    concreteBlocksHygiene testHoistCrate testHoistBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (0, 2)]
      [ (0, { statements := [.Assign (.Local 0) (.Constant (.Int 1 { signed := .Unsigned, size := ⟨8⟩ }) 1)]
              terminator := .Return, kind := .Regular }) ] = false := by
  decide

/-- Pass 8 `P1-1` paired positive & negative tests: `.StaticInitAddr 0` checks BOTH
    `krate.globalDecls` AND `bundle.globals`. Tampering `bundle.globals[0].ty := .Never` on
    `static S_U64: u64` is rejected in both `cCheckHoistStepsAux` and `cCheckSynthTypesBlock`,
    while matching `u64` is accepted. -/
private def p8StaticGoodBundle : PolyBundle :=
  { testNonNullStaticBundle with
    polyTypes := testNonNullStaticBundle.polyTypes.push .Never
    globals :=
      #[ { id := 0
           name := "S_U64"
           ty := 1
           bytes := none
           relocations := []
           align := ⟨3⟩
           isStatic := true
           initFun? := some 1 } ] }

private def p8StaticTamperedBundle : PolyBundle :=
  { p8StaticGoodBundle with
    globals :=
      #[ { id := 0
           name := "S_U64"
           ty := 5
           bytes := none
           relocations := []
           align := ⟨3⟩
           isStatic := true
           initFun? := some 1 } ] }

example :
    concreteStmtSplitLowers testNonNullStaticCrate p8StaticGoodBundle 32 0
      (.Assign (mkLocalPlace 0 testNonNullTy) (.Use (.Const testNonNullStaticConst) false))
      [([.StorageLive 5], .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none)]
      [ .StorageLive 6
      , .Assign (.Local 6) (.AddrOf (.Deref (.Load (.Local 5)) 1) 3)
      , .StorageDead 5
      , .StorageLive 7
      , .Assign (.Local 7) (.UnOp (.Cast (.Transmute 4)) (.Load (.Local 6)))
      , .StorageDead 6
      , .Assign (.Local 0) (.Load (.Local 7))
      , .StorageDead 7 ]
      2 (some [(0, 4), (5, 3), (6, 3), (7, 4)]) = true := by
  decide

example :
    concreteStmtSplitLowers testNonNullStaticCrate p8StaticTamperedBundle 32 0
      (.Assign (mkLocalPlace 0 testNonNullTy) (.Use (.Const testNonNullStaticConst) false))
      [([.StorageLive 5], .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none)]
      [ .StorageLive 6
      , .Assign (.Local 6) (.AddrOf (.Deref (.Load (.Local 5)) 1) 3)
      , .StorageDead 5
      , .StorageLive 7
      , .Assign (.Local 7) (.UnOp (.Cast (.Transmute 4)) (.Load (.Local 6)))
      , .StorageDead 6
      , .Assign (.Local 0) (.Load (.Local 7))
      , .StorageDead 7 ]
      2 (some [(0, 4), (5, 3), (6, 3), (7, 4)]) = false := by
  decide

example :
    concreteBlocksHygiene testNonNullStaticCrate p8StaticGoodBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 3)]
      [ (0, { statements := [.StorageLive 5]
              terminator := .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 0) (.Load (.Deref (.Load (.Local 5)) 1)), .StorageDead 5]
              terminator := .Return, kind := .Regular }) ] = true := by
  decide

example :
    concreteBlocksHygiene testNonNullStaticCrate p8StaticTamperedBundle 0
      [{ index := 0, ty := u64LLBC }]
      [(0, 1), (5, 3)]
      [ (0, { statements := [.StorageLive 5]
              terminator := .Call (.StaticInitAddr 0) .Rust [] (.Local 5) (some 1) none
              kind := .Regular })
      , (1, { statements := [.Assign (.Local 0) (.Load (.Deref (.Load (.Local 5)) 1)), .StorageDead 5]
              terminator := .Return, kind := .Regular }) ] = false := by
  decide

end UnitTests

end LLBC
