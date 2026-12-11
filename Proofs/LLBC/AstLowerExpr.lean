import LLBC.Syntax
import PolyMiniRust.Syntax
import Proofs.LLBC.StructLowering

/-!
# Structured LLBC AST → `PolyFunction` Expression & Type Validators (`AstLowerExpr`)

Pure (Iris-free) structural equality helpers, LLBC metadata predicates, and decidable
expression/type lowering validators + `Prop` relations (`TyLowers`, `TraitRefLowers`,
`ConstLowers`, `FnPtrLowers`, `PlaceLowers`, `OperandLowers`, `RvalueLowers`,
`SwitchScrutLowers`, `CallArgsLowers`) shared by `Proofs.LLBC.AstLower` and `AstWP`.
-/

namespace LLBC

open Specr
open MiniRust (CallingConvention BbKind IntType IntUnOp IntBinOp IntBinOpWithOverflow RelOp PrimPattern)
open MiniRust.Poly

/-! ## Section 1: Kernel-Reducible Structural Equality -/

section StructuralEq

def polyIntTypeEq (a b : IntType) : Bool :=
  if a = b then true else false

theorem polyIntTypeEq_sound {a b : IntType} (h : polyIntTypeEq a b = true) : a = b := by
  simp only [polyIntTypeEq] at h
  split at h
  · assumption
  · simp at h

def polyIntUnOpEq (a b : IntUnOp) : Bool := if a = b then true else false
theorem polyIntUnOpEq_sound {a b : IntUnOp} (h : polyIntUnOpEq a b = true) : a = b := by
  simp only [polyIntUnOpEq] at h; split at h <;> simp_all

def polyIntBinOpEq (a b : IntBinOp) : Bool := if a = b then true else false
theorem polyIntBinOpEq_sound {a b : IntBinOp} (h : polyIntBinOpEq a b = true) : a = b := by
  simp only [polyIntBinOpEq] at h; split at h <;> simp_all

def polyIntBinOpOvEq (a b : IntBinOpWithOverflow) : Bool := if a = b then true else false
theorem polyIntBinOpOvEq_sound {a b : IntBinOpWithOverflow} (h : polyIntBinOpOvEq a b = true) : a = b := by
  simp only [polyIntBinOpOvEq] at h; split at h <;> simp_all

def polyRelOpEq (a b : RelOp) : Bool := if a = b then true else false
theorem polyRelOpEq_sound {a b : RelOp} (h : polyRelOpEq a b = true) : a = b := by
  simp only [polyRelOpEq] at h; split at h <;> simp_all

private def all2Bool {α β : Type _} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2Bool p as bs
  | _, _ => false

private theorem all2Bool_eq {α : Type _} {p : α → α → Bool}
    (hp : ∀ a b, p a b = true → a = b) :
    ∀ {xs ys : List α}, all2Bool p xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [all2Bool, Bool.and_eq_true] at h
    rw [hp x y h.1, all2Bool_eq hp h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [all2Bool] at h

/-- Kernel-reducible structural equality on `PolyConst`. -/
def polyConstEqFuel (a b : PolyConst) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match a, b with
    | .Bool x, .Bool y => x == y
    | .Int v1 t1, .Int v2 t2 => v1 == v2 && polyIntTypeEq t1 t2
    | .Var d1 i1, .Var d2 i2 => d1 == d2 && i1 == i2
    | .SizeOf t1, .SizeOf t2 => t1 == t2
    | .AlignOf t1, .AlignOf t2 => t1 == t2
    | .FnPtr f1 ts1 cs1 trs1, .FnPtr f2 ts2 cs2 trs2 =>
      f1 == f2 && ts1 == ts2 && all2Bool (polyConstEqFuel · · fuel') cs1 cs2 && trs1 == trs2
    | .TraitFnPtr tr1 m1 ts1 cs1 trs1 st1, .TraitFnPtr tr2 m2 ts2 cs2 trs2 st2 =>
      tr1 == tr2 && m1 == m2 && ts1 == ts2 && all2Bool (polyConstEqFuel · · fuel') cs1 cs2 && trs1 == trs2 && st1 == st2
    | .PtrNoProvenance a1, .PtrNoProvenance a2 => a1 == a2
    | .GlobalRef d1 ts1 cs1, .GlobalRef d2 ts2 cs2 =>
      d1 == d2 && ts1 == ts2 && all2Bool (polyConstEqFuel · · fuel') cs1 cs2
    | .VTablePtr g1 tid1 ts1 cs1 trs1, .VTablePtr g2 tid2 ts2 cs2 trs2 =>
      g1 == g2 && tid1 == tid2 && ts1 == ts2 && all2Bool (polyConstEqFuel · · fuel') cs1 cs2 && trs1 == trs2
    | .TraitVTablePtr tr1 tid1, .TraitVTablePtr tr2 tid2 => tr1 == tr2 && tid1 == tid2
    | .TraitConst tr1 c1, .TraitConst tr2 c2 => tr1 == tr2 && c1 == c2
    | .TypeId t1, .TypeId t2 => t1 == t2
    | .OffsetOf t1 v1 f1, .OffsetOf t2 v2 f2 => t1 == t2 && v1 == v2 && f1 == f2
    | .Unsupported m1, .Unsupported m2 => m1 == m2
    | _, _ => false
termination_by structural fuel

def polyConstEq (a b : PolyConst) : Bool := polyConstEqFuel a b 64
def polyConstListEq : List PolyConst → List PolyConst → Bool := all2Bool polyConstEq

private theorem polyConstEqFuel_sound : ∀ fuel a b, polyConstEqFuel a b fuel = true → a = b
  | 0, _, _, h => by simp [polyConstEqFuel] at h
  | fuel' + 1, a, b, h => by
    have ih := polyConstEqFuel_sound fuel'
    cases a <;> cases b <;> simp only [polyConstEqFuel, Bool.and_eq_true, beq_iff_eq] at h
    case Bool.Bool => subst h; rfl
    case Int.Int => rcases h with ⟨rfl, ht⟩; rw [polyIntTypeEq_sound ht]
    case Var.Var => rcases h with ⟨rfl, rfl⟩; rfl
    case SizeOf.SizeOf => subst h; rfl
    case AlignOf.AlignOf => subst h; rfl
    case FnPtr.FnPtr => rcases h with ⟨⟨⟨rfl, rfl⟩, hcs⟩, rfl⟩; rw [all2Bool_eq ih hcs]
    case TraitFnPtr.TraitFnPtr => rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcs⟩, rfl⟩, rfl⟩; rw [all2Bool_eq ih hcs]
    case PtrNoProvenance.PtrNoProvenance => subst h; rfl
    case GlobalRef.GlobalRef => rcases h with ⟨⟨rfl, rfl⟩, hcs⟩; rw [all2Bool_eq ih hcs]
    case VTablePtr.VTablePtr => rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcs⟩, rfl⟩; rw [all2Bool_eq ih hcs]
    case TraitVTablePtr.TraitVTablePtr => rcases h with ⟨rfl, rfl⟩; rfl
    case TraitConst.TraitConst => rcases h with ⟨rfl, rfl⟩; rfl
    case TypeId.TypeId => subst h; rfl
    case OffsetOf.OffsetOf => rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    case Unsupported.Unsupported => subst h; rfl
    all_goals cases h

theorem polyConstEq_sound {a b : PolyConst} (h : polyConstEq a b = true) : a = b :=
  polyConstEqFuel_sound 64 a b h

theorem polyConstListEq_sound {xs ys : List PolyConst} (h : polyConstListEq xs ys = true) : xs = ys :=
  all2Bool_eq (fun _ _ => polyConstEq_sound) h

def polyCastOpEq : PolyCastOp → PolyCastOp → Bool
  | .IntToInt a, .IntToInt b => polyIntTypeEq a b
  | .Transmute a, .Transmute b => a == b
  | .RawPtrCast s1 d1, .RawPtrCast s2 d2 => s1 == s2 && d1 == d2
  | _, _ => false

theorem polyCastOpEq_sound {a b : PolyCastOp} (h : polyCastOpEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [polyCastOpEq, Bool.and_eq_true, beq_iff_eq] at h
  case IntToInt.IntToInt => rw [polyIntTypeEq_sound h]
  case Transmute.Transmute => subst h; rfl
  case RawPtrCast.RawPtrCast => rcases h with ⟨rfl, rfl⟩; rfl
  all_goals cases h

def polyUnOpEq : PolyUnOp → PolyUnOp → Bool
  | .Int a, .Int b => polyIntUnOpEq a b
  | .BoolNot, .BoolNot => true
  | .Cast a, .Cast b => polyCastOpEq a b
  | .GetThinPointer, .GetThinPointer => true
  | .GetMetadata, .GetMetadata => true
  | .GetUserMetadata a, .GetUserMetadata b => a == b
  | .VTableMethodLookup a, .VTableMethodLookup b => a == b
  | .ComputeSize a, .ComputeSize b => a == b
  | .ComputeAlign a, .ComputeAlign b => a == b
  | _, _ => false

theorem polyUnOpEq_sound {a b : PolyUnOp} (h : polyUnOpEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [polyUnOpEq, beq_iff_eq] at h
  case Int.Int => rw [polyIntUnOpEq_sound h]
  case BoolNot.BoolNot => rfl
  case Cast.Cast => rw [polyCastOpEq_sound h]
  case GetThinPointer.GetThinPointer => rfl
  case GetMetadata.GetMetadata => rfl
  case GetUserMetadata.GetUserMetadata => subst h; rfl
  case VTableMethodLookup.VTableMethodLookup => subst h; rfl
  case ComputeSize.ComputeSize => subst h; rfl
  case ComputeAlign.ComputeAlign => subst h; rfl
  all_goals cases h

def polyBinOpEq : PolyBinOp → PolyBinOp → Bool
  | .Int a, .Int b => polyIntBinOpEq a b
  | .IntWithOverflow a, .IntWithOverflow b => polyIntBinOpOvEq a b
  | .BoolXor, .BoolXor => true
  | .BoolBitAnd, .BoolBitAnd => true
  | .BoolBitOr, .BoolBitOr => true
  | .Rel a, .Rel b => polyRelOpEq a b
  | .PtrOffset a, .PtrOffset b => a == b
  | .PtrOffsetFrom a1 b1, .PtrOffsetFrom a2 b2 => a1 == a2 && b1 == b2
  | .ConstructWidePointer p1 u1, .ConstructWidePointer p2 u2 => p1 == p2 && u1 == u2
  | _, _ => false

theorem polyBinOpEq_sound {a b : PolyBinOp} (h : polyBinOpEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [polyBinOpEq, Bool.and_eq_true, beq_iff_eq] at h
  case Int.Int => rw [polyIntBinOpEq_sound h]
  case IntWithOverflow.IntWithOverflow => rw [polyIntBinOpOvEq_sound h]
  case BoolXor.BoolXor => rfl
  case BoolBitAnd.BoolBitAnd => rfl
  case BoolBitOr.BoolBitOr => rfl
  case Rel.Rel => rw [polyRelOpEq_sound h]
  case PtrOffset.PtrOffset => subst h; rfl
  case PtrOffsetFrom.PtrOffsetFrom => rcases h with ⟨rfl, rfl⟩; rfl
  case ConstructWidePointer.ConstructWidePointer => rcases h with ⟨rfl, rfl⟩; rfl
  all_goals cases h

mutual
  /-- Kernel-reducible structural equality on `PolyPlaceExpr`. -/
  def polyPlaceEqFuel (a b : PolyPlaceExpr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match a, b with
      | .Local x, .Local y => x == y
      | .Global d1 ts1 cs1, .Global d2 ts2 cs2 =>
        d1 == d2 && ts1 == ts2 && polyConstListEq cs1 cs2
      | .Deref o1 t1, .Deref o2 t2 => t1 == t2 && polyExprEqFuel o1 o2 fuel'
      | .Field r1 f1, .Field r2 f2 => f1 == f2 && polyPlaceEqFuel r1 r2 fuel'
      | .Index r1 i1, .Index r2 i2 => polyPlaceEqFuel r1 r2 fuel' && polyExprEqFuel i1 i2 fuel'
      | .Downcast r1 a1 v1, .Downcast r2 a2 v2 =>
        a1 == a2 && v1 == v2 && polyPlaceEqFuel r1 r2 fuel'
      | _, _ => false
  termination_by structural fuel

  /-- Kernel-reducible structural equality on `PolyValueExpr`. -/
  def polyExprEqFuel (a b : PolyValueExpr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match a, b with
      | .Constant c1 t1, .Constant c2 t2 => polyConstEq c1 c2 && t1 == t2
      | .Tuple es1 t1, .Tuple es2 t2 => t1 == t2 && all2Bool (polyExprEqFuel · · fuel') es1 es2
      | .Repeat v1 c1 t1, .Repeat v2 c2 t2 => polyConstEq c1 c2 && t1 == t2 && polyExprEqFuel v1 v2 fuel'
      | .Union f1 e1 u1, .Union f2 e2 u2 => f1 == f2 && u1 == u2 && polyExprEqFuel e1 e2 fuel'
      | .Variant a1 v1 d1 t1, .Variant a2 v2 d2 t2 =>
        a1 == a2 && v1 == v2 && t1 == t2 && polyExprEqFuel d1 d2 fuel'
      | .GetDiscriminant p1 t1, .GetDiscriminant p2 t2 => t1 == t2 && polyPlaceEqFuel p1 p2 fuel'
      | .Load p1, .Load p2 => polyPlaceEqFuel p1 p2 fuel'
      | .AddrOf p1 t1, .AddrOf p2 t2 => t1 == t2 && polyPlaceEqFuel p1 p2 fuel'
      | .UnOp op1 e1, .UnOp op2 e2 => polyUnOpEq op1 op2 && polyExprEqFuel e1 e2 fuel'
      | .BinOp op1 l1 r1, .BinOp op2 l2 r2 => polyBinOpEq op1 op2 && polyExprEqFuel l1 l2 fuel' && polyExprEqFuel r1 r2 fuel'
      | .SizeOf t1, .SizeOf t2 => t1 == t2
      | .AlignOf t1, .AlignOf t2 => t1 == t2
      | _, _ => false
  termination_by structural fuel
end

def polyPlaceEq (a b : PolyPlaceExpr) : Bool := polyPlaceEqFuel a b 64
def polyExprEq (a b : PolyValueExpr) : Bool := polyExprEqFuel a b 64
def polyExprListEq : List PolyValueExpr → List PolyValueExpr → Bool := all2Bool polyExprEq

/-- Kernel-reducible structural equality on `PolyStatement`. -/
def polyStmtEq : PolyStatement → PolyStatement → Bool
  | .Assign d1 s1, .Assign d2 s2 => polyPlaceEq d1 d2 && polyExprEq s1 s2
  | .PlaceMention p1, .PlaceMention p2 => polyPlaceEq p1 p2
  | .SetDiscriminant p1 a1 v1, .SetDiscriminant p2 a2 v2 =>
    a1 == a2 && v1 == v2 && polyPlaceEq p1 p2
  | .Validate p1 b1, .Validate p2 b2 => b1 == b2 && polyPlaceEq p1 p2
  | .Deinit p1, .Deinit p2 => polyPlaceEq p1 p2
  | .StorageLive l1, .StorageLive l2 => l1 == l2
  | .StorageDead l1, .StorageDead l2 => l1 == l2
  | _, _ => false

/-- Kernel-reducible structural equality on `List PolyStatement`. -/
def polyStmtListEq : List PolyStatement → List PolyStatement → Bool := all2Bool polyStmtEq

private theorem polyPlaceExprFuel_sound : ∀ fuel,
    (∀ a b, polyPlaceEqFuel a b fuel = true → a = b) ∧
    (∀ a b, polyExprEqFuel a b fuel = true → a = b)
  | 0 => ⟨fun _ _ h => by simp [polyPlaceEqFuel] at h, fun _ _ h => by simp [polyExprEqFuel] at h⟩
  | fuel' + 1 => by
    obtain ⟨ihP, ihE⟩ := polyPlaceExprFuel_sound fuel'
    refine ⟨?_, ?_⟩
    · intro a b h
      cases a <;> cases b <;> simp only [polyPlaceEqFuel, Bool.and_eq_true, beq_iff_eq] at h
      case Local.Local => subst h; rfl
      case Global.Global => rcases h with ⟨⟨rfl, rfl⟩, hcs⟩; rw [polyConstListEq_sound hcs]
      case Deref.Deref => rcases h with ⟨rfl, ho⟩; rw [ihE _ _ ho]
      case Field.Field => rcases h with ⟨rfl, hr⟩; rw [ihP _ _ hr]
      case Index.Index => rcases h with ⟨hr, hi⟩; rw [ihP _ _ hr, ihE _ _ hi]
      case Downcast.Downcast => rcases h with ⟨⟨rfl, rfl⟩, hr⟩; rw [ihP _ _ hr]
      all_goals cases h
    · intro a b h
      cases a <;> cases b <;> simp only [polyExprEqFuel, Bool.and_eq_true, beq_iff_eq] at h
      case Constant.Constant => rcases h with ⟨hc, rfl⟩; rw [polyConstEq_sound hc]
      case Tuple.Tuple => rcases h with ⟨rfl, hes⟩; rw [all2Bool_eq ihE hes]
      case Repeat.Repeat => rcases h with ⟨⟨hc, rfl⟩, hv⟩; rw [polyConstEq_sound hc, ihE _ _ hv]
      case Union.Union => rcases h with ⟨⟨rfl, rfl⟩, he⟩; rw [ihE _ _ he]
      case Variant.Variant => rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hd⟩; rw [ihE _ _ hd]
      case GetDiscriminant.GetDiscriminant => rcases h with ⟨rfl, hp⟩; rw [ihP _ _ hp]
      case Load.Load => rw [ihP _ _ h]
      case AddrOf.AddrOf => rcases h with ⟨rfl, hp⟩; rw [ihP _ _ hp]
      case UnOp.UnOp => rcases h with ⟨hop, he⟩; rw [polyUnOpEq_sound hop, ihE _ _ he]
      case BinOp.BinOp => rcases h with ⟨⟨hop, hl⟩, hr⟩; rw [polyBinOpEq_sound hop, ihE _ _ hl, ihE _ _ hr]
      case SizeOf.SizeOf => subst h; rfl
      case AlignOf.AlignOf => subst h; rfl
      all_goals cases h

theorem polyPlaceEq_sound {a b : PolyPlaceExpr} (h : polyPlaceEq a b = true) : a = b :=
  (polyPlaceExprFuel_sound 64).1 a b h

theorem polyExprEq_sound {a b : PolyValueExpr} (h : polyExprEq a b = true) : a = b :=
  (polyPlaceExprFuel_sound 64).2 a b h

theorem polyStmtEq_sound {a b : PolyStatement} (h : polyStmtEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [polyStmtEq, Bool.and_eq_true, beq_iff_eq] at h
  case Assign.Assign => rw [polyPlaceEq_sound h.1, polyExprEq_sound h.2]
  case PlaceMention.PlaceMention => rw [polyPlaceEq_sound h]
  case SetDiscriminant.SetDiscriminant => rcases h with ⟨⟨rfl, rfl⟩, hp⟩; rw [polyPlaceEq_sound hp]
  case Validate.Validate => rcases h with ⟨rfl, hp⟩; rw [polyPlaceEq_sound hp]
  case Deinit.Deinit => rw [polyPlaceEq_sound h]
  case StorageLive.StorageLive => subst h; rfl
  case StorageDead.StorageDead => subst h; rfl
  all_goals cases h

theorem polyStmtListEq_sound {xs ys : List PolyStatement} (h : polyStmtListEq xs ys = true) : xs = ys :=
  all2Bool_eq (fun _ _ => polyStmtEq_sound) h

/-- Kernel-reducible `LawfulBEq`-style equality for `MiniRust.LLBC.GlobalReloc`. -/
def llbcGlobalRelocEq (a b : MiniRust.LLBC.GlobalReloc) : Bool :=
  a.offset == b.offset && a.globalId == b.globalId && a.targetOffset == b.targetOffset

theorem llbcGlobalRelocEq_sound {a b : MiniRust.LLBC.GlobalReloc}
    (h : llbcGlobalRelocEq a b = true) : a = b := by
  cases a; cases b
  simp only [llbcGlobalRelocEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

def llbcGlobalRelocListEq : List MiniRust.LLBC.GlobalReloc → List MiniRust.LLBC.GlobalReloc → Bool
  | [], [] => true
  | a :: as, b :: bs => llbcGlobalRelocEq a b && llbcGlobalRelocListEq as bs
  | _, _ => false

theorem llbcGlobalRelocListEq_sound :
    ∀ {xs ys : List MiniRust.LLBC.GlobalReloc}, llbcGlobalRelocListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [llbcGlobalRelocListEq, Bool.and_eq_true] at h
    rw [llbcGlobalRelocEq_sound h.1, llbcGlobalRelocListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [llbcGlobalRelocListEq] at h

def llbcScalarTyEq (a b : MiniRust.LLBC.ScalarTy) : Bool := if a = b then true else false
theorem llbcScalarTyEq_sound {a b : MiniRust.LLBC.ScalarTy} (h : llbcScalarTyEq a b = true) : a = b := by
  simp only [llbcScalarTyEq] at h; split at h <;> simp_all

def llbcRefKindEq (a b : MiniRust.LLBC.RefKind) : Bool := if a = b then true else false
theorem llbcRefKindEq_sound {a b : MiniRust.LLBC.RefKind} (h : llbcRefKindEq a b = true) : a = b := by
  simp only [llbcRefKindEq] at h; split at h <;> simp_all

def llbcBuiltinTyEq (a b : MiniRust.LLBC.BuiltinTy) : Bool := if a = b then true else false
theorem llbcBuiltinTyEq_sound {a b : MiniRust.LLBC.BuiltinTy} (h : llbcBuiltinTyEq a b = true) : a = b := by
  simp only [llbcBuiltinTyEq] at h; split at h <;> simp_all

def llbcDbVarEq (a b : MiniRust.LLBC.DbVar) : Bool := if a = b then true else false
theorem llbcDbVarEq_sound {a b : MiniRust.LLBC.DbVar} (h : llbcDbVarEq a b = true) : a = b := by
  simp only [llbcDbVarEq] at h; split at h <;> simp_all

def llbcIntegerValEq (a b : MiniRust.LLBC.IntegerValue) : Bool := if a = b then true else false
theorem llbcIntegerValEq_sound {a b : MiniRust.LLBC.IntegerValue} (h : llbcIntegerValEq a b = true) : a = b := by
  simp only [llbcIntegerValEq] at h; split at h <;> simp_all

def llbcBuiltinFunIdEq (a b : MiniRust.LLBC.BuiltinFunId) : Bool := if a = b then true else false
theorem llbcBuiltinFunIdEq_sound {a b : MiniRust.LLBC.BuiltinFunId} (h : llbcBuiltinFunIdEq a b = true) : a = b := by
  simp only [llbcBuiltinFunIdEq] at h; split at h <;> simp_all

def llbcOptBuiltinTyEq : Option MiniRust.LLBC.BuiltinTy → Option MiniRust.LLBC.BuiltinTy → Bool
  | none, none => true
  | some a, some b => llbcBuiltinTyEq a b
  | _, _ => false

theorem llbcOptBuiltinTyEq_sound :
    ∀ {a b : Option MiniRust.LLBC.BuiltinTy}, llbcOptBuiltinTyEq a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by simp only [llbcOptBuiltinTyEq] at h; rw [llbcBuiltinTyEq_sound h]
  | none, some _, h | some _, none, h => by simp [llbcOptBuiltinTyEq] at h

mutual
  /-- Kernel-reducible structural equality on `MiniRust.LLBC.Ty`. -/
  def llbcTyEqAux (a b : MiniRust.LLBC.Ty) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match a, b with
      | .Scalar s1, .Scalar s2 => llbcScalarTyEq s1 s2
      | .Array e1 l1, .Array e2 l2 => llbcTyEqAux e1 e2 fuel' && llbcConstExprEqAux l1 l2 fuel'
      | .Slice e1, .Slice e2 => llbcTyEqAux e1 e2 fuel'
      | .Adt r1, .Adt r2 => llbcTypeDeclRefEqAux r1 r2 fuel'
      | .Ref p1 k1 r1, .Ref p2 k2 r2 =>
        llbcTyEqAux p1 p2 fuel' && llbcRefKindEq k1 k2 && llbcRegionEqAux r1 r2 fuel'
      | .RawPtr p1 k1, .RawPtr p2 k2 => llbcTyEqAux p1 p2 fuel' && llbcRefKindEq k1 k2
      | .FnDef f1, .FnDef f2 => llbcFnPtrEqAux f1 f2 fuel'
      | .FnPtr a1 r1 v1 ins1 out1 br1 ols1, .FnPtr a2 r2 v2 ins2 out2 br2 ols2 =>
        a1 == a2 &&
        (match r1, r2 with | none, none => true | some x, some y => llbcTyEqAux x y fuel' | _, _ => false) &&
        v1 == v2 &&
        all2Bool (llbcTyEqAux · · fuel') ins1 ins2 &&
        (match out1, out2 with | none, none => true | some x, some y => llbcTyEqAux x y fuel' | _, _ => false) &&
        br1 == br2 &&
        all2Bool (fun (x1, y1) (x2, y2) =>
          llbcRegionEqAux x1 x2 fuel' && llbcRegionEqAux y1 y2 fuel') ols1 ols2
      | .DynTrait t1 as1 cs1 aas1, .DynTrait t2 as2 cs2 aas2 =>
        t1 == t2 &&
        all2Bool (fun (t1, a1, cs1, o1) (t2, a2, cs2, o2) =>
          t1 == t2 && a1 == a2 && cs1 == cs2 &&
          (match o1, o2 with | none, none => true | some x, some y => llbcTyEqAux x y fuel' | _, _ => false)) as1 as2 &&
        cs1 == cs2 &&
        all2Bool (fun x y => match x, y with
          | none, none => true
          | some (ts1, cs1), some (ts2, cs2) =>
            all2Bool (llbcTyEqAux · · fuel') ts1 ts2 && all2Bool (llbcConstExprEqAux · · fuel') cs1 cs2
          | _, _ => false) aas1 aas2
      | .Pattern b1 p1, .Pattern b2 p2 => llbcTyEqAux b1 b2 fuel' && llbcTypePatternEqAux p1 p2 fuel'
      | .Never, .Never => true
      | .TypeVar v1, .TypeVar v2 => llbcDbVarEq v1 v2
      | .TraitType tr1 aid1 g1, .TraitType tr2 aid2 g2 =>
        llbcTraitRefEqAux tr1 tr2 fuel' && aid1 == aid2 && llbcGenericArgsEqAux g1 g2 fuel'
      | .PtrMetadata p1, .PtrMetadata p2 => llbcTyEqAux p1 p2 fuel'
      | .Error m1, .Error m2 => m1 == m2
      | _, _ => false
  termination_by structural fuel

  def llbcRegionEqAux (r1 r2 : MiniRust.LLBC.Region) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match r1, r2 with
      | .Static, .Static => true
      | .Var v1, .Var v2 => llbcDbVarEq v1 v2
      | .Body id1, .Body id2 => id1 == id2
      | .Lub t1, .Lub t2 => llbcTyEqAux t1 t2 fuel'
      | .Llo t1, .Llo t2 => llbcTyEqAux t1 t2 fuel'
      | .Intersection a1 b1, .Intersection a2 b2 =>
        llbcRegionEqAux a1 a2 fuel' && llbcRegionEqAux b1 b2 fuel'
      | .Erased, .Erased => true
      | _, _ => false
  termination_by structural fuel

  def llbcGenericArgsEqAux (g1 g2 : MiniRust.LLBC.GenericArgs) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      all2Bool (llbcTyEqAux · · fuel') g1.types g2.types &&
      all2Bool (llbcConstExprEqAux · · fuel') g1.constGenerics g2.constGenerics &&
      all2Bool (llbcTraitRefEqAux · · fuel') g1.traitRefs g2.traitRefs &&
      all2Bool (llbcRegionEqAux · · fuel') g1.regions g2.regions
  termination_by structural fuel

  def llbcTypeDeclRefEqAux (r1 r2 : MiniRust.LLBC.TypeDeclRef) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      r1.id == r2.id && llbcGenericArgsEqAux r1.generics r2.generics fuel' && llbcOptBuiltinTyEq r1.builtin r2.builtin
  termination_by structural fuel

  def llbcTypePatternEqAux (p1 p2 : MiniRust.LLBC.TypePattern) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match p1, p2 with
      | .NotNull, .NotNull => true
      | .Range lo1 hi1, .Range lo2 hi2 =>
        (match lo1, lo2 with | none, none => true | some x, some y => llbcConstExprEqAux x y fuel' | _, _ => false) &&
        (match hi1, hi2 with | none, none => true | some x, some y => llbcConstExprEqAux x y fuel' | _, _ => false)
      | .OrPattern ps1, .OrPattern ps2 => all2Bool (llbcTypePatternEqAux · · fuel') ps1 ps2
      | .Other m1, .Other m2 => m1 == m2
      | _, _ => false
  termination_by structural fuel

  def llbcTraitRefEqAux (t1 t2 : MiniRust.LLBC.TraitRef) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      let kOk := match t1.kind, t2.kind with
        | .TraitImpl r1, .TraitImpl r2 => r1.id == r2.id && llbcGenericArgsEqAux r1.generics r2.generics fuel'
        | .Clause v1, .Clause v2 => llbcDbVarEq v1 v2
        | .ParentClause b1 c1, .ParentClause b2 c2 => llbcTraitRefEqAux b1 b2 fuel' && c1 == c2
        | .ItemClause b1 a1 c1 g1, .ItemClause b2 a2 c2 g2 =>
          llbcTraitRefEqAux b1 b2 fuel' && a1 == a2 && c1 == c2 && llbcGenericArgsEqAux g1 g2 fuel'
        | .SelfId, .SelfId => true
        | .BuiltinOrAuto n1 ps1 as1 bc1, .BuiltinOrAuto n2 ps2 as2 bc2 =>
          n1 == n2 && all2Bool (llbcTraitRefEqAux · · fuel') ps1 ps2 &&
          all2Bool (fun (a1, x1) (a2, x2) => a1 == a2 && llbcTyEqAux x1 x2 fuel') as1 as2 && bc1 == bc2
        | .Dyn, .Dyn => true
        | .Unknown m1, .Unknown m2 => m1 == m2
        | _, _ => false
      kOk && t1.traitDeclId == t2.traitDeclId && llbcGenericArgsEqAux t1.traitGenerics t2.traitGenerics fuel'
  termination_by structural fuel

  def llbcFnPtrEqAux (f1 f2 : MiniRust.LLBC.FnPtr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      let kOk := match f1.kind, f2.kind with
        | .Fun i1, .Fun i2 => i1 == i2
        | .Trait tr1 m1, .Trait tr2 m2 => llbcTraitRefEqAux tr1 tr2 fuel' && m1 == m2
        | .Builtin b1, .Builtin b2 => llbcBuiltinFunIdEq b1 b2
        | _, _ => false
      kOk && llbcGenericArgsEqAux f1.generics f2.generics fuel'
  termination_by structural fuel

  def llbcConstExprEqAux (c1 c2 : MiniRust.LLBC.ConstExpr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      let kOk := match c1.kind, c2.kind with
        | .Bool a, .Bool b => a == b
        | .Integer a, .Integer b => llbcIntegerValEq a b
        | .Char a, .Char b => a == b
        | .Float a, .Float b => a == b
        | .Str a, .Str b => a == b
        | .ByteStr a, .ByteStr b => a == b
        | .FnDef a, .FnDef b => llbcFnPtrEqAux a b fuel'
        | .FnPtr a, .FnPtr b => llbcFnPtrEqAux a b fuel'
        | .PtrNoProvenance a, .PtrNoProvenance b => a == b
        | .Var a, .Var b => llbcDbVarEq a b
        | .Global id1 g1, .Global id2 g2 => id1 == id2 && llbcGenericArgsEqAux g1 g2 fuel'
        | .SizeOf t1, .SizeOf t2 => llbcTyEqAux t1 t2 fuel'
        | .AlignOf t1, .AlignOf t2 => llbcTyEqAux t1 t2 fuel'
        | .OffsetOf r1 v1 f1, .OffsetOf r2 v2 f2 => llbcTypeDeclRefEqAux r1 r2 fuel' && v1 == v2 && f1 == f2
        | .Discriminant r1 v1, .Discriminant r2 v2 => llbcTypeDeclRefEqAux r1 r2 fuel' && v1 == v2
        | .RawMemory b1 rel1, .RawMemory b2 rel2 => b1 == b2 && llbcGlobalRelocListEq rel1 rel2
        | .RefGlobal id1 g1, .RefGlobal id2 g2 => id1 == id2 && llbcGenericArgsEqAux g1 g2 fuel'
        | .VTableRef tr1, .VTableRef tr2 => llbcTraitRefEqAux tr1 tr2 fuel'
        | .Adt v1 fs1, .Adt v2 fs2 => v1 == v2 && all2Bool (llbcConstExprEqAux · · fuel') fs1 fs2
        | .Repeat v1 n1, .Repeat v2 n2 => llbcConstExprEqAux v1 v2 fuel' && llbcConstExprEqAux n1 n2 fuel'
        | .Call fn1 as1, .Call fn2 as2 => llbcFnPtrEqAux fn1 fn2 fuel' && all2Bool (llbcConstExprEqAux · · fuel') as1 as2
        | .TraitConst tr1 cid1, .TraitConst tr2 cid2 => llbcTraitRefEqAux tr1 tr2 fuel' && cid1 == cid2
        | .Cast i1, .Cast i2 => llbcConstExprEqAux i1 i2 fuel'
        | .TypeId t1, .TypeId t2 => llbcTyEqAux t1 t2 fuel'
        | .Opaque m1, .Opaque m2 => m1 == m2
        | _, _ => false
      kOk && llbcTyEqAux c1.ty c2.ty fuel'
  termination_by structural fuel
end

def llbcTyEq (a b : MiniRust.LLBC.Ty) : Bool := llbcTyEqAux a b 64
def llbcRegionEq (a b : MiniRust.LLBC.Region) : Bool := llbcRegionEqAux a b 64
def llbcTyListEq : List MiniRust.LLBC.Ty → List MiniRust.LLBC.Ty → Bool := all2Bool llbcTyEq
def llbcFnPtrEq (a b : MiniRust.LLBC.FnPtr) : Bool := llbcFnPtrEqAux a b 64
def llbcConstExprEq (a b : MiniRust.LLBC.ConstExpr) : Bool := llbcConstExprEqAux a b 64
def llbcConstExprListEq : List MiniRust.LLBC.ConstExpr → List MiniRust.LLBC.ConstExpr → Bool := all2Bool llbcConstExprEq
def llbcTraitRefEq (a b : MiniRust.LLBC.TraitRef) : Bool := llbcTraitRefEqAux a b 64
def llbcTraitRefListEq : List MiniRust.LLBC.TraitRef → List MiniRust.LLBC.TraitRef → Bool := all2Bool llbcTraitRefEq
def llbcGenericArgsEq (a b : MiniRust.LLBC.GenericArgs) : Bool := llbcGenericArgsEqAux a b 64

private theorem llbcStructuralEqFuel_sound : ∀ fuel,
    (∀ a b, llbcTyEqAux a b fuel = true → a = b) ∧
    (∀ a b, llbcRegionEqAux a b fuel = true → a = b) ∧
    (∀ a b, llbcGenericArgsEqAux a b fuel = true → a = b) ∧
    (∀ a b, llbcTypeDeclRefEqAux a b fuel = true → a = b) ∧
    (∀ a b, llbcTypePatternEqAux a b fuel = true → a = b) ∧
    (∀ a b, llbcTraitRefEqAux a b fuel = true → a = b) ∧
    (∀ a b, llbcFnPtrEqAux a b fuel = true → a = b) ∧
    (∀ a b, llbcConstExprEqAux a b fuel = true → a = b)
  | 0 => ⟨fun _ _ h => by simp [llbcTyEqAux] at h,
          fun _ _ h => by simp [llbcRegionEqAux] at h,
          fun _ _ h => by simp [llbcGenericArgsEqAux] at h,
          fun _ _ h => by simp [llbcTypeDeclRefEqAux] at h,
          fun _ _ h => by simp [llbcTypePatternEqAux] at h,
          fun _ _ h => by simp [llbcTraitRefEqAux] at h,
          fun _ _ h => by simp [llbcFnPtrEqAux] at h,
          fun _ _ h => by simp [llbcConstExprEqAux] at h⟩
  | fuel' + 1 => by
    obtain ⟨ihTy, ihReg, ihGa, ihRef, ihPat, ihTr, ihFn, ihC⟩ := llbcStructuralEqFuel_sound fuel'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b h
      cases a <;> cases b <;> simp only [llbcTyEqAux, Bool.and_eq_true, beq_iff_eq] at h
      case Scalar.Scalar => rw [llbcScalarTyEq_sound h]
      case Array.Array => rw [ihTy _ _ h.1, ihC _ _ h.2]
      case Slice.Slice => rw [ihTy _ _ h]
      case Adt.Adt => rw [ihRef _ _ h]
      case Ref.Ref => rw [ihTy _ _ h.1.1, llbcRefKindEq_sound h.1.2, ihReg _ _ h.2]
      case RawPtr.RawPtr => rw [ihTy _ _ h.1, llbcRefKindEq_sound h.2]
      case FnDef.FnDef => rw [ihFn _ _ h]
      case FnPtr.FnPtr =>
        rcases h with ⟨⟨⟨⟨⟨⟨rfl, ho⟩, rfl⟩, hins⟩, hout⟩, rfl⟩, hols⟩
        have holsEq : ∀ (x y : MiniRust.LLBC.Region × MiniRust.LLBC.Region),
            (llbcRegionEqAux x.1 y.1 fuel' && llbcRegionEqAux x.2 y.2 fuel') = true → x = y := by
          rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hx
          simp only [Bool.and_eq_true] at hx
          rw [ihReg _ _ hx.1, ihReg _ _ hx.2]
        rw [all2Bool_eq ihTy hins, all2Bool_eq holsEq hols]
        congr 1
        · split at ho <;> simp_all; exact ihTy _ _ ho
        · split at hout <;> simp_all; exact ihTy _ _ hout
      case DynTrait.DynTrait =>
        rcases h with ⟨⟨⟨rfl, has⟩, rfl⟩, haas⟩
        have hasEq : ∀ (x y : MiniRust.LLBC.TraitDeclId × MiniRust.LLBC.AssocTypeId × List MiniRust.LLBC.TraitClauseId × Option MiniRust.LLBC.Ty),
            (x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 &&
            (match x.2.2.2, y.2.2.2 with | none, none => true | some x, some y => llbcTyEqAux x y fuel' | _, _ => false)) = true → x = y := by
          rintro ⟨t1, a1, cs1, o1⟩ ⟨t2, a2, cs2, o2⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          rcases hx with ⟨⟨⟨rfl, rfl⟩, rfl⟩, ho⟩
          split at ho <;> simp_all
          exact ihTy _ _ ho
        have haasEq : ∀ (x y : Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr)),
            (match x, y with
            | none, none => true
            | some (ts1, cs1), some (ts2, cs2) =>
              all2Bool (llbcTyEqAux · · fuel') ts1 ts2 && all2Bool (llbcConstExprEqAux · · fuel') cs1 cs2
            | _, _ => false) = true → x = y := by
          intro x y hx
          cases x <;> cases y
          · rfl
          · simp at hx
          · simp at hx
          · rename_i p1 p2; rcases p1 with ⟨ts1, cs1⟩; rcases p2 with ⟨ts2, cs2⟩
            simp only [Bool.and_eq_true] at hx
            rw [all2Bool_eq ihTy hx.1, all2Bool_eq ihC hx.2]
        rw [all2Bool_eq hasEq has, all2Bool_eq haasEq haas]
      case Pattern.Pattern => rw [ihTy _ _ h.1, ihPat _ _ h.2]
      case Never.Never => rfl
      case TypeVar.TypeVar => rw [llbcDbVarEq_sound h]
      case TraitType.TraitType => rcases h with ⟨⟨htr, rfl⟩, hga⟩; rw [ihTr _ _ htr, ihGa _ _ hga]
      case PtrMetadata.PtrMetadata => rw [ihTy _ _ h]
      case Error.Error => subst h; rfl
      all_goals cases h
    · intro r1 r2 h
      cases r1 <;> cases r2 <;> simp only [llbcRegionEqAux, Bool.and_eq_true, beq_iff_eq] at h
      case Static.Static => rfl
      case Var.Var => rw [llbcDbVarEq_sound h]
      case Body.Body => subst h; rfl
      case Lub.Lub => rw [ihTy _ _ h]
      case Llo.Llo => rw [ihTy _ _ h]
      case Intersection.Intersection => rw [ihReg _ _ h.1, ihReg _ _ h.2]
      case Erased.Erased => rfl
      all_goals cases h
    · intro g1 g2 h
      cases g1; cases g2
      simp only [llbcGenericArgsEqAux, Bool.and_eq_true] at h
      rw [all2Bool_eq ihTy h.1.1.1, all2Bool_eq ihC h.1.1.2, all2Bool_eq ihTr h.1.2,
        all2Bool_eq ihReg h.2]
    · intro r1 r2 h
      cases r1; cases r2
      simp only [llbcTypeDeclRefEqAux, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, ihGa _ _ h.1.2, llbcOptBuiltinTyEq_sound h.2]
    · intro p1 p2 h
      cases p1 <;> cases p2 <;> simp only [llbcTypePatternEqAux, Bool.and_eq_true, beq_iff_eq] at h
      case NotNull.NotNull => rfl
      case Range.Range =>
        rcases h with ⟨h1, h2⟩
        congr 1
        · split at h1 <;> simp_all; exact ihC _ _ h1
        · split at h2 <;> simp_all; exact ihC _ _ h2
      case OrPattern.OrPattern => rw [all2Bool_eq ihPat h]
      case Other.Other => subst h; rfl
      all_goals cases h
    · intro t1 t2 h
      cases t1 with | mk k1 td1 tg1 =>
      cases t2 with | mk k2 td2 tg2 =>
      simp only [llbcTraitRefEqAux, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hk, rfl⟩, htg⟩
      rw [ihGa _ _ htg]
      congr 1
      cases k1 <;> cases k2 <;> simp only [Bool.and_eq_true, beq_iff_eq] at hk
      case TraitImpl.TraitImpl =>
        rename_i r1 r2; cases r1; cases r2
        dsimp only at hk
        rw [hk.1, ihGa _ _ hk.2]
      case Clause.Clause => rw [llbcDbVarEq_sound hk]
      case ParentClause.ParentClause => rw [ihTr _ _ hk.1, hk.2]
      case ItemClause.ItemClause =>
        rcases hk with ⟨⟨⟨hb, rfl⟩, rfl⟩, hg⟩
        rw [ihTr _ _ hb, ihGa _ _ hg]
      case SelfId.SelfId => rfl
      case BuiltinOrAuto.BuiltinOrAuto =>
        rcases hk with ⟨⟨⟨rfl, hps⟩, has⟩, rfl⟩
        have hasEq : ∀ (x y : MiniRust.LLBC.AssocTypeId × MiniRust.LLBC.Ty),
            (x.1 == y.1 && llbcTyEqAux x.2 y.2 fuel') = true → x = y := by
          rintro ⟨a1, x1⟩ ⟨a2, x2⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          rw [hx.1, ihTy _ _ hx.2]
        rw [all2Bool_eq ihTr hps, all2Bool_eq hasEq has]
      case Dyn.Dyn => rfl
      case Unknown.Unknown => subst hk; rfl
      all_goals cases hk
    · intro f1 f2 h
      cases f1 with | mk k1 g1 =>
      cases f2 with | mk k2 g2 =>
      simp only [llbcFnPtrEqAux, Bool.and_eq_true] at h
      rcases h with ⟨hk, hg⟩
      rw [ihGa _ _ hg]
      congr 1
      cases k1 <;> cases k2 <;> simp only [Bool.and_eq_true, beq_iff_eq] at hk
      case Fun.Fun => subst hk; rfl
      case Trait.Trait => rw [ihTr _ _ hk.1, hk.2]
      case Builtin.Builtin => rw [llbcBuiltinFunIdEq_sound hk]
      all_goals cases hk
    · intro c1 c2 h
      cases c1 with | mk k1 ty1 =>
      cases c2 with | mk k2 ty2 =>
      simp only [llbcConstExprEqAux, Bool.and_eq_true] at h
      rcases h with ⟨hk, hty⟩
      rw [ihTy _ _ hty]
      congr 1
      cases k1 <;> cases k2 <;> simp only [Bool.and_eq_true, beq_iff_eq] at hk
      case Bool.Bool => subst hk; rfl
      case Integer.Integer => rw [llbcIntegerValEq_sound hk]
      case Char.Char => subst hk; rfl
      case Float.Float => subst hk; rfl
      case Str.Str => subst hk; rfl
      case ByteStr.ByteStr => subst hk; rfl
      case FnDef.FnDef => rw [ihFn _ _ hk]
      case FnPtr.FnPtr => rw [ihFn _ _ hk]
      case PtrNoProvenance.PtrNoProvenance => subst hk; rfl
      case Var.Var => rw [llbcDbVarEq_sound hk]
      case Global.Global => rw [hk.1, ihGa _ _ hk.2]
      case SizeOf.SizeOf => rw [ihTy _ _ hk]
      case AlignOf.AlignOf => rw [ihTy _ _ hk]
      case OffsetOf.OffsetOf => rcases hk with ⟨⟨hr, rfl⟩, rfl⟩; rw [ihRef _ _ hr]
      case Discriminant.Discriminant => rw [ihRef _ _ hk.1, hk.2]
      case RawMemory.RawMemory => rw [hk.1, llbcGlobalRelocListEq_sound hk.2]
      case RefGlobal.RefGlobal => rw [hk.1, ihGa _ _ hk.2]
      case VTableRef.VTableRef => rw [ihTr _ _ hk]
      case Adt.Adt => rw [hk.1, all2Bool_eq ihC hk.2]
      case Repeat.Repeat => rw [ihC _ _ hk.1, ihC _ _ hk.2]
      case Call.Call => rw [ihFn _ _ hk.1, all2Bool_eq ihC hk.2]
      case TraitConst.TraitConst => rw [ihTr _ _ hk.1, hk.2]
      case Cast.Cast => rw [ihC _ _ hk]
      case TypeId.TypeId => rw [ihTy _ _ hk]
      case Opaque.Opaque => subst hk; rfl
      all_goals cases hk

theorem llbcTyEq_sound {a b : MiniRust.LLBC.Ty} (h : llbcTyEq a b = true) : a = b :=
  (llbcStructuralEqFuel_sound 64).1 a b h

theorem llbcRegionEq_sound {a b : MiniRust.LLBC.Region} (h : llbcRegionEq a b = true) : a = b :=
  (llbcStructuralEqFuel_sound 64).2.1 a b h

theorem llbcGenericArgsEq_sound {a b : MiniRust.LLBC.GenericArgs}
    (h : llbcGenericArgsEq a b = true) : a = b :=
  (llbcStructuralEqFuel_sound 64).2.2.1 a b h

mutual
  /-- Total fuel-structural region eraser on `MiniRust.LLBC.Ty`, replacing every `.Ref` region
      with `.Erased`, clearing `GenericArgs.regions`, and clearing `.FnPtr` `regionsOutlive`. -/
  def llbcEraseRegionsTyAux (t : MiniRust.LLBC.Ty) (fuel : Nat) : MiniRust.LLBC.Ty :=
    match fuel with
    | 0 => t
    | fuel' + 1 =>
      match t with
      | .Scalar s => .Scalar s
      | .Array e l => .Array (llbcEraseRegionsTyAux e fuel') (llbcEraseRegionsConstExprAux l fuel')
      | .Slice e => .Slice (llbcEraseRegionsTyAux e fuel')
      | .Adt r => .Adt (llbcEraseRegionsTypeDeclRefAux r fuel')
      | .Ref p k _ => .Ref (llbcEraseRegionsTyAux p fuel') k .Erased
      | .RawPtr p k => .RawPtr (llbcEraseRegionsTyAux p fuel') k
      | .FnDef f => .FnDef (llbcEraseRegionsFnPtrAux f fuel')
      | .FnPtr abi recv? isVar ins out? br _ =>
        .FnPtr abi (recv?.map (llbcEraseRegionsTyAux · fuel')) isVar
          (ins.map (llbcEraseRegionsTyAux · fuel')) (out?.map (llbcEraseRegionsTyAux · fuel')) br []
      | .DynTrait tid as_ cs aas =>
        .DynTrait tid
          (as_.map fun (t1, a1, cs1, o1) => (t1, a1, cs1, o1.map (llbcEraseRegionsTyAux · fuel')))
          cs
          (aas.map fun x => x.map fun (ts1, cs1) =>
            (ts1.map (llbcEraseRegionsTyAux · fuel'), cs1.map (llbcEraseRegionsConstExprAux · fuel')))
      | .Pattern b p => .Pattern (llbcEraseRegionsTyAux b fuel') (llbcEraseRegionsTypePatternAux p fuel')
      | .Never => .Never
      | .TypeVar v => .TypeVar v
      | .TraitType tr aid g =>
        .TraitType (llbcEraseRegionsTraitRefAux tr fuel') aid (llbcEraseRegionsGenericArgsAux g fuel')
      | .PtrMetadata p => .PtrMetadata (llbcEraseRegionsTyAux p fuel')
      | .Error m => .Error m
  termination_by structural fuel

  def llbcEraseRegionsGenericArgsAux (g : MiniRust.LLBC.GenericArgs) (fuel : Nat) : MiniRust.LLBC.GenericArgs :=
    match fuel with
    | 0 => g
    | fuel' + 1 =>
      { regions := []
        types := g.types.map (llbcEraseRegionsTyAux · fuel')
        constGenerics := g.constGenerics.map (llbcEraseRegionsConstExprAux · fuel')
        traitRefs := g.traitRefs.map (llbcEraseRegionsTraitRefAux · fuel') }
  termination_by structural fuel

  def llbcEraseRegionsTypeDeclRefAux (r : MiniRust.LLBC.TypeDeclRef) (fuel : Nat) : MiniRust.LLBC.TypeDeclRef :=
    match fuel with
    | 0 => r
    | fuel' + 1 => { r with generics := llbcEraseRegionsGenericArgsAux r.generics fuel' }
  termination_by structural fuel

  def llbcEraseRegionsTypePatternAux (p : MiniRust.LLBC.TypePattern) (fuel : Nat) : MiniRust.LLBC.TypePattern :=
    match fuel with
    | 0 => p
    | fuel' + 1 =>
      match p with
      | .NotNull => .NotNull
      | .Range lo hi =>
        .Range (lo.map (llbcEraseRegionsConstExprAux · fuel')) (hi.map (llbcEraseRegionsConstExprAux · fuel'))
      | .OrPattern ps => .OrPattern (ps.map (llbcEraseRegionsTypePatternAux · fuel'))
      | .Other m => .Other m
  termination_by structural fuel

  def llbcEraseRegionsTraitRefAux (tr : MiniRust.LLBC.TraitRef) (fuel : Nat) : MiniRust.LLBC.TraitRef :=
    match fuel with
    | 0 => tr
    | fuel' + 1 =>
      let kind' : MiniRust.LLBC.TraitRefKind :=
        match tr.kind with
        | .TraitImpl r => .TraitImpl { r with generics := llbcEraseRegionsGenericArgsAux r.generics fuel' }
        | .Clause v => .Clause v
        | .ParentClause b c => .ParentClause (llbcEraseRegionsTraitRefAux b fuel') c
        | .ItemClause b a c g =>
          .ItemClause (llbcEraseRegionsTraitRefAux b fuel') a c (llbcEraseRegionsGenericArgsAux g fuel')
        | .SelfId => .SelfId
        | .BuiltinOrAuto n ps as_ bc =>
          .BuiltinOrAuto n (ps.map (llbcEraseRegionsTraitRefAux · fuel'))
            (as_.map fun (aid, ty) => (aid, llbcEraseRegionsTyAux ty fuel')) bc
        | .Dyn => .Dyn
        | .Unknown m => .Unknown m
      { tr with kind := kind', traitGenerics := llbcEraseRegionsGenericArgsAux tr.traitGenerics fuel' }
  termination_by structural fuel

  def llbcEraseRegionsFnPtrAux (f : MiniRust.LLBC.FnPtr) (fuel : Nat) : MiniRust.LLBC.FnPtr :=
    match fuel with
    | 0 => f
    | fuel' + 1 =>
      let kind' : MiniRust.LLBC.FnId :=
        match f.kind with
        | .Fun i => .Fun i
        | .Trait tr m => .Trait (llbcEraseRegionsTraitRefAux tr fuel') m
        | .Builtin b => .Builtin b
      { kind := kind', generics := llbcEraseRegionsGenericArgsAux f.generics fuel' }
  termination_by structural fuel

  def llbcEraseRegionsConstExprAux (c : MiniRust.LLBC.ConstExpr) (fuel : Nat) : MiniRust.LLBC.ConstExpr :=
    match fuel with
    | 0 => c
    | fuel' + 1 =>
      let kind' : MiniRust.LLBC.ConstExprKind :=
        match c.kind with
        | .Bool b => .Bool b
        | .Integer v => .Integer v
        | .Char ch => .Char ch
        | .Float n => .Float n
        | .Str s => .Str s
        | .ByteStr bs => .ByteStr bs
        | .FnDef fn => .FnDef (llbcEraseRegionsFnPtrAux fn fuel')
        | .FnPtr fn => .FnPtr (llbcEraseRegionsFnPtrAux fn fuel')
        | .PtrNoProvenance a => .PtrNoProvenance a
        | .Var v => .Var v
        | .Global id g => .Global id (llbcEraseRegionsGenericArgsAux g fuel')
        | .SizeOf ty => .SizeOf (llbcEraseRegionsTyAux ty fuel')
        | .AlignOf ty => .AlignOf (llbcEraseRegionsTyAux ty fuel')
        | .OffsetOf r v f => .OffsetOf (llbcEraseRegionsTypeDeclRefAux r fuel') v f
        | .Discriminant r v => .Discriminant (llbcEraseRegionsTypeDeclRefAux r fuel') v
        | .RawMemory bs rel => .RawMemory bs rel
        | .RefGlobal id g => .RefGlobal id (llbcEraseRegionsGenericArgsAux g fuel')
        | .VTableRef tr => .VTableRef (llbcEraseRegionsTraitRefAux tr fuel')
        | .Adt v fs => .Adt v (fs.map (llbcEraseRegionsConstExprAux · fuel'))
        | .Repeat v n => .Repeat (llbcEraseRegionsConstExprAux v fuel') (llbcEraseRegionsConstExprAux n fuel')
        | .Call fn as_ => .Call (llbcEraseRegionsFnPtrAux fn fuel') (as_.map (llbcEraseRegionsConstExprAux · fuel'))
        | .TraitConst tr cid => .TraitConst (llbcEraseRegionsTraitRefAux tr fuel') cid
        | .Cast inner => .Cast (llbcEraseRegionsConstExprAux inner fuel')
        | .TypeId ty => .TypeId (llbcEraseRegionsTyAux ty fuel')
        | .Opaque m => .Opaque m
      { kind := kind', ty := llbcEraseRegionsTyAux c.ty fuel' }
  termination_by structural fuel
end

/-- Erase all regions inside an LLBC type (`Ref` regions → `.Erased`, `GenericArgs.regions` → `[]`,
    `FnPtr.regionsOutlive` → `[]`). -/
def _root_.MiniRust.LLBC.Ty.eraseRegions (t : MiniRust.LLBC.Ty) : MiniRust.LLBC.Ty :=
  llbcEraseRegionsTyAux t 64

/-- Region-erased structural equality on `MiniRust.LLBC.Ty` (`[P1-A1]`). -/
def llbcTyEqModRegions (a b : MiniRust.LLBC.Ty) : Bool :=
  llbcTyEq a.eraseRegions b.eraseRegions

theorem llbcTyEqModRegions_sound {a b : MiniRust.LLBC.Ty} (h : llbcTyEqModRegions a b = true) :
    a.eraseRegions = b.eraseRegions :=
  llbcTyEq_sound h

end StructuralEq

/-! ## Section 2: Pure LLBC & Poly Helpers -/

section PureLLBCHelpers

/-- Look up a `TypeDecl` in `MiniRust.LLBC.Crate`. -/
@[reducible] def getTypeDecl? (krate : MiniRust.LLBC.Crate) (id : MiniRust.LLBC.TypeDeclId) :
    Option MiniRust.LLBC.TypeDecl :=
  (krate.typeDecls[id]?).join

/-- Look up a `FunDecl` in `MiniRust.LLBC.Crate`. -/
@[reducible] def getFunDecl? (krate : MiniRust.LLBC.Crate) (id : MiniRust.LLBC.FunDeclId) :
    Option MiniRust.LLBC.FunDecl :=
  (krate.funDecls[id]?).join

/-- Look up a `TraitDecl` in `MiniRust.LLBC.Crate`. -/
@[reducible] def getTraitDecl? (krate : MiniRust.LLBC.Crate) (id : MiniRust.LLBC.TraitDeclId) :
    Option MiniRust.LLBC.TraitDecl :=
  (krate.traitDecls[id]?).join

/-- Look up a `TraitImpl` in `MiniRust.LLBC.Crate`. -/
@[reducible] def getTraitImpl? (krate : MiniRust.LLBC.Crate) (id : MiniRust.LLBC.TraitImplId) :
    Option MiniRust.LLBC.TraitImpl :=
  (krate.traitImpls[id]?).join

/-- Look up a local's `PolyTyId` in `pf.locals`. -/
def lookupLocal? (locals : List (Nat × PolyTyId)) (id : Nat) : Option PolyTyId :=
  (locals.find? (fun p => p.1 == id)).map Prod.snd

/-- Computable duplicate-free check on `List Int` for kernel-reducible `Switch` validation. -/
def intListNodup : List Int → Bool
  | [] => true
  | x :: xs => !xs.contains x && intListNodup xs

theorem intListNodup_sound : ∀ {xs : List Int}, intListNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [intListNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hmem
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [hc] at h
      cases h.1
    exact List.nodup_cons.mpr ⟨hnot, intListNodup_sound h.2⟩

/-- Convert `MiniRust.LLBC.IntegerTy` into `MiniRust.IntType`. -/
def integerTyToMini (ptrSize : Nat) (it : MiniRust.LLBC.IntegerTy) : IntType :=
  let signed : Signedness := match it with
    | .Signed _ => .Signed
    | .Unsigned _ => .Unsigned
  { signed, size := ⟨it.byteSize ptrSize⟩ }

/-- Convert `MiniRust.LLBC.RefKind` into `Specr.Mutability`. -/
def refKindToMini : MiniRust.LLBC.RefKind → Mutability
  | .Mut => .Mutable
  | .Shared => .Immutable

def astU8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
def u32IntTy : IntType := { signed := .Unsigned, size := ⟨4⟩ }
def usizeIntTy (ptrSize : Nat) : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }

/-- Unwind basic-block kind transition matching `Lower.lean:3515-3517`. -/
@[reducible] def uwKind : BbKind → BbKind
  | .Regular => .Cleanup
  | _ => .Terminate

/-- Pure ABI-to-`CallingConvention` mapping matching `Lower.lean:160-169`. -/
def lowerAbiToCallingConv? (abi : String) (allowRustCall : Bool := false) :
    Option CallingConvention :=
  match abi with
  | "Rust" => some .Rust
  | "RustCall" => if allowRustCall then some .Rust else none
  | "C" => some .C
  | _ => none

def isFnTraitDeclPure (krate : MiniRust.LLBC.Crate) (tid : MiniRust.LLBC.TraitDeclId) : Bool :=
  match getTraitDecl? krate tid with
  | some td =>
    td.itemMeta.langItem == some "Fn" ||
    td.itemMeta.langItem == some "FnMut" ||
    td.itemMeta.langItem == some "FnOnce"
  | none => false

def isFnTraitFunDeclPure (krate : MiniRust.LLBC.Crate) (fd : MiniRust.LLBC.FunDecl) : Bool :=
  fd.isVTableShim || (fd.traitDeclId?.map (isFnTraitDeclPure krate) |>.getD false)

def isFnTraitVTableFnPtrPure (krate : MiniRust.LLBC.Crate)
    (recvTy? : Option MiniRust.LLBC.Ty) : Bool :=
  match recvTy? with
  | some (.Ref (.DynTrait (some tid) _ _ _) _ _)
  | some (.RawPtr (.DynTrait (some tid) _ _ _) _) => isFnTraitDeclPure krate tid
  | _ => false

def isBoxTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox"

def isNonNullTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "NonNull"

def isDynMetadataTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "DynMetadata"

def isPhantomDataTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "PhantomData"

def isGlobalAllocTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "GlobalAlloc"

def isUnsafeWrapperTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafeCell" || td.itemMeta.langItem == some "UnsafePinned"

def isNonNullRef (krate : MiniRust.LLBC.Crate) (ref : MiniRust.LLBC.TypeDeclRef) : Bool :=
  ((getTypeDecl? krate ref.id).map isNonNullTypeDecl |>.getD false) &&
    ref.generics.types.head?.isSome

def isNonNullTy (krate : MiniRust.LLBC.Crate) : MiniRust.LLBC.Ty → Bool
  | .Adt ref => isNonNullRef krate ref
  | _ => false

def isDynMetadataRef (krate : MiniRust.LLBC.Crate) (ref : MiniRust.LLBC.TypeDeclRef) : Bool :=
  ((getTypeDecl? krate ref.id).map isDynMetadataTypeDecl |>.getD false) &&
    ref.generics.types.head?.isSome

def isDynMetadataTy (krate : MiniRust.LLBC.Crate) : MiniRust.LLBC.Ty → Bool
  | .Adt ref => isDynMetadataRef krate ref
  | _ => false

def isLoweredBoxTy (krate : MiniRust.LLBC.Crate) : MiniRust.LLBC.Ty → Bool
  | .Adt ref =>
    let isBox := ref.builtin == some .Box ||
      ((getTypeDecl? krate ref.id).map isBoxTypeDecl |>.getD false)
    isBox && ref.generics.types.head?.isSome
  | _ => false

def unwrapPatternTy : MiniRust.LLBC.Ty → MiniRust.LLBC.Ty
  | .Pattern inner _ => unwrapPatternTy inner
  | t => t

def derefPointeeTy? (krate : MiniRust.LLBC.Crate) : MiniRust.LLBC.Ty → Option MiniRust.LLBC.Ty
  | .Ref pt _ _ | .RawPtr pt _ => some pt
  | .Pattern inner _ => derefPointeeTy? krate inner
  | ty@(.Adt ref) =>
    if isLoweredBoxTy krate ty || isNonNullTy krate ty then ref.generics.types.head? else none
  | _ => none

def operandTy : MiniRust.LLBC.Operand → MiniRust.LLBC.Ty
  | .Copy p | .Move p => p.ty
  | .Const c => c.ty

def isLeafPtrTy (krate : MiniRust.LLBC.Crate) : MiniRust.LLBC.Ty → Bool
  | .Ref _ _ _ | .RawPtr _ _ => true
  | .Pattern inner _ => isLeafPtrTy krate inner
  | ty@(.Adt _) => isLoweredBoxTy krate ty || isNonNullTy krate ty
  | _ => false

def needsRawPtrWrap (krate : MiniRust.LLBC.Crate) : MiniRust.LLBC.Ty → Bool
  | .Ref _ _ _ | .RawPtr _ _ => false
  | ty@(.Adt _) => !isLoweredBoxTy krate ty
  | _ => true

def vtablePointeeTraitId? (krate : MiniRust.LLBC.Crate) :
    MiniRust.LLBC.Ty → Option MiniRust.LLBC.TraitDeclId
  | .Adt ref => (getTypeDecl? krate ref.id).bind (·.vtableTraitId)
  | _ => none

def substTyTotal (env : MiniRust.LLBC.GenericArgs) (ty : MiniRust.LLBC.Ty)
    (fuel : Nat := 32) : MiniRust.LLBC.Ty :=
  match fuel with
  | 0 => ty
  | fuel' + 1 =>
    match ty with
    | .Scalar s => .Scalar s
    | .Array e l => .Array (substTyTotal env e fuel') l
    | .Slice e => .Slice (substTyTotal env e fuel')
    | .Adt r => .Adt { r with generics := { r.generics with types := r.generics.types.map (substTyTotal env · fuel') } }
    | .Ref p k reg => .Ref (substTyTotal env p fuel') k reg
    | .RawPtr p k => .RawPtr (substTyTotal env p fuel') k
    | .FnDef fp => .FnDef fp
    | .FnPtr abi r v ins out? br ols =>
      .FnPtr abi (r.map (substTyTotal env · fuel')) v
        (ins.map (substTyTotal env · fuel')) (out?.map (substTyTotal env · fuel')) br ols
    | .DynTrait tid assocs cs aargs => .DynTrait tid assocs cs aargs
    | .Pattern b p => .Pattern (substTyTotal env b fuel') p
    | .Never => .Never
    | .TypeVar v =>
      if v.depth == 0 then (env.types[v.id]?).getD (.TypeVar v)
      else .TypeVar v
    | .TraitType tr aid g =>
      .TraitType tr aid { g with types := g.types.map (substTyTotal env · fuel') }
    | .PtrMetadata p => .PtrMetadata (substTyTotal env p fuel')
    | .Error m => .Error m
termination_by structural fuel

def pointeeVTableTraitId? (krate : MiniRust.LLBC.Crate) (pt : MiniRust.LLBC.Ty)
    (fuel : Nat := 32) : Option MiniRust.LLBC.TraitDeclId :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pt with
    | .DynTrait tid? _ _ _ => tid?
    | .Pattern inner _ => pointeeVTableTraitId? krate inner fuel'
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.ptrMetadata with
        | .VTable vtId => (getTypeDecl? krate vtId).bind (·.vtableTraitId)
        | .InheritFrom inner => pointeeVTableTraitId? krate (substTyTotal ref.generics inner) fuel'
        | _ => none
      | none => none
    | _ => none

-- Pure fuel-bounded `tyDefinitelyNoRetag` without decrementing `fuel` across list siblings (`P1-5`).
def tyDefinitelyNoRetag (krate : MiniRust.LLBC.Crate) (ty : MiniRust.LLBC.Ty)
    (fuel : Nat := 12) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Scalar _ | .FnDef _ | .FnPtr _ _ _ _ _ _ _ | .RawPtr _ _ | .Never | .PtrMetadata _ => true
    | .Array e _ | .Slice e | .Pattern e _ => tyDefinitelyNoRetag krate e fuel'
    | .Adt ref =>
      if ref.builtin == some .Str then true
      else if ref.builtin == some .Box then false
      else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
        ref.generics.types.all (tyDefinitelyNoRetag krate · fuel')
      else match getTypeDecl? krate ref.id with
        | none => false
        | some td =>
          if isBoxTypeDecl td then false
          else if isPhantomDataTypeDecl td || isNonNullTypeDecl td || isDynMetadataTypeDecl td then true
          else if isUnsafeWrapperTypeDecl td then
            match ref.generics.types.head? with
            | some inner => tyDefinitelyNoRetag krate inner fuel'
            | none => false
          else match td.kind with
            | .Struct fs => fs.all (fun f => tyDefinitelyNoRetag krate (substTyTotal ref.generics f.ty) fuel')
            | .Enum vs => vs.all (fun v => v.fields.all (fun f => tyDefinitelyNoRetag krate (substTyTotal ref.generics f.ty) fuel'))
            | .Union _ => true
            | .Alias inner => tyDefinitelyNoRetag krate (substTyTotal ref.generics inner) fuel'
            | .Opaque | .Error _ => false
    | _ => false
termination_by structural fuel

def rvalueNeedsRetag : MiniRust.LLBC.Rvalue → Bool
  | .Use _ b => b
  | .UnaryOp (.Cast (.Transmute _)) _
  | .UnaryOp (.Cast (.Unsize ..)) _
  | .UnaryOp (.Cast (.Concretize ..)) _
  | .UnaryOp (.Cast (.Other "Subtype")) _
  | .Aggregate ..
  | .Repeat .. => true
  | _ => false

def unwrapConstCast (c : MiniRust.LLBC.ConstExpr) (fuel : Nat := 16) : MiniRust.LLBC.ConstExpr :=
  match fuel with
  | 0 => c
  | fuel' + 1 =>
    match c with
    | { kind := .Cast inner, .. } => unwrapConstCast inner fuel'
    | _ => c

def constNatVal? (c : MiniRust.LLBC.ConstExpr) : Option Nat :=
  match (unwrapConstCast c).kind with
  | .Integer iv => if iv.value ≥ 0 then some iv.value.toNat else none
  | _ => none

def operandNatVal? : MiniRust.LLBC.Operand → Option Nat
  | .Const c => constNatVal? c
  | _ => none

def constSwitchInt? (krate : MiniRust.LLBC.Crate) (c : MiniRust.LLBC.ConstExpr) : Option Int :=
  match c.kind with
  | .Integer iv => some iv.value
  | .Bool b => some (if b then 1 else 0)
  | .Char ch => some ch.val.toNat
  | .Discriminant tref vid =>
    match getTypeDecl? krate tref.id with
    | some td =>
      match td.kind with
      | .Enum vs => (vs[vid]?).map (·.discriminant.value)
      | _ => none
    | none => none
  | _ => none

def tyIsKnownUnsizedPure (krate : MiniRust.LLBC.Crate) (ty : MiniRust.LLBC.Ty)
    (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match unwrapPatternTy ty with
    | .Slice _ | .DynTrait _ _ _ _ => true
    | .Adt ref =>
      if ref.builtin == some .Str then true
      else match getTypeDecl? krate ref.id with
        | some td =>
          match td.kind with
          | .Alias inner => tyIsKnownUnsizedPure krate (substTyTotal ref.generics inner) fuel'
          | _ =>
            match td.ptrMetadata with
            | .None => false
            | .Length | .VTable _ => true
            | .InheritFrom inner => tyIsKnownUnsizedPure krate (substTyTotal ref.generics inner) fuel'
        | none => false
    | _ => false

def adtPackAlignAny? (krate : MiniRust.LLBC.Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 16) :
    Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match unwrapPatternTy ty with
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => adtPackAlignAny? krate (substTyTotal ref.generics inner) fuel'
        | _ =>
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

def placePackedMinAlignAny? (krate : MiniRust.LLBC.Crate) (p : MiniRust.LLBC.Place)
    (fuel : Nat := 64) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match p.kind with
    | .Local _ | .Global _ _ => none
    | .Projection base elem =>
      match elem with
      | .Deref => none
      | .Field _ _ =>
        let outer := placePackedMinAlignAny? krate base fuel'
        let here := adtPackAlignAny? krate base.ty
        match outer, here with
        | some a, some b => some (Nat.min a b)
        | some a, none => some a
        | none, some b => some b
        | none, none => none
      | .Index _ _ | .Subslice _ _ _ | .Offset _ _ | .PtrMetadata =>
        placePackedMinAlignAny? krate base fuel'

def packedSubsliceInfoAny? (krate : MiniRust.LLBC.Crate) (p : MiniRust.LLBC.Place) :
    Option (MiniRust.LLBC.Place × Nat × Nat) :=
  match p.kind with
  | .Projection base (.Subslice fromOp _ _) =>
    if (placePackedMinAlignAny? krate base).isSome then
      match unwrapPatternTy p.ty with
      | .Array _ lenConst =>
        match operandNatVal? fromOp, constNatVal? lenConst with
        | some fromIdx, some count => some (base, fromIdx, count)
        | _, _ => none
      | _ => none
    else none
  | _ => none

/-- Pure marker-trait traversal for `DynTrait` matching `Oracle.dynTraitMarkers` without `Std.HashSet`. -/
def dynTraitMarkersPure (krate : MiniRust.LLBC.Crate)
    (clauseTids : List MiniRust.LLBC.TraitDeclId) : Bool × Bool × Bool :=
  let rec enqueueUnique (seen : List MiniRust.LLBC.TraitDeclId)
      (q : List MiniRust.LLBC.TraitDeclId) :
      List MiniRust.LLBC.TraitDeclId →
      List MiniRust.LLBC.TraitDeclId × List MiniRust.LLBC.TraitDeclId
    | [] => (seen, q)
    | cid :: rest =>
      if seen.contains cid then enqueueUnique seen q rest
      else enqueueUnique (cid :: seen) (cid :: q) rest
  let (seen0, q0) := enqueueUnique [] [] clauseTids
  let maxSteps := krate.traitDecls.size + clauseTids.length + 1
  let rec go : Nat → List MiniRust.LLBC.TraitDeclId → List MiniRust.LLBC.TraitDeclId →
      Bool → Bool → Bool → Bool × Bool × Bool
    | 0, _, _, isF, isU, isUU => (isF, isU, isUU)
    | _ + 1, _, [], isF, isU, isUU => (isF, isU, isUU)
    | fuel' + 1, seen, cid :: rest, isF, isU, isUU =>
      match getTraitDecl? krate cid with
      | none => go fuel' seen rest isF isU isUU
      | some td =>
        let isF' := isF || td.itemMeta.langItem == some "Freeze"
        let isU' := isU || td.itemMeta.langItem == some "Unpin"
        let isUU' := isUU || td.itemMeta.langItem == some "UnsafeUnpin"
        let (seen', q') := enqueueUnique seen rest (td.impliedSelfClauses.map Prod.snd)
        go fuel' seen' q' isF' isU' isUU'
  go maxSteps seen0 q0 false false false

def insertRangeSortedPure (r : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [r]
  | x :: xs =>
    if r.1 < x.1 || (r.1 == x.1 && r.2 ≤ x.2) then r :: x :: xs
    else x :: insertRangeSortedPure r xs

def collectValidIntRangesPure (minV maxV : Int) (pat : MiniRust.LLBC.TypePattern)
    (fuel : Nat := 32) : Option (List (Int × Int)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pat with
    | .Range lo hi => do
      let l ← match lo with
        | none => some minV
        | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
      let h ← match hi with
        | none => some maxV
        | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
      return [(l, h)]
    | .OrPattern ps =>
      ps.foldlM (fun acc p => do
        let r ← collectValidIntRangesPure minV maxV p fuel'
        return acc ++ r) []
    | _ => none
termination_by structural fuel

private def scanPatternRanges (maxV upper : Int) (cur : Int) (niches : List (Int × Int)) :
    List (Int × Int) → List (Int × Int)
  | [] => niches ++ [(cur, upper)]
  | (lo, hi) :: rest =>
    let niches' := if lo > cur then niches ++ [(cur, lo)] else niches
    if hi ≥ maxV then niches'
    else
      let cur' := if hi + 1 > cur then hi + 1 else cur
      scanPatternRanges maxV upper cur' niches' rest

/-- Pure kernel-reducible version of `Oracle.computePrimPattern`. -/
def computePrimPatternPure (ptrSize : Nat) (base : MiniRust.LLBC.Ty)
    (pat : MiniRust.LLBC.TypePattern) : Option (Option PrimPattern) :=
  match pat with
  | .NotNull =>
    match base with
    | .Ref _ _ _ | .RawPtr _ _ | .FnPtr _ _ _ _ _ _ _ => some (some .PatternedPtrNonNull)
    | _ => none
  | .Range _ _ | .OrPattern _ =>
    match base with
    | .Scalar (.Integer it) =>
      let bits := it.byteSize ptrSize * 8
      let (minV, maxV) : Int × Int := match it with
        | .Unsigned _ => (0, (2 ^ bits : Nat) - 1)
        | .Signed _ => (-((2 ^ (bits - 1) : Nat) : Int), ((2 ^ (bits - 1) : Nat) : Int) - 1)
      let upper := maxV + 1
      match collectValidIntRangesPure minV maxV pat with
      | none => none
      | some raw =>
        let clamped := raw.filter fun (lo, hi) => lo ≤ hi && hi ≥ minV && lo ≤ maxV
        let sorted := clamped.foldr insertRangeSortedPure []
        let niches := scanPatternRanges maxV upper minV [] sorted
        if niches.isEmpty then some none else some (some (.PatternedInt niches))
    | _ => none
  | .Other _ => none

-- Pure fuel-bounded `isProvablyBitwiseCloneTy` without `partial` or `Std.HashMap`.
def isProvablyBitwiseCloneTyPure (krate : MiniRust.LLBC.Crate)
    (ty : MiniRust.LLBC.Ty) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Scalar (.Integer _) | .Scalar .Bool | .Scalar .Char => true
    | .Ref _ .Shared _ => true
    | .RawPtr _ _ => true
    | .FnDef _ | .FnPtr _ _ _ _ _ _ _ | .Never | .PtrMetadata _ => true
    | .Pattern base _ => isProvablyBitwiseCloneTyPure krate base fuel'
    | .Array elem _ => isProvablyBitwiseCloneTyPure krate elem fuel'
    | .TraitType tr assocId gatArgs =>
      match tr.kind with
      | .TraitImpl implRef =>
        match krate.traitImpls[implRef.id]? with
        | some (some timpl) =>
          match timpl.types.find? (fun p => p.1 == assocId) with
          | some (_, assocTy) =>
            let combined : MiniRust.LLBC.GenericArgs := {
              types := implRef.generics.types ++ gatArgs.types
              constGenerics := implRef.generics.constGenerics ++ gatArgs.constGenerics
              traitRefs := implRef.generics.traitRefs ++ gatArgs.traitRefs
            }
            isProvablyBitwiseCloneTyPure krate (substTyTotal combined assocTy) fuel'
          | none => false
        | _ => false
      | .BuiltinOrAuto _ _ assocTypes _ =>
        match assocTypes.find? (fun p => p.1 == assocId) with
        | some (_, assocTy) => isProvablyBitwiseCloneTyPure krate assocTy fuel'
        | none => false
      | _ => false
    | .Adt ref =>
      match ref.builtin with
      | some (.Tuple _) => ref.generics.types.all (isProvablyBitwiseCloneTyPure krate · fuel')
      | some _ => false
      | none =>
        match getTypeDecl? krate ref.id with
        | none => false
        | some td =>
          if isNonNullTypeDecl td || isDynMetadataTypeDecl td || isPhantomDataTypeDecl td then true
          else if td.isClosure then
            match td.kind with
            | .Struct fs => fs.all (fun f => isProvablyBitwiseCloneTyPure krate (substTyTotal ref.generics f.ty) fuel')
            | _ => false
          else false
    | _ => false
termination_by structural fuel

/-- Look up statement `idx` of basic block `bb` in `blocks`, requiring `blk.kind = expectedKind`. -/
def polyBlockStmtAtKind? (blocks : PolyBlockMap) (bb idx : Nat) (expectedKind : BbKind) :
    Option PolyStatement :=
  (lookupBlock? blocks bb).bind fun blk =>
    if blk.kind == expectedKind then blk.statements[idx]? else none

/-- Look up the suffix `(blk.statements.drop idx, blk.terminator, blk.kind)` of basic block `bb`,
    returning `none` if `bb` is missing or `idx > blk.statements.length`. -/
def polyBlockDrop? (blocks : PolyBlockMap) (bb idx : Nat) :
    Option (List PolyStatement × PolyTerminator × BbKind) :=
  match lookupBlock? blocks bb with
  | none => none
  | some blk =>
    if idx ≤ blk.statements.length then
      some (blk.statements.drop idx, blk.terminator, blk.kind)
    else none

private theorem bbKind_eq_of_beq {a b : BbKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem polyBlockStmtAtKind?_some_lookup {blocks : PolyBlockMap} {bb idx : Nat}
    {expectedKind : BbKind} {s : PolyStatement}
    (h : polyBlockStmtAtKind? blocks bb idx expectedKind = some s) :
    ∃ blk, lookupBlock? blocks bb = some blk ∧ blk.kind = expectedKind ∧ blk.statements[idx]? = some s := by
  simp only [polyBlockStmtAtKind?] at h
  cases hblk : lookupBlock? blocks bb with
  | none => rw [hblk] at h; simp at h
  | some blk =>
    rw [hblk] at h
    simp only [Option.bind_some] at h
    cases hk : blk.kind == expectedKind
    · rw [hk] at h; simp at h
    · rw [hk] at h
      simp only [↓reduceIte] at h
      exact ⟨blk, rfl, bbKind_eq_of_beq hk, h⟩

theorem polyBlockDrop?_some_lookup {blocks : PolyBlockMap} {bb idx : Nat}
    {ss : List PolyStatement} {term : PolyTerminator} {kind : BbKind}
    (h : polyBlockDrop? blocks bb idx = some (ss, term, kind)) :
    ∃ fullSs,
      lookupBlock? blocks bb = some { statements := fullSs, terminator := term, kind } ∧
      idx ≤ fullSs.length ∧
      fullSs.drop idx = ss := by
  simp only [polyBlockDrop?] at h
  cases hblk : lookupBlock? blocks bb with
  | none => rw [hblk] at h; simp at h
  | some blk =>
    rw [hblk] at h
    by_cases hle : idx ≤ blk.statements.length
    · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases blk with ⟨fullSs, bterm, bkind⟩
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨fullSs, rfl, hle, rfl⟩
    · simp only [hle, ↓reduceIte] at h
      cases h

def isEnumPlaceTy (krate : MiniRust.LLBC.Crate) (ty : MiniRust.LLBC.Ty) : Bool :=
  match ty with
  | .Adt ref =>
    match getTypeDecl? krate ref.id with
    | some td => match td.kind with | .Enum _ => true | _ => false
    | none => false
  | _ => false

def isNoopDestructFnPtr (fp : MiniRust.LLBC.FnPtr) : Bool :=
  match fp.kind with
  | .Trait { kind := .BuiltinOrAuto true _ _ _, .. } _ => true
  | _ => false

end PureLLBCHelpers

/-! ## Section 3: Expression, Type, Place, Operand, Rvalue, & Switch Checkers -/

section ExpressionCheckers

def isU8PolyTy (bundle : PolyBundle) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.Int ⟨.Unsigned, ⟨1⟩⟩) => true
  | _ => false

def isU32PolyTy (bundle : PolyBundle) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.Int ⟨.Unsigned, ⟨4⟩⟩) => true
  | _ => false

def isUsizePolyTy (ptrSize : Nat) (bundle : PolyBundle) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.Int it) => it == usizeIntTy ptrSize
  | _ => false

theorem isU8PolyTy_sound {bundle : PolyBundle} {id : PolyTyId}
    (h : isU8PolyTy bundle id = true) :
    bundle.polyTypes[id]? = some (.Int astU8IntTy) := by
  simp only [isU8PolyTy] at h
  split at h
  · rename_i heq; exact heq
  · simp at h

theorem isU32PolyTy_sound {bundle : PolyBundle} {id : PolyTyId}
    (h : isU32PolyTy bundle id = true) :
    bundle.polyTypes[id]? = some (.Int u32IntTy) := by
  simp only [isU32PolyTy] at h
  split at h
  · rename_i heq; exact heq
  · simp at h

def isBoolPolyTy (bundle : PolyBundle) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some .Bool => true
  | _ => false

def isCharPolyTy (bundle : PolyBundle) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some .Char => true
  | _ => false

def isStdGlobalAllocTyPure (krate : MiniRust.LLBC.Crate) (ty : MiniRust.LLBC.Ty)
    (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => isStdGlobalAllocTyPure krate (substTyTotal ref.generics inner) fuel'
        | _ => isGlobalAllocTypeDecl td
      | none => false
    | .TraitType tr assocId gatArgs =>
      match tr.kind with
      | .TraitImpl implRef =>
        match getTraitImpl? krate implRef.id with
        | some timpl =>
          match timpl.types.find? (fun p => p.1 == assocId) with
          | some (_, assocTy) =>
            let combined : MiniRust.LLBC.GenericArgs := {
              types := implRef.generics.types ++ gatArgs.types
              constGenerics := implRef.generics.constGenerics ++ gatArgs.constGenerics
              traitRefs := implRef.generics.traitRefs ++ gatArgs.traitRefs
            }
            isStdGlobalAllocTyPure krate (substTyTotal combined assocTy) fuel'
          | none => false
        | none => false
      | .BuiltinOrAuto _ _ assocTypes _ =>
        match assocTypes.find? (fun p => p.1 == assocId) with
        | some (_, assocTy) => isStdGlobalAllocTyPure krate assocTy fuel'
        | none => false
      | _ => false
    | _ => false
termination_by structural fuel

def isUnitPolyTy (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some .FnDef => true
  | some (.Adt 0 [] [] []) =>
    match getTypeDecl? krate 0 with
    | some td =>
      match td.kind with
      | .Struct [] =>
        td.generics.numTypes == 0 && td.generics.numConsts == 0 &&
        (td.itemMeta.isBuiltinTuple || td.itemMeta.name == "()" ||
          (!td.itemMeta.isLocal && td.itemMeta.shortName == "Tuple0")) &&
        !isBoxTypeDecl td && !isUnsafeWrapperTypeDecl td
      | _ => false
    | none => false
  | _ => false

def isVTablePtrPolyTy (bundle : PolyBundle) (traitId : Nat) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.VTablePtr tid) => tid == traitId
  | _ => false

mutual
  /-- Fuel-bounded decidable checker relating `MiniRust.LLBC.Ty` to `PolyTyId` in `bundle`,
      without decrementing `fuel` across list siblings (`P1-4`, `P1-5`). -/
  def checkTyLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (ty : MiniRust.LLBC.Ty) (ptyId : PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.polyTypes[ptyId]? with
      | none => false
      | some def_ =>
        match ty, def_ with
        | .Scalar (.Integer it), .Int mit => mit == integerTyToMini ptrSize it
        | .Scalar .Bool, .Bool => true
        | .Scalar .Char, .Char => true
        | .Scalar (.Float _), .Unsupported _ => true
        | .Array elem len, .Array e c =>
          checkTyLowersAux krate ptrSize bundle elem e fuel' &&
          checkConstLowersAux krate ptrSize bundle len c fuel'
        | .Slice elem, .Slice e =>
          checkTyLowersAux krate ptrSize bundle elem e fuel'
        | .Ref pointee _ _, .VTablePtr vtTid =>
          vtablePointeeTraitId? krate pointee == some vtTid
        | .Ref pointee rk _, .Ref mrk p =>
          mrk == refKindToMini rk &&
          (vtablePointeeTraitId? krate pointee).isNone &&
          checkTyLowersAux krate ptrSize bundle pointee p fuel'
        | .RawPtr pointee _, .VTablePtr vtTid =>
          vtablePointeeTraitId? krate pointee == some vtTid
        | .RawPtr pointee _, .RawPtr p =>
          (vtablePointeeTraitId? krate pointee).isNone &&
          checkTyLowersAux krate ptrSize bundle pointee p fuel'
        | .FnDef _, .FnDef => true
        | .FnPtr abi recvTy? isVar _ _ _ _, .FnPtr =>
          !isVar && (abi == "Rust" || abi == "C" ||
            (abi == "RustCall" && isFnTraitVTableFnPtrPure krate recvTy?))
        | .FnPtr abi recvTy? isVar _ _ _ _, .Unsupported _ =>
          isVar || !(abi == "Rust" || abi == "C" ||
            (abi == "RustCall" && isFnTraitVTableFnPtrPure krate recvTy?))
        | .Never, .Never => true
        | .DynTrait none _ _ _, .Unsupported _ => true
        | .DynTrait (some tid) assocs clauseTids assocTraitArgs,
          .DynTrait ptid passocs pIsFreeze pIsUnpin passocTraitArgs =>
          let (expFreeze, rawUnpin, rawUnsafeUnpin) := dynTraitMarkersPure krate clauseTids
          let expUnpin := rawUnpin && rawUnsafeUnpin
          let extraOk :=
            if rawUnpin == rawUnsafeUnpin then true
            else bundle.dynExtraMarkers.contains (ptyId, rawUnpin, rawUnsafeUnpin)
          tid == ptid &&
          pIsFreeze == expFreeze &&
          pIsUnpin == expUnpin &&
          extraOk &&
          all2Bool (fun (trTid, aid, sp, ty?) (ptrTid, paid, psp, ptyId?) =>
            trTid == ptrTid && aid == paid && sp == psp &&
            match ty?, ptyId? with
            | some ty, some pid => checkTyLowersAux krate ptrSize bundle ty pid fuel'
            | none, none => true
            | some _, none => true
            | none, some _ => false) assocs passocs &&
          all2Bool (fun a pa =>
            match a, pa with
            | none, none => true
            | some (tys, cs), some (ptys, pcs) =>
              all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') tys ptys &&
              all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') cs pcs
            | some _, none => true
            | _, _ => false) assocTraitArgs passocTraitArgs
        | .PtrMetadata pointee, .PtrMetadata p =>
          checkTyLowersAux krate ptrSize bundle pointee p fuel'
        | .Pattern base pat, .Pattern b ppat =>
          match computePrimPatternPure ptrSize base pat with
          | some expPat =>
            ppat == expPat && checkTyLowersAux krate ptrSize bundle base b fuel'
          | none => false
        | .Pattern base pat, .Unsupported _ =>
          (computePrimPatternPure ptrSize base pat).isNone
        | .TypeVar v, .TypeVar d i => v.depth == d && v.id == i
        | .TraitType tr aid g, .TraitType trId paid tArgs cArgs trArgs =>
          aid == paid &&
          checkTraitRefLowersAux krate ptrSize bundle tr trId fuel' &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') g.types tArgs &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') g.constGenerics cArgs &&
          all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel') g.traitRefs trArgs
        | .Error _, .Unsupported _ => true
        | .Adt ref, _ =>
          let isBox := ref.builtin == some .Box ||
            ((getTypeDecl? krate ref.id).map isBoxTypeDecl |>.getD false)
          if isBox && ref.generics.types.head?.isSome then
            match def_, ref.generics.types.head? with
            | .Box ptId allocId?, some pt =>
              checkTyLowersAux krate ptrSize bundle pt ptId fuel' &&
              match allocId?, ref.generics.types[1]? with
              | none, none => true
              | none, some aty => isStdGlobalAllocTyPure krate aty
              | some aid, some aty =>
                !isStdGlobalAllocTyPure krate aty &&
                checkTyLowersAux krate ptrSize bundle aty aid fuel'
              | some _, none => false
            | _, _ => false
          else if isNonNullRef krate ref then
            match def_, ref.generics.types.head? with
            | .Pattern rawPtrId (some .PatternedPtrNonNull), some pt =>
              match bundle.polyTypes[rawPtrId]? with
              | some (.RawPtr p) => checkTyLowersAux krate ptrSize bundle pt p fuel'
              | _ => false
            | _, _ => false
          else if isDynMetadataRef krate ref then
            match def_, ref.generics.types.head? with
            | .DynMetadata ptId, some pt => checkTyLowersAux krate ptrSize bundle pt ptId fuel'
            | _, _ => false
          else if ref.builtin == some .Str then
            match def_ with
            | .Slice u8Id => isU8PolyTy bundle u8Id
            | _ => false
          else
            match def_ with
            | .Adt did tArgs cArgs trArgs =>
              ref.id == did &&
              all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') ref.generics.types tArgs &&
              all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') ref.generics.constGenerics cArgs &&
              all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel') ref.generics.traitRefs trArgs
            | _ => false
        | _, _ => false
  termination_by structural fuel

  def checkTraitRefLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (tr : MiniRust.LLBC.TraitRef) (trId : TraitRefId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.traitRefs[trId]? with
      | none => false
      | some def_ =>
        let tid := tr.traitDeclId
        match tr.kind, def_ with
        | .TraitImpl iref, .TraitImpl pid ptid tArgs cArgs trArgs =>
          iref.id == pid && tid == ptid &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') iref.generics.types tArgs &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') iref.generics.constGenerics cArgs &&
          all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel') iref.generics.traitRefs trArgs
        | .Clause v, .Clause d i ptid =>
          v.depth == d && v.id == i && tid == ptid
        | .ParentClause base cid, .ParentClause bId pcid ptid tArgs cArgs =>
          cid == pcid && tid == ptid &&
          checkTraitRefLowersAux krate ptrSize bundle base bId fuel' &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') tr.traitGenerics.types tArgs &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') tr.traitGenerics.constGenerics cArgs
        | .SelfId, .SelfId ptid => tid == ptid
        | .BuiltinOrAuto isNoop parents assocs isBuiltinClone,
          .BuiltinOrAuto ptid pisNoop pIds aIds pointeeSelfTy? pisCopyClone =>
          let pointeeOk :=
            if assocs.isEmpty &&
               ((getTraitDecl? krate tid).map fun td =>
                 td.itemMeta.langItem == some "PointeeTrait") == some true then
              match tr.traitGenerics.types[0]?, pointeeSelfTy? with
              | some st, some pst => checkTyLowersAux krate ptrSize bundle st pst fuel'
              | none, none => true
              | _, _ => false
            else pointeeSelfTy?.isNone
          let expCopyClone := isBuiltinClone && match tr.traitGenerics.types.head? with
            | some selfTy => isProvablyBitwiseCloneTyPure krate selfTy
            | none => false
          tid == ptid && isNoop == pisNoop &&
          pisCopyClone == expCopyClone &&
          pointeeOk &&
          all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel') parents pIds &&
          all2Bool (fun (a1, t1) (a2, t2) => a1 == a2 && checkTyLowersAux krate ptrSize bundle t1 t2 fuel') assocs aIds
        | .Dyn, .Dyn ptid tArgs cArgs =>
          tid == ptid &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') tr.traitGenerics.types tArgs &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') tr.traitGenerics.constGenerics cArgs
        | .ItemClause base aid cid g,
          .ItemClause bId paid pcid ptid tArgs cArgs trArgs trTys trCs =>
          aid == paid && cid == pcid && tid == ptid &&
          checkTraitRefLowersAux krate ptrSize bundle base bId fuel' &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') g.types tArgs &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') g.constGenerics cArgs &&
          all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel') g.traitRefs trArgs &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') tr.traitGenerics.types trTys &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') tr.traitGenerics.constGenerics trCs
        | .Unknown _, .Unsupported _ => true
        | _, _ => false
  termination_by structural fuel

  def checkConstLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (c : MiniRust.LLBC.ConstExpr) (pc : PolyConst) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match c.kind, pc with
      | .Bool b1, .Bool b2 => b1 == b2
      | .Integer iv, .Int v mt => iv.value == v && mt == integerTyToMini ptrSize iv.ty
      | .Char ch, .Int v mt => (ch.val.toNat : Int) == v && mt == u32IntTy
      | .Var dv, .Var d i => dv.depth == d && dv.id == i
      | .SizeOf ty, .SizeOf pty => checkTyLowersAux krate ptrSize bundle ty pty fuel'
      | .AlignOf ty, .AlignOf pty => checkTyLowersAux krate ptrSize bundle ty pty fuel'
      | .TypeId ty, .TypeId pty => checkTyLowersAux krate ptrSize bundle ty pty fuel'
      | .OffsetOf tref vid? fid, .OffsetOf pt vid?' fid' =>
        vid? == vid?' && fid == fid' &&
        checkTyLowersAux krate ptrSize bundle (.Adt tref) pt fuel'
      | .PtrNoProvenance a1, .PtrNoProvenance a2 => a1 == a2
      | .FnDef fp, .FnPtr fid tArgs cArgs trArgs
      | .FnPtr fp, .FnPtr fid tArgs cArgs trArgs =>
        match fp.kind with
        | .Fun ffid =>
          ffid == fid &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') fp.generics.types tArgs &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') fp.generics.constGenerics cArgs &&
          all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel') fp.generics.traitRefs trArgs
        | _ => false
      | .FnDef fp, .TraitFnPtr trId mid tArgs cArgs trArgs selfTy?
      | .FnPtr fp, .TraitFnPtr trId mid tArgs cArgs trArgs selfTy? =>
        match fp.kind with
        | .Trait tr fmid =>
          fmid == mid &&
          checkTraitRefLowersAux krate ptrSize bundle tr trId fuel' &&
          all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') fp.generics.types tArgs &&
          all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') fp.generics.constGenerics cArgs &&
          all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel') fp.generics.traitRefs trArgs &&
          (match tr.traitGenerics.types[0]?, selfTy? with
           | some st, some pst => checkTyLowersAux krate ptrSize bundle st pst fuel'
           | none, none => true
           | _, _ => false)
        | _ => false
      | .Global gid g, .GlobalRef did tArgs cArgs =>
        gid == did &&
        all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel') g.types tArgs &&
        all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel') g.constGenerics cArgs
      | .Discriminant tref vid, .Int v mt =>
        match getTypeDecl? krate tref.id with
        | some td =>
          match td.kind with
          | .Enum vs =>
            match vs[vid]? with
            | some dv => dv.discriminant.value == v && mt == integerTyToMini ptrSize dv.discriminant.ty
            | none => false
          | _ => false
        | none => false
      | .TraitConst tr cid, .TraitConst ptr pcid =>
        cid == pcid && checkTraitRefLowersAux krate ptrSize bundle tr ptr fuel'
      | .Adt (some vid) [], .Int v mt =>
        match c.ty with
        | .Adt tref =>
          match getTypeDecl? krate tref.id with
          | some td =>
            match td.kind with
            | .Enum vs =>
              match vs[vid]? with
              | some dv => dv.discriminant.value == v && mt == integerTyToMini ptrSize dv.discriminant.ty
              | none => false
            | _ => false
          | none => false
        | _ => false
      | cKind, .Unsupported _ =>
        match cKind with
        | .Float _ | .Str _ | .ByteStr _ | .RawMemory _ _ | .RefGlobal _ _
        | .VTableRef _ | .Adt none _ | .Adt (some _) (_ :: _) | .Repeat _ _
        | .Call _ _ | .Cast _ | .Opaque _ => true
        | .Discriminant tref vid =>
          match getTypeDecl? krate tref.id with
          | some td =>
            match td.kind with
            | .Enum vs => (vs[vid]?).isNone
            | _ => true
          | none => true
        | .Adt (some vid) [] =>
          match c.ty with
          | .Adt tref =>
            match getTypeDecl? krate tref.id with
            | some td =>
              match td.kind with
              | .Enum vs => (vs[vid]?).isNone
              | _ => true
            | none => true
          | _ => true
        | _ => false
      | _, _ => false
  termination_by structural fuel
end

def checkTyListLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (tys : List MiniRust.LLBC.Ty) (ptys : List PolyTyId) (fuel : Nat) : Bool :=
  all2Bool (checkTyLowersAux krate ptrSize bundle · · fuel) tys ptys

def checkTraitRefListLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (trs : List MiniRust.LLBC.TraitRef) (pids : List TraitRefId) (fuel : Nat) : Bool :=
  all2Bool (checkTraitRefLowersAux krate ptrSize bundle · · fuel) trs pids

def checkConstListLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (cs : List MiniRust.LLBC.ConstExpr) (pcs : List PolyConst) (fuel : Nat) : Bool :=
  all2Bool (checkConstLowersAux krate ptrSize bundle · · fuel) cs pcs

def checkTyLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (ty : MiniRust.LLBC.Ty) (ptyId : PolyTyId) : Bool :=
  checkTyLowersAux krate ptrSize bundle ty ptyId 64

def checkTraitRefLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (tr : MiniRust.LLBC.TraitRef) (trId : TraitRefId) : Bool :=
  checkTraitRefLowersAux krate ptrSize bundle tr trId 64

def checkConstLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (c : MiniRust.LLBC.ConstExpr) (pc : PolyConst) : Bool :=
  checkConstLowersAux krate ptrSize bundle c pc 64

def TyLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (ty : MiniRust.LLBC.Ty) (ptyId : PolyTyId) : Prop :=
  checkTyLowers krate ptrSize bundle ty ptyId = true

def TraitRefLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (tr : MiniRust.LLBC.TraitRef) (trId : TraitRefId) : Prop :=
  checkTraitRefLowers krate ptrSize bundle tr trId = true

def ConstLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (c : MiniRust.LLBC.ConstExpr) (pc : PolyConst) : Prop :=
  checkConstLowers krate ptrSize bundle c pc = true

def checkFnPtrLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (fp : MiniRust.LLBC.FnPtr) (callee : PolyCallee) : Bool :=
  match fp.kind, callee with
  | .Fun fid, .Fun fr =>
    fid == fr.funId &&
    checkTyListLowersAux krate ptrSize bundle fp.generics.types fr.typeArgs 64 &&
    checkConstListLowersAux krate ptrSize bundle fp.generics.constGenerics fr.constArgs 64 &&
    checkTraitRefListLowersAux krate ptrSize bundle fp.generics.traitRefs fr.traitRefs 64
  | .Trait tr mid, .Trait trId pmid tArgs cArgs trArgs selfTy? =>
    mid == pmid &&
    checkTraitRefLowers krate ptrSize bundle tr trId &&
    checkTyListLowersAux krate ptrSize bundle fp.generics.types tArgs 64 &&
    checkConstListLowersAux krate ptrSize bundle fp.generics.constGenerics cArgs 64 &&
    checkTraitRefListLowersAux krate ptrSize bundle fp.generics.traitRefs trArgs 64 &&
    (match tr.traitGenerics.types[0]?, selfTy? with
     | some st, some pst => checkTyLowers krate ptrSize bundle st pst
     | none, none => true
     | _, _ => false)
  | _, _ => false

def FnPtrLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (fp : MiniRust.LLBC.FnPtr) (callee : PolyCallee) : Prop :=
  checkFnPtrLowers krate ptrSize bundle fp callee = true

/-- Validate `Lower.lean:755-778` (`coerceMetadataPtr`) on `inner` → `expected` for `ty`. -/
def checkCoerceMetadataPtr (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (ty : MiniRust.LLBC.Ty) (inner expected : PolyValueExpr) : Bool :=
  match ty with
  | .Ref _ _ _ | .RawPtr _ _ => polyExprEq inner expected
  | .Pattern _ _ =>
    let un := unwrapPatternTy ty
    match expected with
    | .UnOp (.Cast (.Transmute ptrTy)) e =>
      polyExprEq inner e &&
      match un with
      | .Ref _ _ _ | .RawPtr _ _ => checkTyLowers krate ptrSize bundle un ptrTy
      | _ =>
        if isLoweredBoxTy krate un || isNonNullTy krate un then
          checkTyLowers krate ptrSize bundle un ptrTy
        else
          let pt := (derefPointeeTy? krate un).getD un
          match bundle.polyTypes[ptrTy]? with
          | some (.RawPtr p) => checkTyLowers krate ptrSize bundle pt p
          | _ => false
    | _ => false
  | _ =>
    if isLoweredBoxTy krate ty || isNonNullTy krate ty then polyExprEq inner expected
    else match derefPointeeTy? krate ty with
      | some pt =>
        match expected with
        | .UnOp (.Cast (.Transmute ptrTy)) e =>
          polyExprEq inner e &&
          match bundle.polyTypes[ptrTy]? with
          | some (.RawPtr p) => checkTyLowers krate ptrSize bundle pt p
          | _ => false
        | _ => false
      | none => polyExprEq inner expected

mutual
  /-- Fuel-bounded decidable checker relating `MiniRust.LLBC.Place` to `PolyPlaceExpr`,
      without decrementing `fuel` across list siblings (`P0-7`, `P1-4`, `P1-5`). -/
  def checkPlaceLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (p : MiniRust.LLBC.Place) (mp : PolyPlaceExpr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match p.kind, mp with
      | .Local id1, .Local id2 => id1 == id2
      | .Global gid g, .Global did tArgs cArgs =>
        gid == did &&
        checkTyListLowersAux krate ptrSize bundle g.types tArgs 64 &&
        checkConstListLowersAux krate ptrSize bundle g.constGenerics cArgs 64
      | .Projection base elem, _ =>
        let packedSubOk := match base.kind, elem, mp with
          | .Projection innerBase (.Subslice fromOp _ _), .Index idxOp false,
            .Index innerExpr (.BinOp (.Int .Add) fromVal idxVal) =>
            (placePackedMinAlignAny? krate innerBase).isSome &&
            checkPlaceLowersAux krate ptrSize bundle innerBase innerExpr fuel' &&
            checkOperandLowersAux krate ptrSize bundle fromOp fromVal fuel' &&
            checkOperandLowersAux krate ptrSize bundle idxOp idxVal fuel'
          | _, _, _ => false
        if packedSubOk then true
        else match elem, mp with
          | .Deref, .Deref (.Load baseExpr) pt =>
            checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel' &&
            checkTyLowers krate ptrSize bundle p.ty pt
          | .Field none 0, _ =>
            if isNonNullTy krate base.ty then
              checkPlaceLowersAux krate ptrSize bundle base mp fuel'
            else if isLoweredBoxTy krate base.ty || isDynMetadataTy krate base.ty then
              match mp with
              | .Deref (.UnOp (.Cast (.Transmute tgt)) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))) fieldTy =>
                checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel' &&
                checkTyLowers krate ptrSize bundle p.ty fieldTy &&
                (match bundle.polyTypes[tgt]?, bundle.polyTypes[basePtrTy]? with
                 | some (.RawPtr fieldTy2), some (.RawPtr basePt) =>
                   fieldTy == fieldTy2 && checkTyLowers krate ptrSize bundle base.ty basePt
                 | _, _ => false)
              | _ => false
            else
              match mp with
              | .Field baseExpr 0 => checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel'
              | _ => false
          | .Field none 1, _ =>
            if isLoweredBoxTy krate base.ty || isDynMetadataTy krate base.ty then
              match mp with
              | .Deref (.UnOp (.Cast (.Transmute tgt)) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))) fieldTy =>
                checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel' &&
                checkTyLowers krate ptrSize bundle p.ty fieldTy &&
                (match bundle.polyTypes[tgt]?, bundle.polyTypes[basePtrTy]? with
                 | some (.RawPtr fieldTy2), some (.RawPtr basePt) =>
                   fieldTy == fieldTy2 && checkTyLowers krate ptrSize bundle base.ty basePt
                 | _, _ => false)
              | _ => false
            else
              match mp with
              | .Field baseExpr 1 => checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel'
              | _ => false
          | .Field none fid, .Field baseExpr mfid =>
            fid == mfid && checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel'
          | .Field (some vid) fid, .Field (.Downcast baseExpr adtId mvid) mfid =>
            match base.ty with
            | .Adt ref =>
              ref.id == adtId && vid == mvid && fid == mfid &&
              checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel'
            | _ => false
          | .Index off false, .Index baseExpr offVal =>
            checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel' &&
            checkOperandLowersAux krate ptrSize bundle off offVal fuel'
          | .Index off true, .Index baseExpr (.BinOp (.Int .Sub) lenVal offVal) =>
            checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel' &&
            checkOperandLowersAux krate ptrSize bundle off offVal fuel' &&
            (match base.ty, lenVal with
             | .Array _ len, .Constant pc usizeId =>
               isUsizePolyTy ptrSize bundle usizeId && checkConstLowers krate ptrSize bundle len pc
             | .Array _ _, _ => false
             | _, .UnOp .GetMetadata (.AddrOf baseExpr2 basePtrTy) =>
               polyPlaceEq baseExpr2 baseExpr &&
               (match bundle.polyTypes[basePtrTy]? with
                | some (.RawPtr basePt) => checkTyLowers krate ptrSize bundle base.ty basePt
                | _ => false)
             | _, _ => false)
          | .Subslice fromOp toOp fromEnd, _ =>
            match base.ty with
            | .Array elemTy _ | .Slice elemTy =>
              let checkSubsliceBaseAndThin (newThin baseAddr : PolyValueExpr) : Bool :=
                match newThin, baseAddr with
                | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer ba)
                    (.BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId)),
                  .AddrOf baseExpr basePtrTy =>
                  polyExprEq ba baseAddr &&
                  checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel' &&
                  (match bundle.polyTypes[basePtrTy]? with
                   | some (.RawPtr basePt) => checkTyLowers krate ptrSize bundle base.ty basePt
                   | _ => false) &&
                  checkOperandLowersAux krate ptrSize bundle fromOp fromVal fuel' &&
                  checkTyLowers krate ptrSize bundle elemTy elemPolyId
                | _, _ => false
              match p.ty, mp with
              | .Slice _, .Deref (.BinOp (.ConstructWidePointer resPtrTy false)
                  newThin (.BinOp (.Int .Sub) endIdx fromVal2)) resPt =>
                match newThin with
                | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer baseAddr)
                    (.BinOp (.Int .Mul) fromVal (.SizeOf _)) =>
                  checkSubsliceBaseAndThin newThin baseAddr &&
                  polyExprEq fromVal2 fromVal &&
                  checkTyLowers krate ptrSize bundle p.ty resPt &&
                  (match bundle.polyTypes[resPtrTy]? with
                   | some (.RawPtr rp) => rp == resPt
                   | _ => false) &&
                  let lenOk : Bool :=
                    if !fromEnd then checkOperandLowersAux krate ptrSize bundle toOp endIdx fuel'
                    else match endIdx with
                      | .BinOp (.Int .Sub) lenVal toVal =>
                        checkOperandLowersAux krate ptrSize bundle toOp toVal fuel' &&
                        (match base.ty, lenVal with
                         | .Array _ len, .Constant pc usizeId =>
                           isUsizePolyTy ptrSize bundle usizeId &&
                           checkConstLowers krate ptrSize bundle len pc
                         | .Array _ _, _ => false
                         | _, .UnOp .GetMetadata ba2 => polyExprEq ba2 baseAddr
                         | _, _ => false)
                      | _ => false
                  lenOk
                | _ => false
              | .Slice _, _ => false
              | _, .Deref newThin resPt =>
                match newThin with
                | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer baseAddr) _ =>
                  checkSubsliceBaseAndThin newThin baseAddr &&
                  checkTyLowers krate ptrSize bundle p.ty resPt
                | _ => false
              | _, _ => false
            | _ => false
          | .Offset bytes inB,
            .Deref (.BinOp (.PtrOffset minB) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy)) byteVal) resPt =>
            inB == minB &&
            checkPlaceLowersAux krate ptrSize bundle base baseExpr fuel' &&
            (match bundle.polyTypes[basePtrTy]? with
             | some (.RawPtr basePt) => checkTyLowers krate ptrSize bundle base.ty basePt
             | _ => false) &&
            checkOperandLowersAux krate ptrSize bundle bytes byteVal fuel' &&
            checkTyLowers krate ptrSize bundle p.ty resPt
          | _, _ => false
      | _, _ => false
  termination_by structural fuel

  /-- Fuel-bounded decidable checker relating `MiniRust.LLBC.Operand` to `PolyValueExpr`. -/
  def checkOperandLowersAux (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (op : MiniRust.LLBC.Operand) (expr : PolyValueExpr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match op with
      | .Copy p | .Move p =>
        match packedSubsliceInfoAny? krate p with
        | some (base, fromIdx, count) =>
          match expr with
          | .Tuple elems resPt =>
            elems.length == count && checkTyLowers krate ptrSize bundle p.ty resPt &&
            (elems.zipIdx.all fun (e, idx) =>
              match e with
              | .Load (.Index mBase (.Constant (.Int iv usizeInt) usizeId)) =>
                iv == Int.ofNat (fromIdx + idx) &&
                polyIntTypeEq usizeInt (usizeIntTy ptrSize) &&
                isUsizePolyTy ptrSize bundle usizeId &&
                checkPlaceLowersAux krate ptrSize bundle base mBase fuel'
              | _ => false)
          | _ => false
        | none =>
          match p.kind, expr with
          | .Projection base .PtrMetadata, .UnOp (.GetUserMetadata destPolyTy) ptrVal =>
            checkTyLowers krate ptrSize bundle p.ty destPolyTy &&
            match ptrVal with
            | .Load mBase =>
              checkPlaceLowersAux krate ptrSize bundle base mBase fuel' &&
              checkCoerceMetadataPtr krate ptrSize bundle base.ty (.Load mBase) ptrVal
            | .UnOp (.Cast (.Transmute _)) (.Load mBase) =>
              checkPlaceLowersAux krate ptrSize bundle base mBase fuel' &&
              checkCoerceMetadataPtr krate ptrSize bundle base.ty (.Load mBase) ptrVal
            | _ => false
          | _, .Load mp => checkPlaceLowersAux krate ptrSize bundle p mp fuel'
          | _, _ => false
      | .Const c =>
        checkConstOperandLowers krate ptrSize bundle c expr fuel'
  termination_by structural fuel

  /-- Fuel-bounded checker for constant `Operand.Const` expressions. -/
  def checkConstOperandLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (c : MiniRust.LLBC.ConstExpr) (expr : PolyValueExpr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match c.kind, expr with
      | .Char _, .UnOp (.Cast (.Transmute tyId)) (.Constant pc u32Id) =>
        checkConstLowers krate ptrSize bundle c pc &&
        checkTyLowers krate ptrSize bundle c.ty tyId &&
        isU32PolyTy bundle u32Id
      | .FnDef _, .Tuple [] unitId => isUnitPolyTy krate bundle unitId
      | .Repeat val cnt, _ =>
        match cnt.kind, expr with
        | .Integer iv, .Tuple elems tyId =>
          iv.value ≥ 0 && elems.length == iv.value.toNat &&
          checkTyLowers krate ptrSize bundle c.ty tyId &&
          elems.all (fun e => checkConstOperandLowers krate ptrSize bundle val e fuel')
        | _, .Repeat mv mCnt tyId =>
          checkConstOperandLowers krate ptrSize bundle val mv fuel' &&
          checkConstLowers krate ptrSize bundle cnt mCnt &&
          checkTyLowers krate ptrSize bundle c.ty tyId
        | _, _ => false
      | .Adt (some vid) fields, .Variant adtId mvid (.Tuple vals tyId1) tyId2 =>
        match c.ty with
        | .Adt ref =>
          ref.id == adtId && vid == mvid && tyId1 == tyId2 &&
          checkTyLowers krate ptrSize bundle c.ty tyId2 &&
          all2Bool (checkConstOperandLowers krate ptrSize bundle · · fuel') fields vals
        | _ => false
      | .Adt none fields, _ =>
        if isNonNullTy krate c.ty then
          match fields, expr with
          | [f], .UnOp (.Cast (.Transmute tyId)) v =>
            checkTyLowers krate ptrSize bundle c.ty tyId &&
            checkConstOperandLowers krate ptrSize bundle f v fuel'
          | _, _ => false
        else if isLoweredBoxTy krate c.ty || isDynMetadataTy krate c.ty then
          match fields, expr with
          | f :: _, .UnOp (.Cast (.Transmute tyId)) v =>
            checkTyLowers krate ptrSize bundle c.ty tyId &&
            checkConstOperandLowers krate ptrSize bundle f v fuel'
          | _, _ => false
        else
          match expr with
          | .Tuple vals tyId =>
            checkTyLowers krate ptrSize bundle c.ty tyId &&
            all2Bool (checkConstOperandLowers krate ptrSize bundle · · fuel') fields vals
          | _ => false
      | .RawMemory bs rels, .Load (.Global gid [] []) =>
        match bundle.globals.find? (·.id == gid) with
        | some pg =>
          pg.bytes == some bs &&
          pg.relocations == (rels.map fun r =>
            { offset := r.offset, globalId := r.globalId, targetOffset := r.targetOffset }) &&
          checkTyLowers krate ptrSize bundle c.ty pg.ty
        | none => false
      | _, .Constant pc tyId =>
        checkConstLowers krate ptrSize bundle c pc &&
        checkTyLowers krate ptrSize bundle c.ty tyId
      | _, _ => false
  termination_by structural fuel
end

def checkPlaceLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (p : MiniRust.LLBC.Place) (mp : PolyPlaceExpr) : Bool :=
  checkPlaceLowersAux krate ptrSize bundle p mp 64

def checkOperandLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (op : MiniRust.LLBC.Operand) (expr : PolyValueExpr) : Bool :=
  checkOperandLowersAux krate ptrSize bundle op expr 64

def checkOperandListLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    List MiniRust.LLBC.Operand → List PolyValueExpr → Bool
  | [], [] => true
  | o :: os, e :: es =>
    checkOperandLowers krate ptrSize bundle o e && checkOperandListLowers krate ptrSize bundle os es
  | _, _ => false

def PlaceLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (p : MiniRust.LLBC.Place) (mp : PolyPlaceExpr) : Prop :=
  checkPlaceLowers krate ptrSize bundle p mp = true

def OperandLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (op : MiniRust.LLBC.Operand) (expr : PolyValueExpr) : Prop :=
  checkOperandLowers krate ptrSize bundle op expr = true

def checkUnsizeLeafLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (metadata : MiniRust.LLBC.UnsizingMetadata) (srcTy destTy : MiniRust.LLBC.Ty)
    (op : MiniRust.LLBC.Operand) (expr : PolyValueExpr) : Bool :=
  if let .VTableUpcast upcastPath := metadata then
    upcastPath.isEmpty &&
    (match derefPointeeTy? krate srcTy, derefPointeeTy? krate destTy with
     | some sPt, some dPt =>
       match pointeeVTableTraitId? krate sPt, pointeeVTableTraitId? krate dPt with
       | some sTid, some dTid => sTid == dTid
       | _, _ => true
     | _, _ => true) &&
    match expr with
    | .UnOp (.Cast (.Transmute tgt)) mOp =>
      checkTyLowers krate ptrSize bundle destTy tgt &&
      checkOperandLowers krate ptrSize bundle op mOp
    | _ => false
  else
    let checkWide (thin metaVal : PolyValueExpr) (tgt : PolyTyId) : Bool :=
      checkTyLowers krate ptrSize bundle destTy tgt &&
      (match thin with
       | .UnOp .GetThinPointer inner =>
         if !needsRawPtrWrap krate srcTy then checkOperandLowers krate ptrSize bundle op inner
         else match inner with
           | .UnOp (.Cast (.Transmute srcPtrId)) mOp =>
             checkOperandLowers krate ptrSize bundle op mOp &&
             match derefPointeeTy? krate srcTy, bundle.polyTypes[srcPtrId]? with
             | some sPt, some (.RawPtr sp) => checkTyLowers krate ptrSize bundle sPt sp
             | _, _ => false
           | _ => false
       | _ => false) &&
      (match metadata, metaVal with
       | .Length len, .Constant pc usizeId =>
         isUsizePolyTy ptrSize bundle usizeId && checkConstLowers krate ptrSize bundle len pc
       | .VTable tr vtableConst, .Constant (.VTablePtr mgid tid tArgs cArgs trArgs) metaTyId =>
         tr.traitDeclId == tid && isVTablePtrPolyTy bundle tid metaTyId &&
         match (unwrapConstCast vtableConst).kind with
         | .RefGlobal gid g =>
           gid == mgid &&
           checkTyListLowersAux krate ptrSize bundle g.types tArgs 64 &&
           checkConstListLowersAux krate ptrSize bundle g.constGenerics cArgs 64 &&
           checkTraitRefListLowersAux krate ptrSize bundle g.traitRefs trArgs 64
         | _ => false
       | .VTable tr vtableConst, .Constant (.TraitVTablePtr trId tid) metaTyId =>
         tr.traitDeclId == tid && isVTablePtrPolyTy bundle tid metaTyId &&
         match (unwrapConstCast vtableConst).kind with
         | .RefGlobal _ _ => false
         | .VTableRef ptrTr => checkTraitRefLowers krate ptrSize bundle ptrTr trId
         | _ => checkTraitRefLowers krate ptrSize bundle tr trId
       | .UnsizeClause _, .Constant pc usizeId
       | .CoerceUnsizedClause _, .Constant pc usizeId
       | .Unknown, .Constant pc usizeId =>
         match derefPointeeTy? krate srcTy with
         | some (.Array _ len) =>
           isUsizePolyTy ptrSize bundle usizeId && checkConstLowers krate ptrSize bundle len pc
         | _ => false
       | _, _ => false)
    if !needsRawPtrWrap krate destTy then
      match expr with
      | .BinOp (.ConstructWidePointer tgt false) thin metaVal => checkWide thin metaVal tgt
      | _ => false
    else
      match expr with
      | .UnOp (.Cast (.Transmute tgt)) (.BinOp (.ConstructWidePointer dstPtrId false) thin metaVal) =>
        checkWide thin metaVal tgt &&
        match derefPointeeTy? krate destTy, bundle.polyTypes[dstPtrId]? with
        | some dPt, some (.RawPtr dp) => checkTyLowers krate ptrSize bundle dPt dp
        | _, _ => false
      | _ => false

def checkCastLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (ck : MiniRust.LLBC.CastKind) (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
    (expr : PolyValueExpr) : Bool :=
  let srcTy := operandTy op
  match ck with
  | .Scalar (.Integer it) =>
    match expr with
    | .UnOp (.Cast (.IntToInt mit)) intOp =>
      mit == integerTyToMini ptrSize it &&
      match srcTy with
      | .Scalar .Char =>
        match intOp with
        | .UnOp (.Cast (.Transmute u32Id)) mOp =>
          isU32PolyTy bundle u32Id && checkOperandLowers krate ptrSize bundle op mOp
        | _ => false
      | .Scalar .Bool =>
        match intOp with
        | .UnOp (.Cast (.Transmute u8Id)) mOp =>
          isU8PolyTy bundle u8Id && checkOperandLowers krate ptrSize bundle op mOp
        | _ => false
      | _ => checkOperandLowers krate ptrSize bundle op intOp
    | _ => false
  | .Scalar .Char =>
    match expr with
    | .UnOp (.Cast (.Transmute charId)) (.UnOp (.Cast (.IntToInt mit)) mOp) =>
      isCharPolyTy bundle charId && mit == u32IntTy && checkOperandLowers krate ptrSize bundle op mOp
    | _ => false
  | .RawPtr _ =>
    match expr with
    | .UnOp (.Cast (.RawPtrCast srcPtId tgt)) mOp =>
      checkTyLowers krate ptrSize bundle destTy tgt &&
      checkOperandLowers krate ptrSize bundle op mOp &&
      match srcTy with
      | .RawPtr srcPt _ | .Ref srcPt _ _ => checkTyLowers krate ptrSize bundle srcPt srcPtId
      | _ => false
    | .UnOp (.Cast (.Transmute tgt)) mOp =>
      checkTyLowers krate ptrSize bundle destTy tgt &&
      checkOperandLowers krate ptrSize bundle op mOp
    | _ => false
  | .Concretize _ path =>
    path.isEmpty && isLeafPtrTy krate srcTy && isLeafPtrTy krate destTy &&
    match expr with
    | .UnOp (.Cast (.Transmute tgt)) (.UnOp .GetThinPointer inner) =>
      checkTyLowers krate ptrSize bundle destTy tgt &&
      if !needsRawPtrWrap krate srcTy then checkOperandLowers krate ptrSize bundle op inner
      else match inner with
        | .UnOp (.Cast (.Transmute srcPtrId)) mOp =>
          checkOperandLowers krate ptrSize bundle op mOp &&
          match derefPointeeTy? krate srcTy, bundle.polyTypes[srcPtrId]? with
          | some sPt, some (.RawPtr sp) => checkTyLowers krate ptrSize bundle sPt sp
          | _, _ => false
        | _ => false
    | _ => false
  | .Transmute _ | .FnPtr _ | .Other "Subtype" =>
    match expr with
    | .UnOp (.Cast (.Transmute tgt)) mOp =>
      checkTyLowers krate ptrSize bundle destTy tgt &&
      checkOperandLowers krate ptrSize bundle op mOp
    | _ => false
  | .Other "FnDefToFnPtr" =>
    match srcTy, expr with
    | .FnDef fp, .Constant (.FnPtr fid tArgs cArgs trArgs) tgt =>
      checkTyLowers krate ptrSize bundle destTy tgt &&
      checkFnPtrLowers krate ptrSize bundle fp (.Fun { funId := fid, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs })
    | .FnDef fp, .Constant (.TraitFnPtr trId mid tArgs cArgs trArgs selfTy?) tgt =>
      checkTyLowers krate ptrSize bundle destTy tgt &&
      checkFnPtrLowers krate ptrSize bundle fp (.Trait trId mid tArgs cArgs trArgs selfTy?)
    | _, _ => false
  | .Other "FnPtrToUnsafe" => checkOperandLowers krate ptrSize bundle op expr
  | .Unsize _ metadata path =>
    (path.isEmpty || isLeafPtrTy krate destTy) &&
    isLeafPtrTy krate srcTy && isLeafPtrTy krate destTy &&
    checkUnsizeLeafLowers krate ptrSize bundle metadata srcTy destTy op expr
  | _ => false

def checkBinOpKind (isBool : Bool) : MiniRust.LLBC.BinOp → PolyBinOp → Bool
  | .Add .Wrap, .Int .Add => true
  | .Add .UB, .Int .AddUnchecked => true
  | .Sub .Wrap, .Int .Sub => true
  | .Sub .UB, .Int .SubUnchecked => true
  | .Mul .Wrap, .Int .Mul => true
  | .Mul .UB, .Int .MulUnchecked => true
  | .Div .Wrap, .Int .Div | .Div .UB, .Int .Div => true
  | .Rem .Wrap, .Int .Rem | .Rem .UB, .Int .Rem => true
  | .Shl .Wrap, .Int .Shl => true
  | .Shl .UB, .Int .ShlUnchecked => true
  | .Shr .Wrap, .Int .Shr => true
  | .Shr .UB, .Int .ShrUnchecked => true
  | .AddChecked, .IntWithOverflow .Add => true
  | .SubChecked, .IntWithOverflow .Sub => true
  | .MulChecked, .IntWithOverflow .Mul => true
  | .BitAnd, op => if isBool then op == .BoolBitAnd else op == .Int .BitAnd
  | .BitOr, op => if isBool then op == .BoolBitOr else op == .Int .BitOr
  | .BitXor, op => if isBool then op == .BoolXor else op == .Int .BitXor
  | .Eq, .Rel .Eq => true
  | .Ne, .Rel .Ne => true
  | .Lt, .Rel .Lt => true
  | .Le, .Rel .Le => true
  | .Gt, .Rel .Gt => true
  | .Ge, .Rel .Ge => true
  | .Cmp, .Rel .Cmp => true
  | _, _ => false

/-- Structural decidable checker relating `MiniRust.LLBC.Rvalue` (with destination type `destTy`)
    to `PolyValueExpr`. -/
def checkRvalueLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (rval : MiniRust.LLBC.Rvalue) (destTy : MiniRust.LLBC.Ty) (expr : PolyValueExpr) : Bool :=
  match rval with
  | .Use op _ => checkOperandLowers krate ptrSize bundle op expr
  | .Ref place bk =>
    match expr with
    | .AddrOf target ptrTy =>
      let mutbl : Mutability := match bk with
        | .Mut | .TwoPhaseMut | .UniqueImmutable => .Mutable
        | _ => .Immutable
      checkPlaceLowers krate ptrSize bundle place target &&
      match bundle.polyTypes[ptrTy]? with
      | some (.Ref m pt) => m == mutbl && checkTyLowers krate ptrSize bundle place.ty pt
      | _ => false
    | _ => false
  | .RawPtr place _ =>
    match expr with
    | .AddrOf target ptrTy =>
      checkPlaceLowers krate ptrSize bundle place target &&
      match bundle.polyTypes[ptrTy]? with
      | some (.RawPtr pt) => checkTyLowers krate ptrSize bundle place.ty pt
      | _ => false
    | _ => false
  | .Discriminant place =>
    let checkDisc (d : PolyValueExpr) : Bool :=
      match d with
      | .GetDiscriminant mp (some ptId) =>
        checkPlaceLowers krate ptrSize bundle place mp &&
        checkTyLowers krate ptrSize bundle place.ty ptId
      | _ => false
    let un := unwrapPatternTy destTy
    match un with
    | .Scalar (.Integer it) =>
      match destTy with
      | .Pattern _ _ =>
        match expr with
        | .UnOp (.Cast (.Transmute tgt)) (.UnOp (.Cast (.IntToInt mit)) disc) =>
          checkTyLowers krate ptrSize bundle destTy tgt &&
          mit == integerTyToMini ptrSize it && checkDisc disc
        | _ => false
      | _ =>
        match expr with
        | .UnOp (.Cast (.IntToInt mit)) disc =>
          mit == integerTyToMini ptrSize it && checkDisc disc
        | _ => false
    | _ => checkDisc expr
  | .Aggregate kind ops =>
    match kind, expr with
    | .Adt ref (some vid) _, .Variant adtId mvid (.Tuple vals tyId1) tyId2 =>
      ref.id == adtId && vid == mvid && tyId1 == tyId2 &&
      checkTyLowers krate ptrSize bundle destTy tyId2 &&
      checkOperandListLowers krate ptrSize bundle ops vals
    | .Adt _ none (some fid), .Union mfid v tyId =>
      fid == mfid && checkTyLowers krate ptrSize bundle destTy tyId &&
      match ops.head? with
      | some o => checkOperandLowers krate ptrSize bundle o v
      | none => false
    | .Adt ref none none, _ =>
      if isNonNullRef krate ref then
        match ops, expr with
        | [o], .UnOp (.Cast (.Transmute tyId)) v =>
          checkTyLowers krate ptrSize bundle destTy tyId &&
          checkOperandLowers krate ptrSize bundle o v
        | _, _ => false
      else if isLoweredBoxTy krate destTy || isDynMetadataTy krate destTy then
        match ops, expr with
        | o :: _, .UnOp (.Cast (.Transmute tyId)) v =>
          checkTyLowers krate ptrSize bundle destTy tyId &&
          checkOperandLowers krate ptrSize bundle o v
        | _, _ => false
      else
        match expr with
        | .Tuple vals tyId =>
          checkTyLowers krate ptrSize bundle destTy tyId &&
          checkOperandListLowers krate ptrSize bundle ops vals
        | _ => false
    | .Array _ _, .Tuple vals tyId =>
      checkTyLowers krate ptrSize bundle destTy tyId &&
      checkOperandListLowers krate ptrSize bundle ops vals
    | .RawPtr _ _, .BinOp (.ConstructWidePointer tyId true) thin metaVal =>
      checkTyLowers krate ptrSize bundle destTy tyId &&
      match ops with
      | [tOp, mOp] =>
        checkOperandLowers krate ptrSize bundle tOp thin &&
        checkOperandLowers krate ptrSize bundle mOp metaVal
      | _ => false
    | _, _ => false
  | .UnaryOp op operand =>
    match op with
    | .Not =>
      match operandTy operand, expr with
      | .Scalar .Bool, .UnOp .BoolNot mOp => checkOperandLowers krate ptrSize bundle operand mOp
      | _, .UnOp (.Int .BitNot) mOp => checkOperandLowers krate ptrSize bundle operand mOp
      | _, _ => false
    | .Neg .Wrap =>
      match expr with
      | .UnOp (.Int .Neg) mOp => checkOperandLowers krate ptrSize bundle operand mOp
      | _ => false
    | .Neg .UB =>
      match unwrapPatternTy (operandTy operand), expr with
      | .Scalar (.Integer it), .BinOp (.Int .SubUnchecked) (.Constant (.Int 0 mt) ity) mOp =>
        mt == integerTyToMini ptrSize it &&
        bundle.polyTypes[ity]? == some (.Int mt) &&
        checkOperandLowers krate ptrSize bundle operand mOp
      | _, _ => false
    | .Neg .Panic => false
    | .Cast ck => checkCastLowers krate ptrSize bundle ck operand destTy expr
    | .PtrMetadata =>
      match expr with
      | .UnOp (.GetUserMetadata destPolyTy) ptrVal =>
        checkTyLowers krate ptrSize bundle destTy destPolyTy &&
        ((checkOperandLowers krate ptrSize bundle operand ptrVal &&
          checkCoerceMetadataPtr krate ptrSize bundle (operandTy operand) ptrVal ptrVal) ||
         match ptrVal with
         | .UnOp (.Cast (.Transmute _)) mOp =>
           checkOperandLowers krate ptrSize bundle operand mOp &&
           checkCoerceMetadataPtr krate ptrSize bundle (operandTy operand) mOp ptrVal
         | _ => false)
      | _ => false
    | .VTableLookup tref fieldKey =>
      if !(fieldKey == "Drop" || fieldKey.startsWith "Method:") then false
      else
        match getTypeDecl? krate tref.id with
        | none => false
        | some td =>
          match td.vtableFields.find? (·.1 == fieldKey) with
          | none => false
          | some (_, idx) =>
            let checkLookup : PolyValueExpr → Bool
              | .UnOp (.VTableMethodLookup midx) vtExpr =>
                midx == idx &&
                let isAlreadyVtPtr : Bool := match operandTy operand, td.vtableTraitId with
                  | .Ref pt _ _, some vtTid | .RawPtr pt _, some vtTid =>
                    vtablePointeeTraitId? krate pt == some vtTid
                  | _, _ => false
                if isAlreadyVtPtr then
                  checkOperandLowers krate ptrSize bundle operand vtExpr
                else match td.vtableTraitId with
                  | some vtTid =>
                    match vtExpr with
                    | .UnOp (.Cast (.Transmute vtPtrTy)) mOp =>
                      isVTablePtrPolyTy bundle vtTid vtPtrTy &&
                      checkOperandLowers krate ptrSize bundle operand mOp
                    | _ => false
                  | none => checkOperandLowers krate ptrSize bundle operand vtExpr
              | _ => false
            match destTy with
            | .FnPtr _ _ _ _ _ _ _ => checkLookup expr
            | _ =>
              match expr with
              | .UnOp (.Cast (.Transmute tgt)) inner =>
                checkTyLowers krate ptrSize bundle destTy tgt && checkLookup inner
              | _ => false
  | .BinaryOp op lhs rhs =>
    let lty := unwrapPatternTy (operandTy lhs)
    let isBool := match lty with | .Scalar .Bool => true | _ => false
    let isChar := match lty with | .Scalar .Char => true | _ => false
    let checkBin (binExpr : PolyValueExpr) : Bool :=
      match binExpr with
      | .BinOp pop l r =>
        checkBinOpKind isBool op pop &&
        (let checkPatOp (rawOp : MiniRust.LLBC.Operand) (e : PolyValueExpr) : Bool :=
          match operandTy rawOp with
          | .Pattern _ _ =>
            match e with
            | .UnOp (.Cast (.Transmute uty)) mOp =>
              checkTyLowers krate ptrSize bundle (unwrapPatternTy (operandTy rawOp)) uty &&
              checkOperandLowers krate ptrSize bundle rawOp mOp
            | _ => false
          | _ => checkOperandLowers krate ptrSize bundle rawOp e
        if isChar then
          match pop with
          | .Rel _ =>
            match l, r with
            | .UnOp (.Cast (.Transmute u32L)) l0, .UnOp (.Cast (.Transmute u32R)) r0 =>
              isU32PolyTy bundle u32L && isU32PolyTy bundle u32R &&
              checkPatOp lhs l0 && checkPatOp rhs r0
            | _, _ => false
          | _ => false
        else checkPatOp lhs l && checkPatOp rhs r)
      | _ => false
    match op, destTy with
    | .Cmp, .Scalar (.Integer _) => checkBin expr
    | .Cmp, _ =>
      match expr with
      | .UnOp (.Cast (.Transmute ordTy)) binExpr =>
        checkTyLowers krate ptrSize bundle destTy ordTy && checkBin binExpr
      | _ => false
    | _, _ => checkBin expr
  | .NullaryOp nop ty =>
    match nop, expr with
    | .SizeOf, .SizeOf pty => checkTyLowers krate ptrSize bundle ty pty
    | .AlignOf, .AlignOf pty => checkTyLowers krate ptrSize bundle ty pty
    | .UbChecks, .Constant (.Bool b) bid => b == krate.runtimeChecks.ubChecks && isBoolPolyTy bundle bid
    | .OverflowChecks, .Constant (.Bool b) bid =>
      b == krate.runtimeChecks.overflowChecks && isBoolPolyTy bundle bid
    | .ContractChecks, .Constant (.Bool b) bid =>
      b == krate.runtimeChecks.contractChecks && isBoolPolyTy bundle bid
    | _, _ => false
  | .Len place _ sizeOpt =>
    match sizeOpt, expr with
    | some c, .Constant pc usizeId =>
      isUsizePolyTy ptrSize bundle usizeId && checkConstLowers krate ptrSize bundle c pc
    | none, .UnOp .GetMetadata (.AddrOf mp ptrTy) =>
      checkPlaceLowers krate ptrSize bundle place mp &&
      match bundle.polyTypes[ptrTy]? with
      | some (.RawPtr pt) => checkTyLowers krate ptrSize bundle place.ty pt
      | _ => false
    | _, _ => false
  | .Repeat val _ count =>
    match count.kind, expr with
    | .Integer iv, .Tuple elems tyId =>
      iv.value ≥ 0 && elems.length == iv.value.toNat &&
      checkTyLowers krate ptrSize bundle destTy tyId &&
      elems.all (fun e => checkOperandLowers krate ptrSize bundle val e)
    | _, .Repeat mv mCnt tyId =>
      checkOperandLowers krate ptrSize bundle val mv &&
      checkConstLowers krate ptrSize bundle count mCnt &&
      checkTyLowers krate ptrSize bundle destTy tyId
    | _, _ => false
  | .ShallowInitBox op _ =>
    match expr with
    | .UnOp (.Cast (.Transmute tyId)) v =>
      checkTyLowers krate ptrSize bundle destTy tyId &&
      checkOperandLowers krate ptrSize bundle op v
    | _ => false
  | .Unsupported _ => false

def RvalueLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (rval : MiniRust.LLBC.Rvalue) (destTy : MiniRust.LLBC.Ty) (expr : PolyValueExpr) : Prop :=
  checkRvalueLowers krate ptrSize bundle rval destTy expr = true

/-- Inductive lowering relation for `Switch` scrutinees, distinguishing enum discriminant
    switches (`GetDiscriminant mp ptOpt`, including `ptOpt = none` emitted by `Lower.lean:4084`)
    and `Bool`/`Char` transmutes for `AstWP` (`P1-1`). -/
inductive SwitchScrutLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.Operand → PolyValueExpr → Prop where
  | enumDiscriminant (p : MiniRust.LLBC.Place) (isMove : Bool)
      (mPlace : PolyPlaceExpr) (ptOpt : Option PolyTyId) :
      isEnumPlaceTy krate p.ty = true →
      PlaceLowers krate ptrSize bundle p mPlace →
      (∀ ptId, ptOpt = some ptId → TyLowers krate ptrSize bundle p.ty ptId) →
      SwitchScrutLowers krate ptrSize bundle
        (if isMove then .Move p else .Copy p)
        (.GetDiscriminant mPlace ptOpt)
  | boolTransmute (op : MiniRust.LLBC.Operand) (mOp : PolyValueExpr) (u8Id : PolyTyId) :
      operandTy op = .Scalar .Bool →
      OperandLowers krate ptrSize bundle op mOp →
      bundle.polyTypes[u8Id]? = some (.Int astU8IntTy) →
      SwitchScrutLowers krate ptrSize bundle op (.UnOp (.Cast (.Transmute u8Id)) mOp)
  | charTransmute (op : MiniRust.LLBC.Operand) (mOp : PolyValueExpr) (u32Id : PolyTyId) :
      operandTy op = .Scalar .Char →
      OperandLowers krate ptrSize bundle op mOp →
      bundle.polyTypes[u32Id]? = some (.Int u32IntTy) →
      SwitchScrutLowers krate ptrSize bundle op (.UnOp (.Cast (.Transmute u32Id)) mOp)
  | direct (op : MiniRust.LLBC.Operand) (mOp : PolyValueExpr) :
      (∃ it, unwrapPatternTy (operandTy op) = .Scalar (.Integer it)) →
      OperandLowers krate ptrSize bundle op mOp →
      SwitchScrutLowers krate ptrSize bundle op mOp

def checkSwitchScrutLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (scrut : MiniRust.LLBC.Operand) (mScrut : PolyValueExpr) : Bool :=
  let checkIntDirect : Bool :=
    match unwrapPatternTy (operandTy scrut) with
    | .Scalar (.Integer _) => checkOperandLowers krate ptrSize bundle scrut mScrut
    | _ => false
  match scrut, mScrut with
  | .Copy p, .GetDiscriminant mp ptOpt =>
    isEnumPlaceTy krate p.ty &&
    checkPlaceLowers krate ptrSize bundle p mp &&
    (match ptOpt with
     | some ptId => checkTyLowers krate ptrSize bundle p.ty ptId
     | none => true)
  | .Move p, .GetDiscriminant mp ptOpt =>
    isEnumPlaceTy krate p.ty &&
    checkPlaceLowers krate ptrSize bundle p mp &&
    (match ptOpt with
     | some ptId => checkTyLowers krate ptrSize bundle p.ty ptId
     | none => true)
  | _, .UnOp (.Cast (.Transmute id)) mOp =>
    match operandTy scrut with
    | .Scalar .Bool => isU8PolyTy bundle id && checkOperandLowers krate ptrSize bundle scrut mOp
    | .Scalar .Char => isU32PolyTy bundle id && checkOperandLowers krate ptrSize bundle scrut mOp
    | _ => checkIntDirect
  | _, _ => checkIntDirect

theorem checkSwitchScrutLowers_sound {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {scrut : MiniRust.LLBC.Operand} {mScrut : PolyValueExpr}
    (h : checkSwitchScrutLowers krate ptrSize bundle scrut mScrut = true) :
    SwitchScrutLowers krate ptrSize bundle scrut mScrut := by
  have handleIntDirect (op : MiniRust.LLBC.Operand) (e : PolyValueExpr)
      (hi : (match unwrapPatternTy (operandTy op) with
        | .Scalar (.Integer _) => checkOperandLowers krate ptrSize bundle op e
        | _ => false) = true) :
      SwitchScrutLowers krate ptrSize bundle op e := by
    cases huty : unwrapPatternTy (operandTy op) with
    | Scalar s =>
      cases s with
      | Integer it =>
        rw [huty] at hi
        exact .direct op e ⟨it, huty⟩ hi
      | Bool | Char | Float _ => rw [huty] at hi; simp at hi
    | Array _ _ | Slice _ | Adt _ | Ref _ _ _ | RawPtr _ _ | FnDef _ | FnPtr _ _ _ _ _ _ _
    | DynTrait _ _ _ _ | Pattern _ _ | Never | TypeVar _ | TraitType _ _ _
    | PtrMetadata _ | Error _ =>
      rw [huty] at hi; simp at hi
  have handleTransmute (op : MiniRust.LLBC.Operand) (id : PolyTyId) (inner : PolyValueExpr)
      (ht : (match operandTy op with
        | .Scalar .Bool => isU8PolyTy bundle id && checkOperandLowers krate ptrSize bundle op inner
        | .Scalar .Char => isU32PolyTy bundle id && checkOperandLowers krate ptrSize bundle op inner
        | _ => match unwrapPatternTy (operandTy op) with
          | .Scalar (.Integer _) => checkOperandLowers krate ptrSize bundle op (.UnOp (.Cast (.Transmute id)) inner)
          | _ => false) = true) :
      SwitchScrutLowers krate ptrSize bundle op (.UnOp (.Cast (.Transmute id)) inner) := by
    cases hty : operandTy op with
    | Scalar s =>
      cases s with
      | Bool =>
        rw [hty] at ht; simp only [Bool.and_eq_true] at ht
        exact .boolTransmute op inner id hty ht.2 (isU8PolyTy_sound ht.1)
      | Char =>
        rw [hty] at ht; simp only [Bool.and_eq_true] at ht
        exact .charTransmute op inner id hty ht.2 (isU32PolyTy_sound ht.1)
      | Integer _ | Float _ =>
        rw [hty] at ht
        exact handleIntDirect op _ (by rw [hty]; exact ht)
    | Array _ _ | Slice _ | Adt _ | Ref _ _ _ | RawPtr _ _ | FnDef _ | FnPtr _ _ _ _ _ _ _
    | DynTrait _ _ _ _ | Pattern _ _ | Never | TypeVar _ | TraitType _ _ _
    | PtrMetadata _ | Error _ =>
      rw [hty] at ht
      exact handleIntDirect op _ (by rw [hty]; exact ht)
  cases scrut with
  | Copy p =>
    cases mScrut with
    | GetDiscriminant mp ptOpt =>
      cases ptOpt with
      | some ptId =>
        simp only [checkSwitchScrutLowers, Bool.and_eq_true] at h
        refine .enumDiscriminant p false mp (some ptId) h.1.1 h.1.2 ?_
        intro ptId' heq; cases heq; exact h.2
      | none =>
        simp only [checkSwitchScrutLowers, Bool.and_eq_true, Bool.and_true] at h
        refine .enumDiscriminant p false mp none h.1 h.2 ?_
        intro _ heq; cases heq
    | UnOp uop inner =>
      cases uop with
      | Cast ck =>
        cases ck with
        | Transmute id => exact handleTransmute (.Copy p) id inner h
        | IntToInt _ | RawPtrCast _ _ => exact handleIntDirect (.Copy p) _ h
      | _ => exact handleIntDirect (.Copy p) _ h
    | _ => exact handleIntDirect (.Copy p) _ h
  | Move p =>
    cases mScrut with
    | GetDiscriminant mp ptOpt =>
      cases ptOpt with
      | some ptId =>
        simp only [checkSwitchScrutLowers, Bool.and_eq_true] at h
        refine .enumDiscriminant p true mp (some ptId) h.1.1 h.1.2 ?_
        intro ptId' heq; cases heq; exact h.2
      | none =>
        simp only [checkSwitchScrutLowers, Bool.and_eq_true, Bool.and_true] at h
        refine .enumDiscriminant p true mp none h.1 h.2 ?_
        intro _ heq; cases heq
    | UnOp uop inner =>
      cases uop with
      | Cast ck =>
        cases ck with
        | Transmute id => exact handleTransmute (.Move p) id inner h
        | IntToInt _ | RawPtrCast _ _ => exact handleIntDirect (.Move p) _ h
      | _ => exact handleIntDirect (.Move p) _ h
    | _ => exact handleIntDirect (.Move p) _ h
  | Const c =>
    cases mScrut with
    | UnOp uop inner =>
      cases uop with
      | Cast ck =>
        cases ck with
        | Transmute id => exact handleTransmute (.Const c) id inner h
        | IntToInt _ | RawPtrCast _ _ => exact handleIntDirect (.Const c) _ h
      | _ => exact handleIntDirect (.Const c) _ h
    | _ => exact handleIntDirect (.Const c) _ h

/-- Check whether `arg : MiniRust.LLBC.Operand` lowers to `parg : PolyArgumentExpr`. -/
def checkCallArgLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (arg : MiniRust.LLBC.Operand) (parg : PolyArgumentExpr) : Bool :=
  match arg, parg with
  | .Move p, .InPlace mp =>
    match p.kind with
    | .Projection _ .PtrMetadata => false
    | _ =>
      (packedSubsliceInfoAny? krate p).isNone &&
      (placePackedMinAlignAny? krate p).isNone &&
      checkPlaceLowers krate ptrSize bundle p mp
  | .Move p, .ByValue mv =>
    match p.kind with
    | .Projection _ .PtrMetadata => checkOperandLowers krate ptrSize bundle (.Move p) mv
    | _ => (packedSubsliceInfoAny? krate p).isSome && checkOperandLowers krate ptrSize bundle (.Move p) mv
  | .Copy p, .ByValue mv => checkOperandLowers krate ptrSize bundle (.Copy p) mv
  | .Const c, .ByValue mv => checkOperandLowers krate ptrSize bundle (.Const c) mv
  | _, _ => false

def checkCallArgsLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    List MiniRust.LLBC.Operand → List PolyArgumentExpr → Bool
  | [], [] => true
  | a :: as, p :: ps =>
    checkCallArgLowers krate ptrSize bundle a p && checkCallArgsLowers krate ptrSize bundle as ps
  | _, _ => false

def CallArgsLowers (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (args : List MiniRust.LLBC.Operand) (pargs : List PolyArgumentExpr) : Prop :=
  checkCallArgsLowers krate ptrSize bundle args pargs = true

end ExpressionCheckers

end LLBC
