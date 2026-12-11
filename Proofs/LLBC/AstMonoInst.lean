import Proofs.LLBC.Poly.MonoSound

/-!
# Kernel-Decidable `PolyFunction → MiniRust.Function` Translation Validator (`AstMonoInst`)

Pure (Iris-free) decidable translation-validation checker, kernel-checked soundness proof,
and total certificate/table synthesizers connecting `MiniRust.Poly.PolyFunction` to
`MiniRust.Function` via `LLBC.Poly.StandardFunInst` (`MonoSound.lean:3722`).

## Architecture

1. **Section 1 (`LawfulBEq` for MiniRust Syntax)**:
   Kernel-reducible `LawfulBEq` instances for `Relocation`, `Constant`, `IntUnOp`, `IntBinOp`,
   `IntBinOpWithOverflow`, `RelOp`, `IntrinsicLockOp`, `IntrinsicOp`, `BbKind`, `CastOp`,
   `TraitMethodName`, `UnOp`, `BinOp`, `ValueExpr`, `PlaceExpr`, `ArgumentExpr`, `Statement`,
   and `Terminator`.
2. **Section 2 (Certificates)**:
   Compact sparse certificates (`InstHint`, `StmtListCert`, `BlockCert`, `StandardFunInstCert`).
3. **Section 3 (Decidable Checkers & Soundness)**:
   Total, `Std.HashMap`-free, `partial`-free checkers (`checkCalleeInst`, `checkConstInst`,
   `checkPlaceInstCore`, `checkValueInst`, `checkValueListInst`, `checkArgInst`, `checkArgListInst`,
   `checkStmtInst`, `checkStmtListInst`, `checkTermInst`, `checkBlockInst`,
   `checkStandardFunInst`) and soundness theorem `checkStandardFunInst_sound`.
4. **Section 4 (Total Table & Certificate Synthesizers)**:
   `buildMonoTablesForBundleProg` and `buildStandardFunInstCert?`.
5. **Section 5 (Smoke Tests)**:
   Non-trivial `by cbv` kernel tests exercising `checkStandardFunInst_sound`, `checkAstFunInst_sound`,
   loops, switches, calls, `.Drop` (`dropNoop` + `dropCall`), `dyn` vtables, and hint synthesis.
-/

namespace LLBC

open LLBC.Poly MiniRust.Poly Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant Relocation
  IntrinsicLockOp IntrinsicOp PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock
  Function Global VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Section 1: `LawfulBEq` for MiniRust Syntax -/

section MiniRustLawfulBEq

private theorem bool_rec_false_eq_true {x y : Bool} (h : Bool.rec false y x = true) : x = true ∧ y = true := by cases x <;> simp_all
private theorem bool_rec_false_self {x y : Bool} (hx : x = true) (hy : y = true) : Bool.rec false y x = true := by subst hx; subst hy; rfl

instance : LawfulBEq Relocation where
  eq_of_beq {a b} h := by cases a with | mk n1 o1 => cases b with | mk n2 o2 => change Bool.rec false (o1 == o2) (n1 == n2) = true at h; rcases bool_rec_false_eq_true h with ⟨h1, h2⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
  rfl {a} := by cases a with | mk n o => change Bool.rec false (o == o) (n == n) = true; exact bool_rec_false_self (beq_self_eq_true n) (beq_self_eq_true o)

instance : LawfulBEq Constant where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by cases a <;> (rename_i x; change (x == x) = true; exact beq_self_eq_true x)

instance : LawfulBEq IntUnOp := { eq_of_beq := fun {a b} h => (by cases a <;> cases b <;> first | rfl | cases h), rfl := fun {a} => (by cases a <;> rfl) }
instance : LawfulBEq IntBinOp := { eq_of_beq := fun {a b} h => (by cases a <;> cases b <;> first | rfl | cases h), rfl := fun {a} => (by cases a <;> rfl) }
instance : LawfulBEq IntBinOpWithOverflow := { eq_of_beq := fun {a b} h => (by cases a <;> cases b <;> first | rfl | cases h), rfl := fun {a} => (by cases a <;> rfl) }
instance : LawfulBEq RelOp := { eq_of_beq := fun {a b} h => (by cases a <;> cases b <;> first | rfl | cases h), rfl := fun {a} => (by cases a <;> rfl) }
instance : LawfulBEq IntrinsicLockOp := { eq_of_beq := fun {a b} h => (by cases a <;> cases b <;> first | rfl | cases h), rfl := fun {a} => (by cases a <;> rfl) }
instance : LawfulBEq BbKind := { eq_of_beq := fun {a b} h => (by cases a <;> cases b <;> first | rfl | cases h), rfl := fun {a} => (by cases a <;> rfl) }
instance : LawfulBEq IntrinsicOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by cases a <;> first | rfl | (rename_i x; change (x == x) = true; exact beq_self_eq_true x)
instance : LawfulBEq CastOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by cases a <;> (rename_i x; change (x == x) = true; exact beq_self_eq_true x)
instance : LawfulBEq TraitMethodName where
  eq_of_beq {a b} h := by cases a with | mk r1 => cases b with | mk r2 => change (r1 == r2) = true at h; rw [beq_iff_eq.mp h]
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r
instance : LawfulBEq UnOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by cases a <;> first | rfl | (rename_i x; change (x == x) = true; exact beq_self_eq_true x)
instance : LawfulBEq BinOp where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    case PtrOffsetFrom.PtrOffsetFrom => rename_i i1 n1 i2 n2; change Bool.rec false (n1 == n2) (i1 == i2) = true at h; rcases bool_rec_false_eq_true h with ⟨h1, h2⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    all_goals first | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by
    cases a
    case PtrOffsetFrom => rename_i i n; change Bool.rec false (n == n) (i == i) = true; exact bool_rec_false_self (beq_self_eq_true i) (beq_self_eq_true n)
    all_goals (rename_i x; change (x == x) = true; exact beq_self_eq_true x)

mutual
  private theorem valueExpr_eq_of_beq : ∀ {a b : ValueExpr}, ValueExpr.beq a b = true → a = b := by
    intro a b h; cases a <;> cases b <;> simp only [ValueExpr.beq, Bool.and_eq_true, beq_iff_eq] at h
    case Constant.Constant => rw [h.1, h.2]
    case Tuple.Tuple => rw [valueExpr_list_eq_of_beq h.1, h.2]
    case Union.Union | Variant.Variant => rw [h.1.1, valueExpr_eq_of_beq h.1.2, h.2]
    case GetDiscriminant.GetDiscriminant | Load.Load => rw [placeExpr_eq_of_beq h]
    case AddrOf.AddrOf => rw [placeExpr_eq_of_beq h.1, h.2]
    case UnOp.UnOp => rw [h.1, valueExpr_eq_of_beq h.2]
    case BinOp.BinOp => rw [h.1.1, valueExpr_eq_of_beq h.1.2, valueExpr_eq_of_beq h.2]
    all_goals cases h
  private theorem placeExpr_eq_of_beq : ∀ {a b : PlaceExpr}, PlaceExpr.beq a b = true → a = b := by
    intro a b h; cases a <;> cases b <;> simp only [PlaceExpr.beq, Bool.and_eq_true, beq_iff_eq] at h
    case Local.Local => rw [h]
    case Deref.Deref => rw [valueExpr_eq_of_beq h.1, h.2]
    case Field.Field | Downcast.Downcast => rw [placeExpr_eq_of_beq h.1, h.2]
    case Index.Index => rw [placeExpr_eq_of_beq h.1, valueExpr_eq_of_beq h.2]
    all_goals cases h
  private theorem valueExpr_list_eq_of_beq : ∀ {xs ys : List ValueExpr}, ValueExpr.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | _ :: _, _ :: _, h => by simp only [ValueExpr.beqList, Bool.and_eq_true] at h; rw [valueExpr_eq_of_beq h.1, valueExpr_list_eq_of_beq h.2]
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  private theorem valueExpr_beq_rfl : ∀ (a : ValueExpr), ValueExpr.beq a a = true
    | .Constant _ _ => by simp [ValueExpr.beq]
    | .Tuple es _ => by simp [ValueExpr.beq, valueExpr_list_beq_rfl es]
    | .Union _ e _ | .Variant _ e _ | .UnOp _ e => by simp [ValueExpr.beq, valueExpr_beq_rfl e]
    | .GetDiscriminant p | .Load p | .AddrOf p _ => by simp [ValueExpr.beq, placeExpr_beq_rfl p]
    | .BinOp _ l r => by simp [ValueExpr.beq, valueExpr_beq_rfl l, valueExpr_beq_rfl r]
  private theorem placeExpr_beq_rfl : ∀ (a : PlaceExpr), PlaceExpr.beq a a = true
    | .Local _ => by simp [PlaceExpr.beq]
    | .Deref e _ => by simp [PlaceExpr.beq, valueExpr_beq_rfl e]
    | .Field r _ | .Downcast r _ => by simp [PlaceExpr.beq, placeExpr_beq_rfl r]
    | .Index r i => by simp [PlaceExpr.beq, placeExpr_beq_rfl r, valueExpr_beq_rfl i]
  private theorem valueExpr_list_beq_rfl : ∀ (xs : List ValueExpr), ValueExpr.beqList xs xs = true
    | [] => rfl
    | x :: xs => by simp [ValueExpr.beqList, valueExpr_beq_rfl x, valueExpr_list_beq_rfl xs]
end

instance : LawfulBEq ValueExpr where eq_of_beq h := valueExpr_eq_of_beq h; rfl := valueExpr_beq_rfl _
instance : LawfulBEq PlaceExpr where eq_of_beq h := placeExpr_eq_of_beq h; rfl := placeExpr_beq_rfl _
instance : LawfulBEq ArgumentExpr where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by cases a <;> (rename_i x; change (x == x) = true; exact beq_self_eq_true x)

instance : LawfulBEq Statement where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    case Assign.Assign | SetDiscriminant.SetDiscriminant | Validate.Validate =>
      rename_i a1 b1 a2 b2; change Bool.rec false (b1 == b2) (a1 == a2) = true at h; rcases bool_rec_false_eq_true h with ⟨h1, h2⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    all_goals first | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by
    cases a
    case Assign | SetDiscriminant | Validate => rename_i x y; change Bool.rec false (y == y) (x == x) = true; exact bool_rec_false_self (beq_self_eq_true x) (beq_self_eq_true y)
    all_goals (rename_i x; change (x == x) = true; exact beq_self_eq_true x)

instance : LawfulBEq Terminator where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    case Goto.Goto | StopUnwind.StopUnwind => rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h]
    case Unreachable.Unreachable | Return.Return | ResumeUnwind.ResumeUnwind => rfl
    case StartUnwind.StartUnwind => rename_i a1 b1 a2 b2; change Bool.rec false (b1 == b2) (a1 == a2) = true at h; rcases bool_rec_false_eq_true h with ⟨h1, h2⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    case Switch.Switch => rename_i a1 b1 c1 a2 b2 c2; change Bool.rec false (Bool.rec false (c1 == c2) (b1 == b2)) (a1 == a2) = true at h; rcases bool_rec_false_eq_true h with ⟨h1, h23⟩; rcases bool_rec_false_eq_true h23 with ⟨h2, h3⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3]
    case Intrinsic.Intrinsic => rename_i a1 b1 c1 d1 a2 b2 c2 d2; change Bool.rec false (Bool.rec false (Bool.rec false (d1 == d2) (c1 == c2)) (b1 == b2)) (a1 == a2) = true at h; rcases bool_rec_false_eq_true h with ⟨h1, h234⟩; rcases bool_rec_false_eq_true h234 with ⟨h2, h34⟩; rcases bool_rec_false_eq_true h34 with ⟨h3, h4⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4]
    case Call.Call => rename_i a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2; change Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (f1 == f2) (e1 == e2)) (d1 == d2)) (c1 == c2)) (b1 == b2)) (a1 == a2) = true at h; rcases bool_rec_false_eq_true h with ⟨h1, h23456⟩; rcases bool_rec_false_eq_true h23456 with ⟨h2, h3456⟩; rcases bool_rec_false_eq_true h3456 with ⟨h3, h456⟩; rcases bool_rec_false_eq_true h456 with ⟨h4, h56⟩; rcases bool_rec_false_eq_true h56 with ⟨h5, h6⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4, beq_iff_eq.mp h5, beq_iff_eq.mp h6]
    all_goals cases h
  rfl {a} := by
    cases a
    case Goto | StopUnwind => rename_i x; change (x == x) = true; exact beq_self_eq_true x
    case Unreachable | Return | ResumeUnwind => rfl
    case StartUnwind => rename_i x y; change Bool.rec false (y == y) (x == x) = true; exact bool_rec_false_self (beq_self_eq_true x) (beq_self_eq_true y)
    case Switch => rename_i x y z; change Bool.rec false (Bool.rec false (z == z) (y == y)) (x == x) = true; exact bool_rec_false_self (beq_self_eq_true x) (bool_rec_false_self (beq_self_eq_true y) (beq_self_eq_true z))
    case Intrinsic => rename_i w x y z; change Bool.rec false (Bool.rec false (Bool.rec false (z == z) (y == y)) (x == x)) (w == w) = true; exact bool_rec_false_self (beq_self_eq_true w) (bool_rec_false_self (beq_self_eq_true x) (bool_rec_false_self (beq_self_eq_true y) (beq_self_eq_true z)))
    case Call => rename_i u v w x y z; change Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (z == z) (y == y)) (x == x)) (w == w)) (v == v)) (u == u) = true; exact bool_rec_false_self (beq_self_eq_true u) (bool_rec_false_self (beq_self_eq_true v) (bool_rec_false_self (beq_self_eq_true w) (bool_rec_false_self (beq_self_eq_true x) (bool_rec_false_self (beq_self_eq_true y) (beq_self_eq_true z)))))

end MiniRustLawfulBEq

/-! ## Section 2: Sparse Translation-Validation Certificates -/

section Certificates

/-- Hints needed only for existential witnesses not determined by the output MiniRust AST
    (zero-length `[val; 0]` repeat element expressions and `getDiscriminantNonEnum` places). -/
inductive InstHint where
  | val (v : ValueExpr)
  | place (p : PlaceExpr)
  deriving Repr, Inhabited

/-- Certificate controlling `StmtListInst` disambiguation on `.Validate (.Local lid) false`. -/
inductive StmtListCert where
  | auto
  | explicit (skipMask : List Bool)
  deriving Repr, Inhabited, DecidableEq

/-- Per-block certificate for `BlockInst`. Empty `{}` suffices for standard blocks. -/
structure BlockCert where
  stmtList : StmtListCert := .auto
  hints : List InstHint := []
  deriving Repr, Inhabited

/-- Sparse certificate for `StandardFunInst`. Unlisted block IDs default to `{}`. -/
structure StandardFunInstCert where
  blocks : List (Nat × BlockCert) := []
  deriving Repr, Inhabited

def StandardFunInstCert.blockCert (cert : StandardFunInstCert) (bid : Nat) : BlockCert :=
  match cert.blocks.find? (fun p => p.1 == bid) with
  | some (_, bc) => bc
  | none => {}

end Certificates

/-! ## Section 3: Total Kernel-Decidable Checkers & Soundness Proofs -/

section Checkers

private theorem except_beq_ok {α : Type} [BEq α] [LawfulBEq α] {x : Except String α} {a : α}
    (h : (x == .ok a) = true) : x = .ok a := by
  cases x with
  | error _ => simp [BEq.beq] at h
  | ok y => change (y == a) = true at h; rw [beq_iff_eq.mp h]

/-- Total kernel-reducible alias for `MiniRust.Poly.dropCalleeNeedsDrop?` (`[P2-A1]`). -/
abbrev dropCalleeNeedsDropTotal? := @MiniRust.Poly.dropCalleeNeedsDrop?

def dropNeedsStage? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (ty : PolyTyId) (packAlign? : Option Nat) : Except String Bool :=
  match packAlign? with
  | none => .ok false
  | some packN => do
    let r ← resolvePoly? T bundle env ty true
    match r.pointee.layout with | .Sized _ al => .ok (al.bytes.toNat > packN) | _ => .error "out-of-scope: packed-unsized-drop"

def dropUnwindBbKind (pf : PolyFunction) (blkKind : BbKind) (u : Nat) : BbKind :=
  match pf.blocks.find? (·.1 == u) with
  | some (_, ublk) => ublk.kind
  | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate

/-- Check `CalleeInst T bundle prog tbl env callee resFn?`. -/
def checkCalleeInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (callee : PolyCallee) (resFn? : Option FnName) : Bool :=
  match resolveCalleeFull? T bundle env callee, resFn? with
  | .ok .noopDestruct, none => true
  | .ok (.mono key), some fnName =>
    (tbl.fnOfKey key == some fnName) && (prog.functions.get fnName).isSome
  | .ok (.staticGlobalGetter gid gTy), some fnName =>
    (tbl.staticGetter gid gTy == some fnName) &&
    (tbl.globalOfId gid == some ⟨mkName gid⟩) &&
    (prog.functions.get fnName).isSome
  | _, _ => false

theorem checkCalleeInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {callee : PolyCallee} {resFn? : Option FnName}
    (h : checkCalleeInst T bundle prog tbl env callee resFn? = true) :
    CalleeInst T bundle prog tbl env callee resFn? := by
  unfold checkCalleeInst at h
  cases hres : resolveCalleeFull? T bundle env callee with
  | error _ => simp [hres] at h
  | ok rc =>
    rw [hres] at h
    cases rc <;> cases resFn? <;> simp at h
    case noopDestruct.none => exact CalleeInst.noopDestruct callee hres
    case mono.some key fnName =>
      obtain ⟨fn, hprog⟩ := Option.isSome_iff_exists.mp h.2
      exact CalleeInst.mono callee key fnName fn hres h.1 hprog
    case staticGlobalGetter.some gid gTy fnName =>
      obtain ⟨fn, hprog⟩ := Option.isSome_iff_exists.mp h.2
      exact CalleeInst.staticGlobalGetter callee gid gTy fnName fn ⟨mkName gid⟩ hres h.1.1 h.1.2 rfl hprog

private def patternedInnerIntTy (baseTy : Ty) : IntType :=
  match baseTy with
  | .Int it' => it'
  | _ => { signed := .Unsigned, size := Specr.Size.fromBytesConst 4 }

private def isPatternedPrim : Ty → Bool
  | .PatternedPrim _ _ => true
  | _ => false

private theorem isPatternedPrim_false_iff {ty : Ty} :
    isPatternedPrim ty = false ↔ ∀ t p, ty ≠ .PatternedPrim t p := by
  cases ty <;> simp [isPatternedPrim]

private def isEnumTy : Ty → Bool
  | .Enum _ _ _ _ _ => true
  | _ => false

private theorem isEnumTy_false_iff {ty : Ty} :
    isEnumTy ty = false ↔ ∀ variants dt d sz al, ty ≠ .Enum variants dt d sz al := by
  cases ty <;> simp [isEnumTy]

private def isEnumOrEmptyTuple : Ty → Bool
  | .Enum _ _ _ _ _ => true
  | .Tuple [] _ _ => true
  | _ => false

private theorem isEnumOrEmptyTuple_false_iff {ty : Ty} :
    isEnumOrEmptyTuple ty = false ↔
      (∀ variants dt d sz al, ty ≠ .Enum variants dt d sz al) ∧
      (∀ hl ut, ty ≠ .Tuple [] hl ut) := by
  cases ty with
  | Tuple fs _ _ => cases fs <;> simp [isEnumOrEmptyTuple]
  | Enum => simp [isEnumOrEmptyTuple]
  | _ => simp [isEnumOrEmptyTuple]

private def isPolyIntOrVar : PolyConst → Bool
  | .Int _ _ => true
  | .Var _ _ => true
  | _ => false

private theorem isPolyIntOrVar_false_iff {c : PolyConst} :
    isPolyIntOrVar c = false ↔ (∀ v it, c ≠ .Int v it) ∧ (∀ d vid, c ≠ .Var d vid) := by
  cases c <;> simp [isPolyIntOrVar]

private def asRawNoneGlobalPtr? : ValueExpr → Option (GlobalName × Size)
  | .Constant (.GlobalPointer ⟨gName, off⟩) (.Ptr (.Raw .None)) => some (gName, off)
  | _ => none

private theorem asRawNoneGlobalPtr?_some {v : ValueExpr} {gName : GlobalName} {off : Size}
    (h : asRawNoneGlobalPtr? v = some (gName, off)) :
    v = .Constant (.GlobalPointer ⟨gName, off⟩) (.Ptr (.Raw .None)) := by
  cases v with
  | Constant k pt => cases k with
    | GlobalPointer gp => cases gp; cases pt with
      | Ptr pty => cases pty with | Raw mk => cases mk <;> simp_all [asRawNoneGlobalPtr?] | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

private def asFnPtrConst? : ValueExpr → Option FnName
  | .Constant (.FnPointer fnName) (.Ptr .FnPtr) => some fnName
  | _ => none

private theorem asFnPtrConst?_some {v : ValueExpr} {fnName : FnName}
    (h : asFnPtrConst? v = some fnName) :
    v = .Constant (.FnPointer fnName) (.Ptr .FnPtr) := by
  cases v with
  | Constant k pt => cases k with
    | FnPointer _ => cases pt with | Ptr pty => cases pty <;> simp_all [asFnPtrConst?] | _ => cases h
    | _ => cases h
  | _ => cases h

private def checkConstTraitConst (T : Type) [Target T] (bundle : PolyBundle)
    (tbl : MonoTables) (env : MonoEnv) (trId : TraitRefId) (cid : Nat)
    (ty : Ty) (mv : ValueExpr) : Bool :=
  match mv with
  | .Constant (.Bool b') .Bool =>
    if ty != .Bool then false else
    match resolveTraitRef? T bundle env trId with
    | .ok (.Impl implId implTys _ _) =>
      match findTraitImpl? bundle implId with
      | .ok timpl =>
        match timpl.consts.find? (fun p => p.1 == cid) with
        | some gref =>
          match bundle.globals.find? (·.id == gref.2.declId) with
          | some g =>
            (g.bytes == none) && !g.isLocal && g.isStdSizedTypeProp &&
            match evalSizedTypePropInt? T g.name implTys .Bool with
            | some n => b' == (n != 0)
            | none => false
          | none => false
        | none => false
      | .error _ => false
    | _ => false
  | .Constant (.Int n') ty' =>
    if ty == .Bool then false else if ty' != ty then false else
    match resolveTraitRef? T bundle env trId with
    | .ok (.Impl implId implTys _ _) =>
      match findTraitImpl? bundle implId with
      | .ok timpl =>
        match timpl.consts.find? (fun p => p.1 == cid) with
        | some gref =>
          match bundle.globals.find? (·.id == gref.2.declId) with
          | some g =>
            (g.bytes == none) && !g.isLocal && g.isStdSizedTypeProp &&
            evalSizedTypePropInt? T g.name implTys ty == some n'
          | none => false
        | none => false
      | .error _ => false
    | _ => false
  | .Load (.Deref ptr ty') =>
    match asRawNoneGlobalPtr? ptr with
    | none => false
    | some (gName, off) =>
      if ty' != ty then false else if off != Size.ZERO then false else if ty.metaKind != .None then false else
      match resolveTraitRef? T bundle env trId with
      | .ok (.Impl implId _ _ _) =>
        match findTraitImpl? bundle implId with
        | .ok timpl =>
          match timpl.consts.find? (fun p => p.1 == cid) with
          | some gref =>
            match bundle.globals.find? (·.id == gref.2.declId) with
            | some g =>
              g.bytes.isSome && gName == ⟨mkName gref.2.declId⟩ &&
              tbl.globalOfId gref.2.declId == some gName
            | none => false
          | none => false
        | .error _ => false
      | _ => false
  | _ => false

/-- Check `ConstInst T bundle prog tbl env c ty mv`. -/
def checkConstInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (c : PolyConst) (ty : Ty) (mv : ValueExpr) : Bool :=
  match c with
  | .Bool b =>
    match mv with
    | .Constant (.Bool b') .Bool => b == b'
    | _ => false
  | .Int v _ =>
    match mv with
    | .Constant (.Int v') ty' => !isPatternedPrim ty && v == v' && ty' == ty
    | .UnOp (.Cast (.Transmute (.PatternedPrim baseTy' pat')))
        (.Constant (.Int v') (.Int innerTy')) =>
      match ty with
      | .PatternedPrim baseTy pat =>
        baseTy' == baseTy && pat' == pat && v' == v && innerTy' == patternedInnerIntTy baseTy
      | _ => false
    | _ => false
  | .Var 0 vid =>
    match mv with
    | .Constant (.Bool b') .Bool =>
      match ty, env.constArgs[vid]? with
      | .Bool, some n => b' == (n != 0)
      | _, _ => false
    | .Constant (.Int n') ty' =>
      !isPatternedPrim ty && (ty != .Bool) && ty' == ty && env.constArgs[vid]? == some n'
    | .UnOp (.Cast (.Transmute (.PatternedPrim baseTy' pat')))
        (.Constant (.Int n') (.Int innerTy')) =>
      match ty, env.constArgs[vid]? with
      | .PatternedPrim baseTy pat, some n =>
        baseTy' == baseTy && pat' == pat && n' == n && innerTy' == patternedInnerIntTy baseTy
      | _, _ => false
    | _ => false
  | .SizeOf pty =>
    match mv with
    | .Constant (.Int sz') ty' => ty' == ty && resolveConstInt? T bundle env (.SizeOf pty) == .ok sz'
    | _ => false
  | .AlignOf pty =>
    match mv with
    | .Constant (.Int al') ty' => ty' == ty && resolveConstInt? T bundle env (.AlignOf pty) == .ok al'
    | _ => false
  | .OffsetOf adtTy vIdx? fIdx =>
    match mv with
    | .Constant (.Int off') ty' =>
      ty' == ty && resolveConstInt? T bundle env (.OffsetOf adtTy vIdx? fIdx) == .ok off'
    | _ => false
  | .FnPtr funId tArgs cArgs trArgs =>
    match mv with
    | .Constant (.FnPointer fnName) ty' =>
      ty' == ty &&
      checkCalleeInst T bundle prog tbl env
        (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName)
    | _ => false
  | .TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    match mv with
    | .Constant (.FnPointer fnName) ty' =>
      ty' == ty &&
      checkCalleeInst T bundle prog tbl env (.Trait tr mid tArgs cArgs trArgs selfTy?) (some fnName)
    | _ => false
  | .PtrNoProvenance addr =>
    match mv with
    | .Constant (.PointerWithoutProvenance addr') ty' => addr' == addr && ty' == ty
    | _ => false
  | .GlobalRef declId _ _ =>
    match mv with
    | .Load (.Deref ptr ty') =>
      match asRawNoneGlobalPtr? ptr with
      | some (gName, off) =>
        ty' == ty && off == Size.ZERO && ty.metaKind == .None &&
        gName == ⟨mkName declId⟩ && tbl.globalOfId declId == some gName
      | none => false
    | _ => false
  | .VTablePtr globalId _ tArgs cArgs trArgs =>
    match mv with
    | .Constant (.VTablePointer vtName) ty' =>
      if ty' != ty then false else
      match tArgs.mapM (resolvePoly? T bundle env · true),
            cArgs.mapM (resolveConstInt? T bundle env),
            resolveTraitRefsWithParents? T bundle env trArgs with
      | .ok rTys, .ok mConsts, .ok (rTrs, rTrParents) =>
        let vtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs, traitArgParents := rTrParents }
        tbl.vtOfKey { globalId, env := vtEnv } == some vtName && (prog.vtables.get vtName).isSome
      | _, _, _ => false
    | _ => false
  | .TraitVTablePtr trId _ =>
    match mv with
    | .Constant (.VTablePointer vtName) ty' =>
      if ty' != ty then false else
      match resolveTraitRef? T bundle env trId with
      | .ok (.Impl implId tyArgs constArgs traitArgs) =>
        let vtEnv : MonoEnv := { tyArgs, constArgs, traitArgs }
        match findTraitImpl? bundle implId with
        | .ok timpl =>
          match timpl.vtableGlobalId with
          | some vtGid =>
            tbl.vtOfKey { globalId := vtGid, env := vtEnv } == some vtName &&
            (prog.vtables.get vtName).isSome
          | none =>
            tbl.synthVtOf implId vtEnv == some vtName && (prog.vtables.get vtName).isSome
        | .error _ => false
      | _ => false
    | _ => false
  | .TraitConst trId cid => checkConstTraitConst T bundle tbl env trId cid ty mv
  | _ => false

private theorem checkConstTraitConst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {trId : TraitRefId} {cid : Nat} {ty : Ty} {mv : ValueExpr}
    (h : checkConstTraitConst T bundle tbl env trId cid ty mv = true) :
    ConstInst T bundle prog tbl env (.TraitConst trId cid) ty mv := by
  cases mv with
  | Constant k ty' =>
    cases k with
    | Bool b' =>
      cases ty' with
      | Bool =>
        simp only [checkConstTraitConst] at h
        by_cases hty : ty = .Bool
        · subst hty; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          cases htr : resolveTraitRef? T bundle env trId with
          | error _ => simp [htr] at h
          | ok tr =>
            cases tr with
            | Impl implId implTys implConsts implTrs =>
              simp only [htr] at h
              cases hti : findTraitImpl? bundle implId with
              | error _ => simp [hti] at h
              | ok timpl =>
                simp only [hti] at h
                cases htc : timpl.consts.find? (fun p => p.1 == cid) with
                | none => simp [htc] at h
                | some gref =>
                  simp only [htc] at h
                  cases hgl : bundle.globals.find? (·.id == gref.2.declId) with
                  | none => simp [hgl] at h
                  | some g =>
                    simp only [hgl, Bool.and_eq_true, Bool.not_eq_true'] at h
                    cases hev : evalSizedTypePropInt? T g.name implTys .Bool with
                    | none => simp [hev] at h
                    | some n =>
                      simp only [hev, beq_iff_eq] at h
                      rcases h with ⟨⟨⟨hb, hloc⟩, hprop⟩, rfl⟩
                      exact ConstInst.traitConstEvalBool trId cid n
                        ⟨implId, implTys, implConsts, implTrs, timpl, gref, g,
                          htr, hti, htc, hgl, hb, hloc, hprop, hev⟩
            | _ => simp [htr] at h
        · simp [bne_iff_ne.mpr hty] at h
      | _ => simp [checkConstTraitConst] at h
    | Int n' =>
      simp only [checkConstTraitConst] at h
      by_cases hBool : ty = .Bool
      · subst hBool; simp at h
      · have hb1 : (ty == Ty.Bool) = false := beq_false_of_ne hBool
        by_cases hty : ty' = ty
        · subst hty; simp only [hb1, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at h
          cases htr : resolveTraitRef? T bundle env trId with
          | error _ => simp [htr] at h
          | ok tr => cases tr with
            | Impl implId implTys implConsts implTrs =>
              simp only [htr] at h
              cases hti : findTraitImpl? bundle implId with
              | error _ => simp [hti] at h
              | ok timpl =>
                simp only [hti] at h
                cases htc : timpl.consts.find? (fun p => p.1 == cid) with
                | none => simp [htc] at h
                | some gref =>
                  simp only [htc] at h
                  cases hgl : bundle.globals.find? (·.id == gref.2.declId) with
                  | none => simp [hgl] at h
                  | some g =>
                    simp only [hgl, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h; rcases h with ⟨⟨⟨hb, hloc⟩, hprop⟩, hev⟩
                    exact ConstInst.traitConstEvalNonBool trId cid _ n' hBool ⟨implId, implTys, implConsts, implTrs, timpl, gref, g, htr, hti, htc, hgl, hb, hloc, hprop, hev⟩
            | _ => simp [htr] at h
        · simp [hb1, bne_iff_ne.mpr hty] at h
    | _ => simp [checkConstTraitConst] at h
  | Load pl =>
    cases pl with
    | Deref ptr ty' =>
      dsimp only [checkConstTraitConst] at h
      cases hgp : asRawNoneGlobalPtr? ptr with
      | none => simp [hgp] at h
      | some gp =>
        rcases gp with ⟨gName, off⟩; simp only [hgp] at h; rcases asRawNoneGlobalPtr?_some hgp with rfl
        by_cases hty : ty' = ty
        · subst hty
          by_cases hoff : off = Size.ZERO
          · subst hoff
            by_cases hmk : ty'.metaKind = .None
            · have hb1 : (ty'.metaKind != PointerMetaKind.None) = false := by simp [hmk]
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hb1] at h
              cases htr : resolveTraitRef? T bundle env trId with
              | error _ => simp [htr] at h
              | ok tr => cases tr with
                | Impl implId implTys implConsts implTrs =>
                  simp only [htr] at h
                  cases hti : findTraitImpl? bundle implId with
                  | error _ => simp [hti] at h
                  | ok timpl =>
                    simp only [hti] at h
                    cases htc : timpl.consts.find? (fun p => p.1 == cid) with
                    | none => simp [htc] at h
                    | some gref =>
                      simp only [htc] at h
                      cases hgl : bundle.globals.find? (·.id == gref.2.declId) with
                      | none => simp [hgl] at h
                      | some g =>
                        simp only [hgl, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hisSome, rfl⟩, hglob⟩
                        exact ConstInst.traitConstGlobal trId cid _ gref.2.declId ⟨mkName gref.2.declId⟩
                          ⟨implId, implTys, implConsts, implTrs, timpl, gref, g, htr, hti, htc, hgl, hisSome, rfl⟩ hmk hglob rfl
                | _ => simp [htr] at h
            · simp [bne_iff_ne.mpr hmk] at h
          · simp [bne_iff_ne.mpr hoff] at h
        · simp [bne_iff_ne.mpr hty] at h
    | _ => simp [checkConstTraitConst] at h
  | _ => simp [checkConstTraitConst] at h

private theorem checkConstInst_int_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {v : Int} {it : IntType} {ty : Ty} {mv : ValueExpr}
    (h : checkConstInst T bundle prog tbl env (.Int v it) ty mv = true) :
    ConstInst T bundle prog tbl env (.Int v it) ty mv := by
  dsimp only [checkConstInst] at h
  cases mv with
  | Constant k ty' =>
    cases k with
    | Int v' => simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h; rcases h with ⟨⟨hpat, rfl⟩, rfl⟩; exact ConstInst.intPlain v it _ (isPatternedPrim_false_iff.mp hpat)
    | _ => cases h
  | UnOp uo opnd =>
    cases uo with
    | Cast co => cases co with
      | Transmute pt => cases pt with
        | PatternedPrim baseTy' pat' => cases opnd with
          | Constant k itTy => cases k with
            | Int v' => cases itTy with
              | Int innerTy' => cases ty with
                | PatternedPrim baseTy pat =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                  exact ConstInst.intPatterned _ it _ _ (patternedInnerIntTy _) rfl
                | _ => cases h
              | _ => cases h
            | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem checkConstInst_var_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {d vid : Nat} {ty : Ty} {mv : ValueExpr}
    (h : checkConstInst T bundle prog tbl env (.Var d vid) ty mv = true) :
    ConstInst T bundle prog tbl env (.Var d vid) ty mv := by
  cases d with
  | succ _ => dsimp only [checkConstInst] at h; cases h
  | zero =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k t =>
      cases k with
      | Bool b' =>
        cases t with
        | Bool =>
          cases ty with
          | Bool => (cases hca : env.constArgs[vid]? with | none => simp [hca] at h | some n => simp only [hca, beq_iff_eq] at h; subst h; exact ConstInst.varBool vid n hca)
          | _ => cases h
        | _ => cases h
      | Int n' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at h; rcases h with ⟨⟨⟨hpat, hne⟩, rfl⟩, hca⟩
        exact ConstInst.varNonBool vid n' _ hne (isPatternedPrim_false_iff.mp hpat) hca
      | _ => cases h
    | UnOp uo opnd =>
      cases uo with
      | Cast co => cases co with
        | Transmute pt => cases pt with
          | PatternedPrim baseTy' pat' => cases opnd with
            | Constant k itTy => cases k with
              | Int n' => cases itTy with
                | Int innerTy' => cases ty with
                  | PatternedPrim baseTy pat =>
                    cases hca : env.constArgs[vid]? with
                    | none => simp [hca] at h
                    | some n => simp only [hca, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ConstInst.varPatterned vid _ _ _ (patternedInnerIntTy _) rfl hca
                  | _ => cases h
                | _ => cases h
              | _ => cases h
            | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h

theorem checkConstInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} :
    ∀ {c : PolyConst} {ty : Ty} {mv : ValueExpr},
      checkConstInst T bundle prog tbl env c ty mv = true →
      ConstInst T bundle prog tbl env c ty mv := by
  intro c ty mv h
  cases c with
  | Bool b => dsimp only [checkConstInst] at h; cases mv with | Constant k t => (cases k with | Bool b' => (cases t with | Bool => simp only [beq_iff_eq] at h; subst h; exact ConstInst.bool b ty | _ => cases h) | _ => cases h) | _ => cases h
  | Int v it => exact checkConstInst_int_sound T h
  | Var d vid => exact checkConstInst_var_sound T h
  | SizeOf pty => dsimp only [checkConstInst] at h; cases mv with | Constant k ty' => (cases k with | Int sz' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hres⟩; exact ConstInst.sizeOf pty sz' _ (except_beq_ok hres) | _ => cases h) | _ => cases h
  | AlignOf pty => dsimp only [checkConstInst] at h; cases mv with | Constant k ty' => (cases k with | Int al' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hres⟩; exact ConstInst.alignOf pty al' _ (except_beq_ok hres) | _ => cases h) | _ => cases h
  | OffsetOf adtTy vIdx? fIdx => dsimp only [checkConstInst] at h; cases mv with | Constant k ty' => (cases k with | Int off' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hres⟩; exact ConstInst.offsetOf adtTy vIdx? fIdx off' _ (except_beq_ok hres) | _ => cases h) | _ => cases h
  | FnPtr funId tArgs cArgs trArgs => dsimp only [checkConstInst] at h; cases mv with | Constant k ty' => (cases k with | FnPointer fnName => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hcal⟩; exact ConstInst.fnPtr funId tArgs cArgs trArgs _ fnName (checkCalleeInst_sound T hcal) | _ => cases h) | _ => cases h
  | TraitFnPtr tr mid tArgs cArgs trArgs selfTy? => dsimp only [checkConstInst] at h; cases mv with | Constant k ty' => (cases k with | FnPointer fnName => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hcal⟩; exact ConstInst.traitFnPtr tr mid tArgs cArgs trArgs selfTy? _ fnName (checkCalleeInst_sound T hcal) | _ => cases h) | _ => cases h
  | PtrNoProvenance addr => dsimp only [checkConstInst] at h; cases mv with | Constant k ty' => (cases k with | PointerWithoutProvenance addr' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; exact ConstInst.ptrNoProv _ _ | _ => cases h) | _ => cases h
  | GlobalRef declId tArgs cArgs => dsimp only [checkConstInst] at h; cases mv with
    | Load pl => cases pl with
      | Deref ptr ty' => cases hgp : asRawNoneGlobalPtr? ptr with
        | none => simp [hgp] at h
        | some gp =>
          rcases gp with ⟨gName, off⟩; simp only [hgp, Bool.and_eq_true, beq_iff_eq] at h
          rcases asRawNoneGlobalPtr?_some hgp with rfl; rcases h with ⟨⟨⟨⟨rfl, rfl⟩, hmk⟩, rfl⟩, hglob⟩
          exact ConstInst.globalRef declId tArgs cArgs _ ⟨mkName declId⟩ hmk hglob rfl
      | _ => cases h
    | _ => cases h
  | VTablePtr globalId tid tArgs cArgs trArgs =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | VTablePointer vtName =>
        by_cases hty : ty' = ty
        · subst hty; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          cases ht : tArgs.mapM (resolvePoly? T bundle env · true) with
          | error _ => simp [ht] at h
          | ok rTys =>
            cases hc : cArgs.mapM (resolveConstInt? T bundle env) with
            | error _ => simp [ht, hc] at h
            | ok mConsts =>
              cases htr : resolveTraitRefsWithParents? T bundle env trArgs with
              | error _ => simp [ht, hc, htr] at h
              | ok pr =>
                rcases pr with ⟨rTrs, rTrParents⟩
                simp only [ht, hc, htr, Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨vt, hprog⟩ := Option.isSome_iff_exists.mp h.2
                exact ConstInst.vtablePtr globalId tid tArgs cArgs trArgs
                  { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs, traitArgParents := rTrParents } _ vtName vt
                  ⟨rTys, mConsts, rTrs, ht, hc, Or.inr ⟨rTrParents, htr⟩, rfl, rfl, rfl⟩ h.1 hprog
        · simp [bne_iff_ne.mpr hty] at h
      | _ => cases h
    | _ => cases h
  | TraitVTablePtr trId tid =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | VTablePointer vtName =>
        by_cases hty : ty' = ty
        · subst hty; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          cases htr : resolveTraitRef? T bundle env trId with
          | error _ => simp [htr] at h
          | ok tr =>
            cases tr with
            | Impl implId tyArgs constArgs traitArgs =>
              simp only [htr] at h
              cases hti : findTraitImpl? bundle implId with
              | error _ => simp [hti] at h
              | ok timpl =>
                simp only [hti] at h
                cases hvg : timpl.vtableGlobalId with
                | some vtGid =>
                  simp only [hvg, Bool.and_eq_true, beq_iff_eq] at h
                  obtain ⟨vt, hprog⟩ := Option.isSome_iff_exists.mp h.2
                  exact ConstInst.traitVtablePtrImpl trId tid implId
                    { tyArgs, constArgs, traitArgs } _ vtGid vtName vt htr ⟨timpl, hti, hvg⟩ h.1 hprog
                | none =>
                  simp only [hvg, Bool.and_eq_true, beq_iff_eq] at h
                  obtain ⟨vt, hprog⟩ := Option.isSome_iff_exists.mp h.2
                  exact ConstInst.traitVtablePtrSynth trId tid implId
                    { tyArgs, constArgs, traitArgs } _ vtName vt htr ⟨timpl, hti, hvg⟩ h.1 hprog
            | _ => simp [htr] at h
        · simp [bne_iff_ne.mpr hty] at h
      | _ => cases h
    | _ => cases h
  | TraitConst trId cid => exact checkConstTraitConst_sound T h
  | TypeId _ => dsimp only [checkConstInst] at h; cases h
  | Unsupported _ => dsimp only [checkConstInst] at h; cases h

/-- Extract the underlying `mOperand` from a lowered `PolyUnOp` output `ValueExpr`. -/
def extractUnOpOperand? (op : PolyUnOp) (res : ValueExpr) : Option ValueExpr :=
  match op, res with
  | .BoolNot, .BinOp (.Rel .Eq) mOperand (.Constant (.Bool false) .Bool) => some mOperand
  | .GetUserMetadata _, .UnOp (.Cast (.Transmute _)) (.UnOp .GetMetadata mOperand) => some mOperand
  | .GetUserMetadata _, .UnOp .GetMetadata mOperand => some mOperand
  | .BoolNot, _ | .GetUserMetadata _, _ => none
  | _, .UnOp _ mOperand => some mOperand
  | _, _ => none

/-- Extract the underlying `(mLeft, mRight)` from a lowered `PolyBinOp` output `ValueExpr`. -/
def extractBinOpOperands? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (op : PolyBinOp) (res : ValueExpr) : Option (ValueExpr × ValueExpr) :=
  match op, res with
  | .BoolBitAnd,
      .UnOp (.Cast (.Transmute .Bool))
        (.BinOp (.Int .BitAnd)
          (.UnOp (.Cast (.Transmute (.Int _))) mLeft)
          (.UnOp (.Cast (.Transmute (.Int _))) mRight)) => some (mLeft, mRight)
  | .BoolBitOr,
      .UnOp (.Cast (.Transmute .Bool))
        (.BinOp (.Int .BitOr)
          (.UnOp (.Cast (.Transmute (.Int _))) mLeft)
          (.UnOp (.Cast (.Transmute (.Int _))) mRight)) => some (mLeft, mRight)
  | .BoolXor, .BinOp (.Rel .Ne) mLeft mRight => some (mLeft, mRight)
  | .ConstructWidePointer pty fromUserMeta, .BinOp (.ConstructWidePointer _) mLeft rightExpr =>
    if fromUserMeta then
      match resolvePolyTy? T bundle env pty with
      | .ok (.Ptr pt) =>
        match pt.metaKind, rightExpr with
        | .VTablePointer _, .UnOp (.Cast (.Transmute (.Ptr (.VTablePtr _)))) mRight =>
          some (mLeft, mRight)
        | .VTablePointer _, _ => none
        | _, mRight => some (mLeft, mRight)
      | _ => none
    else
      some (mLeft, rightExpr)
  | .BoolBitAnd, _ | .BoolBitOr, _ | .BoolXor, _ | .ConstructWidePointer _ _, _ => none
  | _, .BinOp _ mLeft mRight => some (mLeft, mRight)
  | _, _ => none

private def polyValAsTuple? : PolyValueExpr → Option (List PolyValueExpr × PolyTyId)
  | .Tuple elems pty => some (elems, pty)
  | _ => none

private theorem polyValAsTuple?_sizeOf {v : PolyValueExpr} {elems : List PolyValueExpr} {pty : PolyTyId}
    (h : polyValAsTuple? v = some (elems, pty)) : sizeOf elems < sizeOf v := by
  cases v <;> simp [polyValAsTuple?] at h; obtain ⟨rfl, _⟩ := h; simp; omega

mutual
  /-- Check `PlaceInstCore T bundle prog tbl env allowPo p mp` threading `InstHint`s. -/
  def checkPlaceInstCore (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) (allowPo : Bool)
      (hints : List InstHint) (p : PolyPlaceExpr) (mp : PlaceExpr) : Option (List InstHint) :=
    match p, mp with
    | .Local id, .Local mId =>
      if mId == ⟨mkName id⟩ then some hints else none
    | .Global declId _ _, .Deref ptr gty =>
      match asRawNoneGlobalPtr? ptr with
      | some (gName, off) =>
        if off != Size.ZERO then none else if gName != ⟨mkName declId⟩ then none else
        match bundle.globals.find? (·.id == declId) with
        | some g =>
          match resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
          | .ok gty' =>
            if gty' == gty && gty.metaKind == .None && tbl.globalOfId declId == some gName then
              some hints
            else none
          | .error _ => none
        | none => none
      | none =>
        match ptr with
        | .BinOp (.ConstructWidePointer (.Raw mk)) l metaVal =>
          match asRawNoneGlobalPtr? l with
          | some (gName, off) =>
            if off != Size.ZERO then none else if gName != ⟨mkName declId⟩ then none else
            match bundle.globals.find? (·.id == declId) with
            | some g =>
              match resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty,
                    g.ptrMetadata? with
              | .ok gty', some pm =>
                if gty' == gty && gty.metaKind != .None && mk == gty.metaKind &&
                   tbl.globalOfId declId == some gName &&
                   checkConstInst T bundle prog tbl { tyArgs := [], constArgs := [], traitArgs := [] }
                     pm (gty.metaKind.ty T) metaVal then
                  some hints
                else none
              | _, _ => none
            | none => none
          | none => none
        | _ => none
    | .Deref operand pty, .Deref mOperand mTy =>
      let resTy :=
        if allowPo then (resolvePoly? T bundle env pty true).map (·.ty)
        else resolvePolyTy? T bundle env pty
      if resTy == .ok mTy then checkValueInst T bundle prog tbl env hints operand mOperand else none
    | .Field root field, .Field mRoot mField =>
      if mField == Int.ofNat field then
        checkPlaceInstCore T bundle prog tbl env allowPo hints root mRoot
      else none
    | .Index root index, .Index mRoot mIdx =>
      match checkPlaceInstCore T bundle prog tbl env allowPo hints root mRoot with
      | some hints' => checkValueInst T bundle prog tbl env hints' index mIdx
      | none => none
    | .Downcast root adtId variantIdx, .Downcast mRoot disc =>
      if variantDiscriminant? bundle adtId variantIdx == .ok disc then
        checkPlaceInstCore T bundle prog tbl env allowPo hints root mRoot
      else none
    | _, _ => none
  termination_by sizeOf p

  /-- Check `ValueListInst T bundle prog tbl env vs mvs` threading `InstHint`s. -/
  def checkValueListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv)
      (hints : List InstHint) (vs : List PolyValueExpr) (mvs : List ValueExpr) :
      Option (List InstHint) :=
    match vs, mvs with
    | [], [] => some hints
    | v :: vs', mv :: mvs' =>
      match checkValueInst T bundle prog tbl env hints v mv with
      | some hints' => checkValueListInst T bundle prog tbl env hints' vs' mvs'
      | none => none
    | _, _ => none
  termination_by sizeOf vs

  /-- Check `ValueInst T bundle prog tbl env v mv` threading `InstHint`s. -/
  def checkValueInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv)
      (hints : List InstHint) (v : PolyValueExpr) (mv : ValueExpr) : Option (List InstHint) :=
    match v with
    | .Constant c pty =>
      match resolvePolyTy? T bundle env pty with
      | .error _ => none
      | .ok mTy =>
        match mTy with
        | .Enum variants dt d sz al =>
          match c, mv with
          | .Int disc _, .Variant disc' (.Tuple [] vty) (.Enum variants' dt' d' sz' al') =>
            if disc == disc' && variants' == variants && dt' == dt && d' == d && sz' == sz && al' == al then
              match variants.get disc with
              | some var => if vty == var.ty then some hints else none
              | none => none
            else none
          | .Var 0 vid, .Variant disc (.Tuple [] vty) (.Enum variants' dt' d' sz' al') =>
            if variants' == variants && dt' == dt && d' == d && sz' == sz && al' == al then
              match env.constArgs[vid]?, variants.get disc with
              | some disc', some var => if disc' == disc && vty == var.ty then some hints else none
              | _, _ => none
            else none
          | _, _ =>
            if !isPolyIntOrVar c && checkConstInst T bundle prog tbl env c mTy mv then some hints
            else none
        | .Tuple [] hl ut =>
          match c, mv with
          | .Int _ _, .Tuple [] (.Tuple [] hl' ut') =>
            if hl' == hl && ut' == ut then some hints else none
          | .Var _ _, .Tuple [] (.Tuple [] hl' ut') =>
            if hl' == hl && ut' == ut then some hints else none
          | _, _ =>
            if !isPolyIntOrVar c && checkConstInst T bundle prog tbl env c mTy mv then some hints
            else none
        | _ =>
          if !isEnumOrEmptyTuple mTy && checkConstInst T bundle prog tbl env c mTy mv then some hints
          else none
    | .Tuple elems pty =>
      match mv with
      | .Tuple mElems mTy =>
        if resolvePolyTy? T bundle env pty == .ok mTy then
          checkValueListInst T bundle prog tbl env hints elems mElems
        else none
      | _ => none
    | .Repeat val count pty =>
      match mv with
      | .Tuple mElems mTy =>
        match resolvePolyTy? T bundle env pty, resolveConstInt? T bundle env count with
        | .ok mTy', .ok n =>
          if mTy' != mTy then none else if n < 0 then none
          else if n == 0 then
            if !mElems.isEmpty then none
            else match hints with
            | .val mVal :: hints' => checkValueInst T bundle prog tbl env hints' val mVal
            | _ => none
          else
            match mElems with
            | mVal :: _ =>
              if mElems == List.replicate n.toNat mVal then
                checkValueInst T bundle prog tbl env hints val mVal
              else none
            | [] => none
        | _, _ => none
      | _ => none
    | .Union field expr unionTy =>
      match mv with
      | .Union mField mExpr mTy =>
        if mField == Int.ofNat field && resolvePolyTy? T bundle env unionTy == .ok mTy then
          checkValueInst T bundle prog tbl env hints expr mExpr
        else none
      | _ => none
    | .Variant adtId variantIdx data enumTy =>
      match mv with
      | .Variant disc mData mEnumTy =>
        match resolvePolyTy? T bundle env enumTy, variantDiscriminant? bundle adtId variantIdx with
        | .ok mEnumTy', .ok disc' =>
          if mEnumTy' != mEnumTy then none else if disc' != disc then none else
          match mEnumTy with
          | .Enum variants _ _ _ _ =>
            match variants.get disc with
            | none => none
            | some var =>
              match hdt : polyValAsTuple? data with
              | some (elems, _) =>
                match mData with
                | .Tuple mElems variantTy =>
                  if variantTy == var.ty then
                    have : sizeOf elems < sizeOf data := polyValAsTuple?_sizeOf hdt
                    checkValueListInst T bundle prog tbl env hints elems mElems
                  else none
                | _ => none
              | none => checkValueInst T bundle prog tbl env hints data mData
          | _ => none
        | _, _ => none
      | _ => none
    | .GetDiscriminant place placeTy? =>
      match mv with
      | .GetDiscriminant mPlace =>
        let tyOk := match placeTy? with
          | none => true
          | some ptId =>
            match resolvePolyTy? T bundle env ptId with
            | .ok (.Enum _ _ _ _ _) => true
            | _ => false
        if tyOk then checkPlaceInstCore T bundle prog tbl env false hints place mPlace else none
      | .Constant (.Int n) (.Int it) =>
        if n == 0 && it == { signed := .Unsigned, size := ⟨1⟩ } then
          match placeTy? with
          | none => none
          | some ptId =>
            match resolvePolyTy? T bundle env ptId with
            | .ok mPt =>
              if !isEnumTy mPt then
                match hints with
                | .place mPlace :: hints' =>
                  checkPlaceInstCore T bundle prog tbl env false hints' place mPlace
                | _ => none
              else none
            | _ => none
        else none
      | _ => none
    | .Load place =>
      match mv with
      | .Load mPlace => checkPlaceInstCore T bundle prog tbl env false hints place mPlace
      | _ => none
    | .AddrOf target ptrTy =>
      match mv with
      | .AddrOf mTarget pt =>
        if resolvePolyTy? T bundle env ptrTy == .ok (.Ptr pt) then
          checkPlaceInstCore T bundle prog tbl env true hints target mTarget
        else none
      | _ => none
    | .UnOp op operand =>
      match extractUnOpOperand? op mv with
      | some mOperand =>
        if lowerUnOpExpr? T bundle env op mOperand == .ok mv then
          checkValueInst T bundle prog tbl env hints operand mOperand
        else none
      | none => none
    | .BinOp op left right =>
      match extractBinOpOperands? T bundle env op mv with
      | some (mLeft, mRight) =>
        if lowerBinOpExpr? T bundle env op mLeft mRight == .ok mv then
          match checkValueInst T bundle prog tbl env hints left mLeft with
          | some hints' => checkValueInst T bundle prog tbl env hints' right mRight
          | none => none
        else none
      | none => none
    | .SizeOf pty =>
      match mv with
      | .Constant (.Int sz) (.Int it) =>
        if it == IntType.usizeTy T && resolveConstInt? T bundle env (.SizeOf pty) == .ok sz then
          some hints
        else none
      | _ => none
    | .AlignOf pty =>
      match mv with
      | .Constant (.Int al) (.Int it) =>
        if it == IntType.usizeTy T && resolveConstInt? T bundle env (.AlignOf pty) == .ok al then
          some hints
        else none
      | _ => none
  termination_by sizeOf v
end

mutual
  theorem checkPlaceInstCore_sound (T : Type) [Target T]
      {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} {allowPo : Bool} :
      ∀ {p : PolyPlaceExpr} {mp : PlaceExpr} {hints hints' : List InstHint},
        checkPlaceInstCore T bundle prog tbl env allowPo hints p mp = some hints' →
        PlaceInstCore T bundle prog tbl env allowPo p mp := by
    intro p mp hints hints' h
    cases p with
    | Local id =>
      cases mp with
      | Local mId =>
        simp only [checkPlaceInstCore] at h
        split at h
        · rename_i heq; rw [beq_iff_eq.mp heq]; exact PlaceInstCore.local id
        · cases h
      | _ => simp [checkPlaceInstCore] at h
    | Global declId tArgs cArgs =>
      cases mp with
      | Deref ptr gty =>
        unfold checkPlaceInstCore at h
        cases hgp : asRawNoneGlobalPtr? ptr with
        | some gp =>
          rcases gp with ⟨gName, off⟩; simp only [hgp] at h; rcases asRawNoneGlobalPtr?_some hgp with rfl
          by_cases hoff : off = Size.ZERO
          · subst hoff
            by_cases hg : gName = ⟨mkName declId⟩
            · subst hg; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
              cases hgf : bundle.globals.find? (·.id == declId) with
              | none => simp [hgf] at h
              | some g =>
                simp only [hgf] at h
                cases hty : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
                | error _ => simp [hty] at h
                | ok gty' =>
                  simp only [hty] at h; split at h
                  · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨⟨rfl, hmk⟩, hglob⟩
                    exact PlaceInstCore.global declId tArgs cArgs g gty' ⟨mkName declId⟩ hgf hty hmk hglob rfl
                  · cases h
            · simp [bne_iff_ne.mpr hg] at h
          · simp [bne_iff_ne.mpr hoff] at h
        | none =>
          simp only [hgp] at h
          cases ptr with
          | BinOp bo l metaVal => cases bo with
            | ConstructWidePointer pty => cases pty with
              | Raw mk => cases hl : asRawNoneGlobalPtr? l with
                | none => simp [hl] at h
                | some gp =>
                  rcases gp with ⟨gName, off⟩; simp only [hl] at h; rcases asRawNoneGlobalPtr?_some hl with rfl
                  by_cases hoff : off = Size.ZERO
                  · subst hoff
                    by_cases hg : gName = ⟨mkName declId⟩
                    · subst hg; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                      cases hgf : bundle.globals.find? (·.id == declId) with
                      | none => simp [hgf] at h
                      | some g =>
                        simp only [hgf] at h
                        cases hty : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
                        | error _ => simp [hty] at h
                        | ok gty' => cases hpm : g.ptrMetadata? with
                          | none => simp [hty, hpm] at h
                          | some pm =>
                            simp only [hty, hpm] at h; split at h
                            · rename_i hcond; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
                              rcases hcond with ⟨⟨⟨⟨rfl, hmk⟩, rfl⟩, hglob⟩, hc⟩
                              exact PlaceInstCore.globalWide declId tArgs cArgs g gty' ⟨mkName declId⟩
                                pm metaVal hgf hty hmk hpm (checkConstInst_sound T hc) hglob rfl
                            · cases h
                    · simp [bne_iff_ne.mpr hg] at h
                  · simp [bne_iff_ne.mpr hoff] at h
              | _ => cases h
            | _ => cases h
          | _ => cases h
      | _ => simp [checkPlaceInstCore] at h
    | Deref operand pty =>
      cases mp with
      | Deref mOperand mTy =>
        cases allowPo with
        | false =>
          unfold checkPlaceInstCore at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rename_i hres; exact PlaceInstCore.deref operand pty mOperand mTy (checkValueInst_sound T h) (except_beq_ok hres)
          · cases h
        | true =>
          unfold checkPlaceInstCore at h
          split at h
          · dsimp only at h
            split at h
            · rename_i hres; exact PlaceInstCore.deref operand pty mOperand mTy (checkValueInst_sound T h) (except_beq_ok hres)
            · cases h
          · contradiction
      | _ => simp [checkPlaceInstCore] at h
    | Field root field =>
      cases mp with
      | Field mRoot mField =>
        simp only [checkPlaceInstCore] at h
        split at h
        · rename_i heq; rw [beq_iff_eq.mp heq]
          exact PlaceInstCore.field root field mRoot (checkPlaceInstCore_sound T h)
        · cases h
      | _ => simp [checkPlaceInstCore] at h
    | Index root index =>
      cases mp with
      | Index mRoot mIdx =>
        simp only [checkPlaceInstCore] at h
        cases hroot : checkPlaceInstCore T bundle prog tbl env allowPo hints root mRoot with
        | none => simp [hroot] at h
        | some hints1 =>
          simp only [hroot] at h
          exact PlaceInstCore.index root index mRoot mIdx
            (checkPlaceInstCore_sound T hroot) (checkValueInst_sound T h)
      | _ => simp [checkPlaceInstCore] at h
    | Downcast root adtId variantIdx =>
      cases mp with
      | Downcast mRoot disc =>
        simp only [checkPlaceInstCore] at h
        split at h
        · rename_i hdisc
          exact PlaceInstCore.downcast root adtId variantIdx mRoot disc
            (checkPlaceInstCore_sound T h) (except_beq_ok hdisc)
        · cases h
      | _ => simp [checkPlaceInstCore] at h
  termination_by p => sizeOf p

  theorem checkValueListInst_sound (T : Type) [Target T]
      {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} :
      ∀ {vs : List PolyValueExpr} {mvs : List ValueExpr} {hints hints' : List InstHint},
        checkValueListInst T bundle prog tbl env hints vs mvs = some hints' →
        ValueListInst T bundle prog tbl env vs mvs := by
    intro vs mvs hints hints' h
    cases vs with
    | nil =>
      cases mvs with
      | nil => exact ValueListInst.nil
      | cons _ _ => simp [checkValueListInst] at h
    | cons v vs' =>
      cases mvs with
      | nil => simp [checkValueListInst] at h
      | cons mv mvs' =>
        simp only [checkValueListInst] at h
        cases hv : checkValueInst T bundle prog tbl env hints v mv with
        | none => simp [hv] at h
        | some hints1 =>
          simp only [hv] at h
          exact ValueListInst.cons v vs' mv mvs'
            (checkValueInst_sound T hv) (checkValueListInst_sound T h)
  termination_by vs => sizeOf vs

  theorem checkValueInst_sound (T : Type) [Target T]
      {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} :
      ∀ {v : PolyValueExpr} {mv : ValueExpr} {hints hints' : List InstHint},
        checkValueInst T bundle prog tbl env hints v mv = some hints' →
        ValueInst T bundle prog tbl env v mv := by
    intro v mv hints hints' h
    cases v with
    | Constant c pty =>
      unfold checkValueInst at h
      cases hpty : resolvePolyTy? T bundle env pty with
      | error _ => simp [hpty] at h
      | ok mTy =>
        simp only [hpty] at h
        cases mTy with
        | Enum variants dt d sz al =>
          dsimp only at h
          split at h
          · rename_i disc _ disc' vty variants' dt' d' sz' al'
            split at h
            · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              cases hget : variants'.get disc with
              | none => simp [hget] at h
              | some var =>
                simp only [hget] at h; split at h
                · rename_i hvty; rw [beq_iff_eq.mp hvty]; exact ValueInst.constantEnumInt disc _ pty variants' dt' d' sz' al' var hpty hget
                · cases h
            · cases h
          · rename_i vid disc vty variants' dt' d' sz' al'
            split at h
            · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              cases hca : env.constArgs[vid]? with
              | none => simp [hca] at h
              | some disc' => cases hget : variants'.get disc with
                | none => simp [hca, hget] at h
                | some var =>
                  simp only [hca, hget] at h; split at h
                  · rename_i hcv; simp only [Bool.and_eq_true, beq_iff_eq] at hcv; rcases hcv with ⟨rfl, rfl⟩
                    exact ValueInst.constantEnumVar vid disc' pty variants' dt' d' sz' al' var hpty hca hget
                  · cases h
            · cases h
          · split at h
            · rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              exact ValueInst.constant c pty _ mv hpty (Or.inr (isPolyIntOrVar_false_iff.mp hcond.1)) (checkConstInst_sound T hcond.2)
            · cases h
        | Tuple fs hl ut => cases fs with
          | nil =>
            dsimp only at h; split at h
            · rename_i _ _ hl' ut'; split at h
              · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨rfl, rfl⟩
                exact ValueInst.constantUnitInt _ _ pty hl' ut' hpty
              · cases h
            · rename_i depth vid hl' ut'; split at h
              · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨rfl, rfl⟩
                exact ValueInst.constantUnitVar depth vid pty hl' ut' hpty
              · cases h
            · split at h
              · rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                exact ValueInst.constant c pty _ mv hpty (Or.inr (isPolyIntOrVar_false_iff.mp hcond.1)) (checkConstInst_sound T hcond.2)
              · cases h
          | cons _ _ =>
            dsimp only at h; split at h
            · rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              exact ValueInst.constant c pty _ mv hpty (Or.inl (isEnumOrEmptyTuple_false_iff.mp hcond.1)) (checkConstInst_sound T hcond.2)
            · cases h
        | _ =>
          dsimp only at h; split at h
          · rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            exact ValueInst.constant c pty _ mv hpty (Or.inl (isEnumOrEmptyTuple_false_iff.mp hcond.1)) (checkConstInst_sound T hcond.2)
          · cases h
    | Tuple elems pty =>
      cases mv with
      | Tuple mElems mTy =>
        simp only [checkValueInst] at h; split at h
        · rename_i hpty; exact ValueInst.tuple elems pty mElems mTy (except_beq_ok hpty) (checkValueListInst_sound T h)
        · cases h
      | _ => simp [checkValueInst] at h
    | Repeat val count pty =>
      cases mv with
      | Tuple mElems mTy =>
        unfold checkValueInst at h
        cases hpty : resolvePolyTy? T bundle env pty with
        | error _ => simp [hpty] at h
        | ok mTy' => cases hcnt : resolveConstInt? T bundle env count with
          | error _ => simp [hpty, hcnt] at h
          | ok n =>
            simp only [hpty, hcnt] at h
            by_cases hty : mTy' = mTy
            · subst hty
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
              split at h
              · cases h
              · rename_i hlt; have hnn : 0 ≤ n := Int.not_lt.mp hlt
                split at h
                · rename_i hn0; have hnz : n = 0 := beq_iff_eq.mp hn0; subst hnz
                  split at h
                  · cases h
                  · rename_i hmne
                    cases mElems with
                    | cons _ _ => simp at hmne
                    | nil => cases hints with
                      | nil => cases h
                      | cons hd tl => cases hd with
                        | val mVal => exact ValueInst.repeat val count pty mVal 0 mTy' hpty hcnt hnn (checkValueInst_sound T h)
                        | place _ => cases h
                · cases mElems with
                  | nil => cases h
                  | cons mVal rest =>
                    dsimp only at h; split at h
                    · rename_i hrep; rw [beq_iff_eq.mp hrep]
                      exact ValueInst.repeat val count pty mVal n mTy' hpty hcnt hnn (checkValueInst_sound T h)
                    · cases h
            · simp [bne_iff_ne.mpr hty] at h
      | _ => unfold checkValueInst at h; cases h
    | Union field expr unionTy =>
      cases mv with
      | Union mField mExpr mTy =>
        simp only [checkValueInst] at h; split at h
        · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rw [hcond.1]
          exact ValueInst.union field expr unionTy mExpr mTy (except_beq_ok hcond.2) (checkValueInst_sound T h)
        · cases h
      | _ => simp [checkValueInst] at h
    | Variant adtId variantIdx data enumTy =>
      cases mv with
      | Variant disc mData mEnumTy =>
        unfold checkValueInst at h
        cases henum : resolvePolyTy? T bundle env enumTy with
        | error _ => simp [henum] at h
        | ok mEnumTy' => cases hdisc : variantDiscriminant? bundle adtId variantIdx with
          | error _ => simp [henum, hdisc] at h
          | ok disc' =>
            simp only [henum, hdisc] at h
            by_cases hty : mEnumTy' = mEnumTy
            · subst hty
              by_cases hd : disc' = disc
              · subst hd; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                cases mEnumTy' with
                | Enum variants dt d sz al =>
                  dsimp only at h
                  cases hget : variants.get disc' with
                  | none => simp [hget] at h
                  | some var =>
                    simp only [hget] at h
                    cases data with
                    | Tuple elems pty =>
                      simp only [polyValAsTuple?] at h
                      cases mData with
                      | Tuple mElems variantTy =>
                        dsimp only at h; split at h
                        · rename_i hvty
                          exact ValueInst.variantTuple adtId variantIdx elems enumTy pty (.Enum variants dt d sz al)
                            variantTy disc' mElems henum hdisc ⟨variants, dt, d, sz, al, var, rfl, hget, beq_iff_eq.mp hvty⟩
                            (checkValueListInst_sound T h)
                        · cases h
                      | _ => cases h
                    | _ =>
                      simp only [polyValAsTuple?] at h
                      exact ValueInst.variantOther adtId variantIdx _ enumTy (.Enum variants dt d sz al) disc' mData
                        (by intro _ _ heq; cases heq) henum hdisc ⟨variants, dt, d, sz, al, var, rfl, hget⟩
                        (checkValueInst_sound T h)
                | _ => cases h
              · simp [bne_iff_ne.mpr hd] at h
            · simp [bne_iff_ne.mpr hty] at h
      | _ => unfold checkValueInst at h; cases h
    | GetDiscriminant place placeTy? =>
      cases mv with
      | GetDiscriminant mPlace =>
        unfold checkValueInst at h; dsimp only at h
        cases placeTy? with
        | none =>
          simp only [↓reduceIte] at h
          exact ValueInst.getDiscriminant place none mPlace (checkPlaceInstCore_sound T h) (Or.inl rfl)
        | some ptId =>
          dsimp only at h
          cases hpt : resolvePolyTy? T bundle env ptId with
          | error _ => simp [hpt] at h
          | ok rpt => cases rpt with
            | Enum variants dt d sz al =>
              simp only [hpt, ↓reduceIte] at h
              exact ValueInst.getDiscriminant place (some ptId) mPlace (checkPlaceInstCore_sound T h)
                (Or.inr ⟨ptId, variants, dt, d, sz, al, rfl, hpt⟩)
            | _ => simp [hpt] at h
      | Constant k it => cases k with
        | Int n => cases it with
          | Int it' =>
            unfold checkValueInst at h; dsimp only at h; split at h
            · rename_i hnit; simp only [Bool.and_eq_true, beq_iff_eq] at hnit; rcases hnit with ⟨rfl, rfl⟩
              cases placeTy? with
              | none => cases h
              | some ptId =>
                dsimp only at h
                cases hpt : resolvePolyTy? T bundle env ptId with
                | error _ => simp [hpt] at h
                | ok mPt =>
                  simp only [hpt] at h; split at h
                  · rename_i hneEnum; simp only [Bool.not_eq_true'] at hneEnum
                    cases hints with
                    | nil => cases h
                    | cons hd tl => cases hd with
                      | val _ => cases h
                      | place mPlace => exact ValueInst.getDiscriminantNonEnum place ptId mPt mPlace (checkPlaceInstCore_sound T h) hpt (isEnumTy_false_iff.mp hneEnum)
                  · cases h
            · cases h
          | _ => unfold checkValueInst at h; cases h
        | _ => unfold checkValueInst at h; cases h
      | _ => unfold checkValueInst at h; cases h
    | Load place =>
      cases mv with
      | Load mPlace =>
        simp only [checkValueInst] at h
        exact ValueInst.load place mPlace (checkPlaceInstCore_sound T h)
      | _ => simp [checkValueInst] at h
    | AddrOf target ptrTy =>
      cases mv with
      | AddrOf mTarget pt =>
        simp only [checkValueInst] at h
        split at h
        · rename_i hpty
          exact ValueInst.addrOf target ptrTy mTarget pt
            (checkPlaceInstCore_sound T h) (except_beq_ok hpty)
        · cases h
      | _ => simp [checkValueInst] at h
    | UnOp op operand =>
      simp only [checkValueInst] at h
      cases hex : extractUnOpOperand? op mv with
      | none => simp [hex] at h
      | some mOperand =>
        simp only [hex] at h
        split at h
        · rename_i hlow
          exact ValueInst.unOp op operand mOperand mv
            (checkValueInst_sound T h) (except_beq_ok hlow)
        · cases h
    | BinOp op left right =>
      simp only [checkValueInst] at h
      cases hex : extractBinOpOperands? T bundle env op mv with
      | none => simp [hex] at h
      | some lr =>
        rcases lr with ⟨mLeft, mRight⟩
        simp only [hex] at h
        split at h
        · rename_i hlow
          cases hl : checkValueInst T bundle prog tbl env hints left mLeft with
          | none => simp [hl] at h
          | some hints1 =>
            simp only [hl] at h
            exact ValueInst.binOp op left right mLeft mRight mv
              (checkValueInst_sound T hl) (checkValueInst_sound T h) (except_beq_ok hlow)
        · cases h
    | SizeOf pty =>
      cases mv with
      | Constant k it => cases k with
        | Int sz => cases it with
          | Int it' =>
            simp only [checkValueInst] at h; split at h
            · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rw [hcond.1]; exact ValueInst.sizeOf pty sz (except_beq_ok hcond.2)
            · cases h
          | _ => simp [checkValueInst] at h
        | _ => simp [checkValueInst] at h
      | _ => simp [checkValueInst] at h
    | AlignOf pty =>
      cases mv with
      | Constant k it => cases k with
        | Int al => cases it with
          | Int it' =>
            simp only [checkValueInst] at h; split at h
            · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rw [hcond.1]; exact ValueInst.alignOf pty al (except_beq_ok hcond.2)
            · cases h
          | _ => simp [checkValueInst] at h
        | _ => simp [checkValueInst] at h
      | _ => simp [checkValueInst] at h
  termination_by v => sizeOf v
end

/-- Check `ArgInst T bundle prog tbl env a ma`. -/
def checkArgInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (hints : List InstHint)
    (a : PolyArgumentExpr) (ma : ArgumentExpr) : Option (List InstHint) :=
  match a, ma with
  | .ByValue v, .ByValue mv => checkValueInst T bundle prog tbl env hints v mv
  | .InPlace p, .InPlace mp => checkPlaceInstCore T bundle prog tbl env false hints p mp
  | _, _ => none

theorem checkArgInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} :
    ∀ {hints hints' : List InstHint} {a : PolyArgumentExpr} {ma : ArgumentExpr},
      checkArgInst T bundle prog tbl env hints a ma = some hints' →
      ArgInst T bundle prog tbl env a ma
  | _, _, .ByValue v, .ByValue mv, h => ArgInst.byValue v mv (checkValueInst_sound T h)
  | _, _, .InPlace p, .InPlace mp, h => ArgInst.inPlace p mp (checkPlaceInstCore_sound T h)
  | _, _, .ByValue _, .InPlace _, h | _, _, .InPlace _, .ByValue _, h => by cases h

/-- Check `ListRel (ArgInst ...)` threading `InstHint`s. -/
def checkArgListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (hints : List InstHint)
    (as : List PolyArgumentExpr) (mas : List ArgumentExpr) : Option (List InstHint) :=
  match as, mas with
  | [], [] => some hints
  | a :: as', ma :: mas' =>
    match checkArgInst T bundle prog tbl env hints a ma with
    | some hints' => checkArgListInst T bundle prog tbl env hints' as' mas'
    | none => none
  | _, _ => none

theorem checkArgListInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} :
    ∀ {hints hints' : List InstHint} {as : List PolyArgumentExpr} {mas : List ArgumentExpr},
      checkArgListInst T bundle prog tbl env hints as mas = some hints' →
      ListRel (ArgInst T bundle prog tbl env) as mas
  | _, _, [], [], _ => ListRel.nil
  | hints, hints', a :: as', ma :: mas', h => by
    simp only [checkArgListInst] at h
    cases ha : checkArgInst T bundle prog tbl env hints a ma with
    | none => simp [ha] at h
    | some hints1 =>
      simp only [ha] at h
      exact ListRel.cons (checkArgInst_sound T ha) (checkArgListInst_sound T h)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by cases h

/-- Check `StmtInst T bundle prog tbl env s ms`. -/
def checkStmtInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (hints : List InstHint)
    (s : PolyStatement) (ms : Statement) : Option (List InstHint) :=
  match s, ms with
  | .Assign dest src, .Assign mDest mSrc =>
    match checkPlaceInstCore T bundle prog tbl env false hints dest mDest with
    | some hints' => checkValueInst T bundle prog tbl env hints' src mSrc
    | none => none
  | .PlaceMention p, .PlaceMention mP =>
    checkPlaceInstCore T bundle prog tbl env false hints p mP
  | .SetDiscriminant dest adtId variantIdx, .SetDiscriminant mDest disc =>
    if variantDiscriminant? bundle adtId variantIdx == .ok disc then
      checkPlaceInstCore T bundle prog tbl env false hints dest mDest
    else none
  | .Validate p fnEntry, .Validate mP fnEntry' =>
    if fnEntry == fnEntry' then
      checkPlaceInstCore T bundle prog tbl env false hints p mP
    else none
  | .Deinit p, .Deinit mP =>
    checkPlaceInstCore T bundle prog tbl env false hints p mP
  | .StorageLive loc, .StorageLive mLoc =>
    if mLoc == ⟨mkName loc⟩ then some hints else none
  | .StorageDead loc, .StorageDead mLoc =>
    if mLoc == ⟨mkName loc⟩ then some hints else none
  | _, _ => none

theorem checkStmtInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} :
    ∀ {hints hints' : List InstHint} {s : PolyStatement} {ms : Statement},
      checkStmtInst T bundle prog tbl env hints s ms = some hints' →
      StmtInst T bundle prog tbl env s ms := by
  intro hints hints' s ms h
  cases s with
  | Assign dest src =>
    cases ms with
    | Assign mDest mSrc =>
      simp only [checkStmtInst] at h
      cases hd : checkPlaceInstCore T bundle prog tbl env false hints dest mDest with
      | none => simp [hd] at h
      | some hints1 =>
        simp only [hd] at h
        exact StmtInst.assign dest src mDest mSrc (checkPlaceInstCore_sound T hd) (checkValueInst_sound T h)
    | _ => simp [checkStmtInst] at h
  | PlaceMention p =>
    cases ms with
    | PlaceMention mP => exact StmtInst.placeMention p mP (checkPlaceInstCore_sound T h)
    | _ => simp [checkStmtInst] at h
  | SetDiscriminant dest adtId variantIdx =>
    cases ms with
    | SetDiscriminant mDest disc =>
      simp only [checkStmtInst] at h
      split at h
      · rename_i hdisc
        exact StmtInst.setDiscriminant dest adtId variantIdx mDest disc
          (checkPlaceInstCore_sound T h) (except_beq_ok hdisc)
      · cases h
    | _ => simp [checkStmtInst] at h
  | Validate p fnEntry =>
    cases ms with
    | Validate mP fnEntry' =>
      simp only [checkStmtInst] at h
      split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]
        exact StmtInst.validate p fnEntry' mP (checkPlaceInstCore_sound T h)
      · cases h
    | _ => simp [checkStmtInst] at h
  | Deinit p =>
    cases ms with
    | Deinit mP => exact StmtInst.deinit p mP (checkPlaceInstCore_sound T h)
    | _ => simp [checkStmtInst] at h
  | StorageLive loc =>
    cases ms with
    | StorageLive mLoc =>
      simp only [checkStmtInst] at h
      split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; exact StmtInst.storageLive loc
      · cases h
    | _ => simp [checkStmtInst] at h
  | StorageDead loc =>
    cases ms with
    | StorageDead mLoc =>
      simp only [checkStmtInst] at h
      split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; exact StmtInst.storageDead loc
      · cases h
    | _ => simp [checkStmtInst] at h

private def canSkipValidate (fnLocals : SpecMap LocalName Ty) (lid : Nat) : Bool :=
  match fnLocals.get ⟨mkName lid⟩ with
  | some lty => !tyHasSafePtr lty
  | none => false

private theorem canSkipValidate_sound {fnLocals : SpecMap LocalName Ty} {lid : Nat}
    (h : canSkipValidate fnLocals lid = true) :
    ∃ lty, fnLocals.get ⟨mkName lid⟩ = some lty ∧ (!tyHasSafePtr lty) = true := by
  unfold canSkipValidate at h
  cases hg : fnLocals.get ⟨mkName lid⟩ with
  | none => simp [hg] at h
  | some lty => simp only [hg] at h; exact ⟨lty, rfl, h⟩

private def asLocalNonEntryValidate? : PolyStatement → Option Nat
  | .Validate (.Local lid) false => some lid
  | _ => none

private theorem asLocalNonEntryValidate?_some {s : PolyStatement} {lid : Nat}
    (h : asLocalNonEntryValidate? s = some lid) : s = .Validate (.Local lid) false := by
  cases s with
  | Validate pl fnEntry =>
    cases pl with
    | Local id => cases fnEntry <;> simp [asLocalNonEntryValidate?] at h; subst h; rfl
    | _ => simp [asLocalNonEntryValidate?] at h
  | _ => simp [asLocalNonEntryValidate?] at h

/-- Check `StmtListInst T bundle prog tbl env fnLocals pss mss`. -/
def checkStmtListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (fnLocals : SpecMap LocalName Ty)
    (cert : StmtListCert) (hints : List InstHint)
    (pss : List PolyStatement) (mss : List Statement) : Option (List InstHint) :=
  match cert, pss with
  | .auto, [] =>
    match mss with
    | [] => some hints
    | _ => none
  | .auto, s :: ss =>
    let doSkip : Bool := match asLocalNonEntryValidate? s with
      | some lid =>
        canSkipValidate fnLocals lid &&
        (match mss with
         | .Validate (.Local mLid) false :: _ => mLid != ⟨mkName lid⟩
         | _ => true)
      | none => false
    if doSkip then
      checkStmtListInst T bundle prog tbl env fnLocals .auto hints ss mss
    else
      match mss with
      | ms :: mss' =>
        match checkStmtInst T bundle prog tbl env hints s ms with
        | some hints' => checkStmtListInst T bundle prog tbl env fnLocals .auto hints' ss mss'
        | none => none
      | [] => none
  | .explicit mask, pss =>
    match pss, mask with
    | [], [] =>
      match mss with
      | [] => some hints
      | _ => none
    | s :: ss, true :: mask' =>
      match asLocalNonEntryValidate? s with
      | some lid =>
        if canSkipValidate fnLocals lid then
          checkStmtListInst T bundle prog tbl env fnLocals (.explicit mask') hints ss mss
        else none
      | none => none
    | s :: ss, false :: mask' =>
      match mss with
      | ms :: mss' =>
        match checkStmtInst T bundle prog tbl env hints s ms with
        | some hints' => checkStmtListInst T bundle prog tbl env fnLocals (.explicit mask') hints' ss mss'
        | none => none
      | [] => none
    | _, _ => none

theorem checkStmtListInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {fnLocals : SpecMap LocalName Ty} :
    ∀ {cert : StmtListCert} {hints hints' : List InstHint}
      {pss : List PolyStatement} {mss : List Statement},
      checkStmtListInst T bundle prog tbl env fnLocals cert hints pss mss = some hints' →
      StmtListInst T bundle prog tbl env fnLocals pss mss
  | .auto, _, _, [], [], _ => StmtListInst.nil
  | .auto, _, _, [], _ :: _, h => by simp [checkStmtListInst] at h
  | .auto, hints, hints', s :: ss, mss, h => by
    simp only [checkStmtListInst] at h
    cases hval : asLocalNonEntryValidate? s with
    | none =>
      simp only [hval, Bool.false_eq_true, ↓reduceIte] at h
      cases mss with
      | nil => cases h
      | cons ms mss' =>
        dsimp only at h
        cases hs : checkStmtInst T bundle prog tbl env hints s ms with
        | none => simp [hs] at h
        | some hints1 => simp only [hs] at h; exact StmtListInst.cons s ss ms mss' (checkStmtInst_sound T hs) (checkStmtListInst_sound T h)
    | some lid =>
      simp only [hval] at h
      cases hskip : canSkipValidate fnLocals lid with
      | false =>
        simp only [hskip, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        cases mss with
        | nil => cases h
        | cons ms mss' =>
          dsimp only at h
          cases hs : checkStmtInst T bundle prog tbl env hints s ms with
          | none => simp [hs] at h
          | some hints1 => simp only [hs] at h; exact StmtListInst.cons s ss ms mss' (checkStmtInst_sound T hs) (checkStmtListInst_sound T h)
      | true =>
        simp only [hskip, Bool.true_and] at h
        cases hm : (match mss with | .Validate (.Local mLid) false :: _ => mLid != (⟨mkName lid⟩ : LocalName) | _ => true) with
        | true =>
          simp only [hm, ↓reduceIte] at h
          rcases asLocalNonEntryValidate?_some hval with rfl
          obtain ⟨lty, hloc, hno⟩ := canSkipValidate_sound hskip
          exact StmtListInst.skipNoSafePtrValidate lid lty ss mss hloc hno (checkStmtListInst_sound T h)
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
          cases mss with
          | nil => cases h
          | cons ms mss' =>
            dsimp only at h
            cases hs : checkStmtInst T bundle prog tbl env hints s ms with
            | none => simp [hs] at h
            | some hints1 => simp only [hs] at h; exact StmtListInst.cons s ss ms mss' (checkStmtInst_sound T hs) (checkStmtListInst_sound T h)
  | .explicit [], _, _, [], [], _ => StmtListInst.nil
  | .explicit [], _, _, [], _ :: _, h | .explicit (_ :: _), _, _, [], _, h
  | .explicit [], _, _, _ :: _, _, h => by simp [checkStmtListInst] at h
  | .explicit (true :: mask'), hints, hints', s :: ss, mss, h => by
    simp only [checkStmtListInst] at h
    cases hval : asLocalNonEntryValidate? s with
    | none => simp [hval] at h
    | some lid =>
      simp only [hval] at h; split at h
      · rename_i hc; rcases asLocalNonEntryValidate?_some hval with rfl; obtain ⟨lty, hloc, hno⟩ := canSkipValidate_sound hc
        exact StmtListInst.skipNoSafePtrValidate lid lty ss mss hloc hno (checkStmtListInst_sound T h)
      · cases h
  | .explicit (false :: mask'), _, _, _ :: _, [], h => by simp [checkStmtListInst] at h
  | .explicit (false :: mask'), hints, hints', s :: ss, ms :: mss', h => by
    simp only [checkStmtListInst] at h
    cases hs : checkStmtInst T bundle prog tbl env hints s ms with
    | none => simp [hs] at h
    | some hints1 => simp only [hs] at h; exact StmtListInst.cons s ss ms mss' (checkStmtInst_sound T hs) (checkStmtListInst_sound T h)

/-- Check `TermInst T bundle prog tbl env t mt`. -/
def checkTermInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (hints : List InstHint)
    (t : PolyTerminator) (mt : Terminator) : Option (List InstHint) :=
  match t, mt with
  | .Goto bid, .Goto mBid =>
    if mBid == ⟨mkName bid⟩ then some hints else none
  | .Switch val cases fb, .Switch mVal cmap mFb =>
    let expectedCmap := cases.foldl (fun m (k, bid) => (m.insert k ⟨mkName bid⟩).2) SpecMap.empty
    if mFb == ⟨mkName fb⟩ && cmap == expectedCmap then
      checkValueInst T bundle prog tbl env hints val mVal
    else none
  | .Unreachable, .Unreachable => some hints
  | .Intrinsic intr args ret nextOpt, .Intrinsic mIntr mArgs mRet mNextOpt =>
    if mIntr == intr.toMini && mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩) then
      match checkValueListInst T bundle prog tbl env hints args mArgs with
      | some hints' => checkPlaceInstCore T bundle prog tbl env false hints' ret mRet
      | none => none
    else none
  | .Call callee _ args _ (some nb) _, .Goto mNb =>
    if mNb != ⟨mkName nb⟩ then none else
    match resolveCalleeFull? T bundle env callee with
    | .ok .noopDestruct => some hints
    | .ok rc =>
      match args with
      | [.ByValue (.AddrOf _ _)] =>
        if dropCalleeNeedsDrop? T bundle env callee rc == .ok false then some hints else none
      | _ => none
    | .error _ => none
  | .Call callee _ args _ none _, .Unreachable =>
    match resolveCalleeFull? T bundle env callee with
    | .ok .noopDestruct => some hints
    | .ok rc =>
      match args with
      | [.ByValue (.AddrOf _ _)] =>
        if dropCalleeNeedsDrop? T bundle env callee rc == .ok false then some hints else none
      | _ => none
    | .error _ => none
  | .Call callee cc args ret nextOpt unwindOpt, .Call fnVal cc' mArgs mRet mNextOpt mUwOpt =>
    match asFnPtrConst? fnVal with
    | some fnName =>
      if cc' == cc &&
         mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩) &&
         mUwOpt == unwindOpt.map (fun b => ⟨mkName b⟩) &&
         checkCalleeInst T bundle prog tbl env callee (some fnName) then
        match checkArgListInst T bundle prog tbl env hints args mArgs with
        | some hints' => checkPlaceInstCore T bundle prog tbl env false hints' ret mRet
        | none => none
      else none
    | none => none
  | .Drop _ _ callee nextBlock _ _ _ _, .Goto mNb =>
    if mNb != ⟨mkName nextBlock⟩ then none else
    match resolveCalleeFull? T bundle env callee with
    | .ok rc =>
      if dropCalleeNeedsDrop? T bundle env callee rc == .ok false then some hints else none
    | .error _ => none
  | .Drop _ _ callee _ _ _ _ _,
      .Call fnVal .Rust [.ByValue (.AddrOf _ _)] (.Local _) (some _) _ =>
    match asFnPtrConst? fnVal with
    | some fnName =>
      match resolveCalleeFull? T bundle env callee with
      | .ok rc =>
        if dropCalleeNeedsDrop? T bundle env callee rc == .ok true &&
           checkCalleeInst T bundle prog tbl env callee (some fnName) then
          some hints
        else none
      | .error _ => none
    | none => none
  | .CallIndirect fnVal cc args ret nextOpt unwindOpt,
      .Call mFnVal cc' mArgs mRet mNextOpt mUwOpt =>
    if cc' == cc &&
       mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩) &&
       mUwOpt == unwindOpt.map (fun b => ⟨mkName b⟩) then
      match checkValueInst T bundle prog tbl env hints fnVal mFnVal with
      | some hints1 =>
        match checkArgListInst T bundle prog tbl env hints1 args mArgs with
        | some hints2 => checkPlaceInstCore T bundle prog tbl env false hints2 ret mRet
        | none => none
      | none => none
    else none
  | .Return, .Return => some hints
  | .StartUnwind payload ub, .StartUnwind mPay mUb =>
    if mUb == ⟨mkName ub⟩ then
      checkValueInst T bundle prog tbl env hints payload mPay
    else none
  | .StopUnwind nb, .StopUnwind mNb =>
    if mNb == ⟨mkName nb⟩ then some hints else none
  | .ResumeUnwind, .ResumeUnwind => some hints
  | _, _ => none

theorem checkTermInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv} :
    ∀ {hints hints' : List InstHint} {t : PolyTerminator} {mt : Terminator},
      checkTermInst T bundle prog tbl env hints t mt = some hints' →
      TermInst T bundle prog tbl env t mt := by
  intro hints hints' t mt h
  cases t with
  | Goto bid =>
    cases mt with
    | Goto mBid =>
      simp only [checkTermInst] at h; split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; exact TermInst.goto bid
      · cases h
    | _ => simp [checkTermInst] at h
  | Switch val cases fb =>
    cases mt with
    | Switch mVal cmap mFb =>
      simp only [checkTermInst] at h; split at h
      · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rw [hcond.1]
        exact TermInst.switch val cases fb mVal cmap (checkValueInst_sound T h) hcond.2
      · cases h
    | _ => simp [checkTermInst] at h
  | Unreachable => cases mt with | Unreachable => exact TermInst.unreachable | _ => simp [checkTermInst] at h
  | Intrinsic intr args ret nextOpt =>
    cases mt with
    | Intrinsic mIntr mArgs mRet mNextOpt =>
      simp only [checkTermInst] at h; split at h
      · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rw [hcond.1, hcond.2]
        cases hvl : checkValueListInst T bundle prog tbl env hints args mArgs with
        | none => simp [hvl] at h
        | some hints1 =>
          simp only [hvl] at h
          exact TermInst.intrinsic intr args ret nextOpt mArgs mRet
            (valueListInst_iff_listRel.mp (checkValueListInst_sound T hvl)) (checkPlaceInstCore_sound T h)
      · cases h
    | _ => simp [checkTermInst] at h
  | Call callee cc args ret nextOpt unwindOpt =>
    cases mt with
    | Goto mNb =>
      cases nextOpt with
      | none => simp [checkTermInst] at h
      | some nb =>
        simp only [checkTermInst] at h
        by_cases hnb : mNb = ⟨mkName nb⟩
        · subst hnb; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          cases hrc : resolveCalleeFull? T bundle env callee with
          | error _ => simp [hrc] at h
          | ok rc => cases rc with
            | noopDestruct =>
              exact TermInst.callNoopDestruct callee cc args ret (some nb) unwindOpt (.Goto ⟨mkName nb⟩) (CalleeInst.noopDestruct callee hrc) rfl
            | _ =>
              simp only [hrc] at h
              cases args with
              | nil => cases h
              | cons a rest => cases rest with
                | cons _ _ => simp at h
                | nil => cases a with
                  | InPlace _ => cases h
                  | ByValue av => cases av with
                    | AddrOf p ptrTy =>
                      dsimp only at h; split at h
                      · rename_i hnd; exact TermInst.callElidedDestructGoto callee cc [.ByValue (.AddrOf p ptrTy)] ret nb unwindOpt ⟨p, ptrTy, _, rfl, hrc, except_beq_ok hnd⟩
                      · cases h
                    | _ => cases h
        · simp [bne_iff_ne.mpr hnb] at h
    | Unreachable =>
      cases nextOpt with
      | some _ => simp [checkTermInst] at h
      | none =>
        simp only [checkTermInst] at h
        cases hrc : resolveCalleeFull? T bundle env callee with
        | error _ => simp [hrc] at h
        | ok rc => cases rc with
          | noopDestruct =>
            exact TermInst.callNoopDestruct callee cc args ret none unwindOpt .Unreachable (CalleeInst.noopDestruct callee hrc) rfl
          | _ =>
            simp only [hrc] at h
            cases args with
            | nil => cases h
            | cons a rest => cases rest with
              | cons _ _ => simp at h
              | nil => cases a with
                | InPlace _ => cases h
                | ByValue av => cases av with
                  | AddrOf p ptrTy =>
                    dsimp only at h; split at h
                    · rename_i hnd; exact TermInst.callElidedDestructUnreachable callee cc [.ByValue (.AddrOf p ptrTy)] ret unwindOpt ⟨p, ptrTy, _, rfl, hrc, except_beq_ok hnd⟩
                    · cases h
                  | _ => cases h
    | Call fnVal cc' mArgs mRet mNextOpt mUwOpt =>
      unfold checkTermInst at h
      cases hfn : asFnPtrConst? fnVal with
      | none => simp [hfn] at h
      | some fnName =>
        simp only [hfn] at h; rcases asFnPtrConst?_some hfn with rfl; split at h
        · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcal⟩
          cases ha : checkArgListInst T bundle prog tbl env hints args mArgs with
          | none => simp [ha] at h
          | some hints1 =>
            simp only [ha] at h
            exact TermInst.call callee cc' args ret nextOpt unwindOpt fnName mArgs mRet
              (checkCalleeInst_sound T hcal) (checkArgListInst_sound T ha) (checkPlaceInstCore_sound T h)
        · cases h
    | _ => simp [checkTermInst] at h
  | Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads =>
    cases mt with
    | Goto mNb =>
      simp only [checkTermInst] at h
      by_cases hnb : mNb = ⟨mkName nextBlock⟩
      · subst hnb; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        cases hrc : resolveCalleeFull? T bundle env callee with
        | error _ => simp [hrc] at h
        | ok rc =>
          simp only [hrc] at h; split at h
          · rename_i hnd; exact TermInst.dropNoop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads ⟨rc, hrc, except_beq_ok hnd⟩
          · cases h
      · simp [bne_iff_ne.mpr hnb] at h
    | Call fnVal cc' mArgs mRet mNextOpt uwBb? => cases cc' with
      | C => simp [checkTermInst] at h
      | Rust => cases mArgs with
        | nil => simp [checkTermInst] at h
        | cons a rest => cases rest with
          | cons _ _ => simp [checkTermInst] at h
          | nil => cases a with
            | InPlace _ => simp [checkTermInst] at h
            | ByValue v => cases v with
              | AddrOf argPlace rawPtrTy => cases mRet with
                | Local retLoc => cases mNextOpt with
                  | none => simp [checkTermInst] at h
                  | some afterBb =>
                    unfold checkTermInst at h
                    cases hfn : asFnPtrConst? fnVal with
                    | none => simp [hfn] at h
                    | some fnName =>
                      simp only [hfn] at h; rcases asFnPtrConst?_some hfn with rfl
                      cases hrc : resolveCalleeFull? T bundle env callee with
                      | error _ => simp [hrc] at h
                      | ok rc =>
                        simp only [hrc] at h; split at h
                        · rename_i hcond; simp only [Bool.and_eq_true] at hcond
                          exact TermInst.dropCall place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
                            fnName argPlace rawPtrTy retLoc afterBb uwBb? ⟨rc, hrc, except_beq_ok hcond.1⟩ (checkCalleeInst_sound T hcond.2)
                        · cases h
                | _ => simp [checkTermInst] at h
              | _ => simp [checkTermInst] at h
    | _ => simp [checkTermInst] at h
  | CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    cases mt with
    | Call mFnVal cc' mArgs mRet mNextOpt mUwOpt =>
      simp only [checkTermInst] at h; split at h
      · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
        cases hf : checkValueInst T bundle prog tbl env hints fnVal mFnVal with
        | none => simp [hf] at h
        | some hints1 =>
          simp only [hf] at h
          cases ha : checkArgListInst T bundle prog tbl env hints1 args mArgs with
          | none => simp [ha] at h
          | some hints2 =>
            simp only [ha] at h
            exact TermInst.callIndirect fnVal cc' args ret nextOpt unwindOpt mFnVal mArgs mRet
              (checkValueInst_sound T hf) (checkArgListInst_sound T ha) (checkPlaceInstCore_sound T h)
      · cases h
    | _ => simp [checkTermInst] at h
  | Return => cases mt with | Return => exact TermInst.return | _ => simp [checkTermInst] at h
  | StartUnwind payload ub =>
    cases mt with
    | StartUnwind mPay mUb =>
      simp only [checkTermInst] at h; split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; exact TermInst.startUnwind payload ub mPay (checkValueInst_sound T h)
      · cases h
    | _ => simp [checkTermInst] at h
  | StopUnwind nb =>
    cases mt with
    | StopUnwind mNb =>
      simp only [checkTermInst] at h; split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; exact TermInst.stopUnwind nb
      · cases h
    | _ => simp [checkTermInst] at h
  | ResumeUnwind => cases mt with | ResumeUnwind => exact TermInst.resumeUnwind | _ => simp [checkTermInst] at h

/-- Check `BlockInst T bundle prog tbl env fnLocals pbb bb`. -/
def checkBlockInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (fnLocals : SpecMap LocalName Ty)
    (bcert : BlockCert) (pbb : PolyBasicBlock) (bb : BasicBlock) : Bool :=
  (bb.kind == pbb.kind) &&
  match checkStmtListInst T bundle prog tbl env fnLocals bcert.stmtList bcert.hints
      pbb.statements bb.statements with
  | some hints' =>
    (checkTermInst T bundle prog tbl env hints' pbb.terminator bb.terminator).isSome
  | none => false

theorem checkBlockInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {fnLocals : SpecMap LocalName Ty} {bcert : BlockCert}
    {pbb : PolyBasicBlock} {bb : BasicBlock}
    (h : checkBlockInst T bundle prog tbl env fnLocals bcert pbb bb = true) :
    BlockInst T bundle prog tbl env fnLocals pbb bb := by
  unfold checkBlockInst at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hkind, hrest⟩
  cases hss : checkStmtListInst T bundle prog tbl env fnLocals bcert.stmtList bcert.hints
      pbb.statements bb.statements with
  | none => simp [hss] at hrest
  | some hints1 =>
    simp only [hss] at hrest
    obtain ⟨hints2, hterm⟩ := Option.isSome_iff_exists.mp hrest
    exact {
      stmts_ok := checkStmtListInst_sound T hss
      term_ok := checkTermInst_sound T hterm
      kind_eq := hkind
    }

private def checkFunHeader (T : Type) [Target T] (bundle : PolyBundle)
    (pf : PolyFunction) (env : MonoEnv) (mfn : Function) : Bool :=
  (mfn.args == pf.args.map (fun id => ⟨mkName id⟩)) &&
  (mfn.ret == ⟨mkName pf.ret⟩) &&
  (mfn.start == ⟨mkName pf.start⟩) &&
  (mfn.calling_convention == pf.callingConvention) &&
  (mfn.implicit_writes == pf.implicitWrites) &&
  (pf.locals.all fun (lid, pty) =>
    match resolvePoly? T bundle env pty false with
    | .ok rty => mfn.locals.get ⟨mkName lid⟩ == some rty.ty
    | .error _ => false)

private theorem checkFunHeader_sound (T : Type) [Target T]
    {bundle : PolyBundle} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    (h : checkFunHeader T bundle pf env mfn = true) :
    mfn.args = pf.args.map (fun id => ⟨mkName id⟩) ∧
    mfn.ret = ⟨mkName pf.ret⟩ ∧
    mfn.start = ⟨mkName pf.start⟩ ∧
    mfn.calling_convention = pf.callingConvention ∧
    mfn.implicit_writes = pf.implicitWrites ∧
    ∀ lid pty, (lid, pty) ∈ pf.locals → ∃ rty,
      resolvePoly? T bundle env pty false = .ok rty ∧ mfn.locals.get ⟨mkName lid⟩ = some rty.ty := by
  unfold checkFunHeader at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  refine ⟨h1, h2, h3, h4, h5, fun lid pty hmem => ?_⟩
  have hl := h6 (lid, pty) hmem
  dsimp only at hl
  cases hr : resolvePoly? T bundle env pty false with
  | error _ => simp [hr] at hl
  | ok rty => simp only [hr] at hl; exact ⟨rty, rfl, beq_iff_eq.mp hl⟩

/-- Kernel-decidable validator for `StandardFunInst T bundle prog tbl pf env mfn`. -/
def checkStandardFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function)
    (cert : StandardFunInstCert) : Bool :=
  checkFunHeader T bundle pf env mfn &&
  (pf.blocks.all fun (bid, pbb) =>
    match mfn.blocks.get ⟨mkName bid⟩ with
    | some bb => checkBlockInst T bundle prog tbl env mfn.locals (cert.blockCert bid) pbb bb
    | none => false)

theorem checkStandardFunInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {pf : PolyFunction} {env : MonoEnv} {mfn : Function} {cert : StandardFunInstCert}
    (h : checkStandardFunInst T bundle prog tbl pf env mfn cert = true) :
    StandardFunInst T bundle prog tbl pf env mfn := by
  unfold checkStandardFunInst at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases checkFunHeader_sound T h.1 with ⟨hargs, hret, hstart, hcc, hiw, hlocs⟩
  have hblks := h.2
  refine { args_eq := hargs, ret_eq := hret, start_eq := hstart, cc_eq := hcc, iw_eq := hiw,
           locals_ok := hlocs, blocks_ok := fun bid pbb hmem => ?_ }
  have hb := hblks (bid, pbb) hmem; dsimp only at hb
  cases hget : mfn.blocks.get ⟨mkName bid⟩ with
  | none => simp [hget] at hb
  | some bb => simp only [hget] at hb; exact ⟨bb, rfl, checkBlockInst_sound T hb⟩

def mkDropCleanupBlock (retLoc : LocalName) (placeDeads : List Nat) (target : Nat) (kind : BbKind) : BasicBlock :=
  { statements := .StorageDead retLoc :: placeDeads.map (fun l => .StorageDead ⟨mkName l⟩)
    terminator := .Goto ⟨mkName target⟩
    kind := kind }

private def checkDropCleanupBlock (mfn : Function) (bid : BbName) (retLoc : LocalName)
    (placeDeads : List Nat) (target : Nat) (kind : BbKind) : Bool :=
  match mfn.blocks.get bid with
  | some blk =>
    (blk.statements == (.StorageDead retLoc :: placeDeads.map (fun l => .StorageDead ⟨mkName l⟩))) &&
    (blk.terminator == .Goto ⟨mkName target⟩) && (blk.kind == kind)
  | none => false

private theorem checkDropCleanupBlock_sound {mfn : Function} {bid : BbName} {retLoc : LocalName}
    {placeDeads : List Nat} {target : Nat} {kind : BbKind}
    (h : checkDropCleanupBlock mfn bid retLoc placeDeads target kind = true) :
    mfn.blocks.get bid = some (mkDropCleanupBlock retLoc placeDeads target kind) := by
  unfold checkDropCleanupBlock at h; unfold mkDropCleanupBlock
  cases hget : mfn.blocks.get bid with
  | none => simp [hget] at h
  | some blk =>
    simp only [hget, Bool.and_eq_true, beq_iff_eq] at h
    cases blk; simp only at h; rw [h.1.1, h.1.2, h.2]

def dropUnwindOk (pf : PolyFunction) (mfn : Function) (blkKind : BbKind)
    (retLoc : LocalName) (placeDeads : List Nat) (unwindBlock : Option Nat) (uwBb? : Option BbName) : Prop :=
  match unwindBlock, uwBb? with
  | none, none => True
  | some u, some uwBb => mfn.blocks.get uwBb = some (mkDropCleanupBlock retLoc placeDeads u (dropUnwindBbKind pf blkKind u))
  | _, _ => False

def isPolyDropTerm : PolyTerminator → Bool
  | .Drop .. => true
  | _ => false

/-- `.Drop`-aware superset of `BlockInst` constraining synthetic `.StorageLive`/`.PlaceMention`/
    `.StorageDead` statements and `afterBb` / `uwBb` blocks (`[P0-2]`, `[P1-1]`). -/
inductive AstBlockInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function)
    (pbb : PolyBasicBlock) (bb : BasicBlock) : Prop where
  | standard : isPolyDropTerm pbb.terminator = false →
      BlockInst T bundle prog tbl env mfn.locals pbb bb →
      AstBlockInst T bundle prog tbl pf env mfn pbb bb
  | dropNoop (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (stmtPrefix : List Statement) (mPlace : PlaceExpr) :
      pbb.terminator = .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads →
      (∃ resolvedCallee, resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDropTotal? T bundle env callee resolvedCallee = .ok false) →
      PlaceInstCore T bundle prog tbl env true place mPlace →
      StmtListInst T bundle prog tbl env mfn.locals pbb.statements stmtPrefix →
      bb.statements = stmtPrefix ++ (.PlaceMention mPlace :: placeDeads.map (fun l => .StorageDead ⟨mkName l⟩)) →
      bb.terminator = .Goto ⟨mkName nextBlock⟩ →
      bb.kind = pbb.kind →
      AstBlockInst T bundle prog tbl pf env mfn pbb bb
  | dropCall (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (fnName : FnName) (argPlace : PlaceExpr) (mk : PointerMetaKind)
      (retLoc : LocalName) (afterBb : BbName) (uwBb? : Option BbName)
      (stmtPrefix : List Statement) :
      pbb.terminator = .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads →
      (∃ resolvedCallee, resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDropTotal? T bundle env callee resolvedCallee = .ok true) →
      dropNeedsStage? T bundle env ty packAlign? = .ok false →
      CalleeInst T bundle prog tbl env callee (some fnName) →
      PlaceInstCore T bundle prog tbl env true place argPlace →
      resolveMetaKind? T bundle env ty = .ok mk →
      StmtListInst T bundle prog tbl env mfn.locals pbb.statements stmtPrefix →
      bb.statements = stmtPrefix ++ [.StorageLive retLoc] →
      mfn.locals.get retLoc = some MiniRust.Poly.unitTy →
      (∀ lid pty, (lid, pty) ∈ pf.locals → (⟨mkName lid⟩ : LocalName) ≠ retLoc) →
      bb.terminator = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
        [.ByValue (.AddrOf argPlace (.Raw mk))] (.Local retLoc) (some afterBb) uwBb? →
      bb.kind = pbb.kind →
      mfn.blocks.get afterBb = some (mkDropCleanupBlock retLoc placeDeads nextBlock pbb.kind) →
      dropUnwindOk pf mfn pbb.kind retLoc placeDeads unwindBlock uwBb? →
      AstBlockInst T bundle prog tbl pf env mfn pbb bb

/-- `.Drop`-aware superset of `StandardFunInst` (`[P0-2]`, `[P1-1]`). -/
structure AstFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (fn : Function) : Prop where
  args_eq   : fn.args = pf.args.map (fun id => ⟨mkName id⟩)
  ret_eq    : fn.ret = ⟨mkName pf.ret⟩
  start_eq  : fn.start = ⟨mkName pf.start⟩
  cc_eq     : fn.calling_convention = pf.callingConvention
  iw_eq     : fn.implicit_writes = pf.implicitWrites
  locals_ok : ∀ (lid : Nat) (pty : PolyTyId), (lid, pty) ∈ pf.locals → ∃ rty,
    resolvePoly? T bundle env pty false = .ok rty ∧ fn.locals.get ⟨mkName lid⟩ = some rty.ty
  blocks_ok : ∀ (bid : Nat) (pbb : PolyBasicBlock), (bid, pbb) ∈ pf.blocks → ∃ bb,
    fn.blocks.get ⟨mkName bid⟩ = some bb ∧ AstBlockInst T bundle prog tbl pf env fn pbb bb

theorem Poly.BlockInst.toAstBlockInst {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    {pbb : PolyBasicBlock} {bb : BasicBlock} (hno : isPolyDropTerm pbb.terminator = false)
    (h : BlockInst T bundle prog tbl env mfn.locals pbb bb) :
    AstBlockInst T bundle prog tbl pf env mfn pbb bb := AstBlockInst.standard hno h

theorem Poly.StandardFunInst.toAstFunInst {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    (hno : ∀ bid pbb, (bid, pbb) ∈ pf.blocks → isPolyDropTerm pbb.terminator = false)
    (h : StandardFunInst T bundle prog tbl pf env mfn) : AstFunInst T bundle prog tbl pf env mfn :=
  { args_eq := h.args_eq, ret_eq := h.ret_eq, start_eq := h.start_eq, cc_eq := h.cc_eq, iw_eq := h.iw_eq
    locals_ok := h.locals_ok, blocks_ok := fun bid pbb hm =>
      let ⟨bb, hget, hb⟩ := h.blocks_ok bid pbb hm; ⟨bb, hget, hb.toAstBlockInst (hno bid pbb hm)⟩ }

theorem AstFunInst.toStandardFunInst_of_noDrop {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function} (h : AstFunInst T bundle prog tbl pf env mfn)
    (hno : ∀ bid pbb, (bid, pbb) ∈ pf.blocks → ∀ place ty callee nb uw pa ps pd,
      pbb.terminator ≠ .Drop place ty callee nb uw pa ps pd) :
    StandardFunInst T bundle prog tbl pf env mfn :=
  { args_eq := h.args_eq, ret_eq := h.ret_eq, start_eq := h.start_eq, cc_eq := h.cc_eq, iw_eq := h.iw_eq
    locals_ok := h.locals_ok
    blocks_ok := fun bid pbb hm => let ⟨bb, hget, hb⟩ := h.blocks_ok bid pbb hm; ⟨bb, hget, match hb with
      | .standard _ hblk => hblk
      | .dropNoop _ _ _ _ _ _ _ _ _ _ ht .. => absurd ht (hno bid pbb hm _ _ _ _ _ _ _ _)
      | .dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht .. => absurd ht (hno bid pbb hm _ _ _ _ _ _ _ _)⟩ }

private def asDropCallTerm? : Terminator →
    Option (FnName × PlaceExpr × PointerMetaKind × LocalName × BbName × Option BbName)
  | .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
      [.ByValue (.AddrOf argPlace (.Raw mk))] (.Local retLoc) (some afterBb) uwBb? =>
    some (fnName, argPlace, mk, retLoc, afterBb, uwBb?)
  | _ => none

private theorem asDropCallTerm?_some {t : Terminator} {fnName : FnName} {argPlace : PlaceExpr}
    {mk : PointerMetaKind} {retLoc : LocalName} {afterBb : BbName} {uwBb? : Option BbName}
    (h : asDropCallTerm? t = some (fnName, argPlace, mk, retLoc, afterBb, uwBb?)) :
    t = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
      [.ByValue (.AddrOf argPlace (.Raw mk))] (.Local retLoc) (some afterBb) uwBb? := by
  cases t with
  | Call fnVal cc args ret nextOpt uwBb? =>
    cases fnVal with
    | Constant k pt => cases k with
      | FnPointer _ => cases pt with
        | Ptr pty => cases pty with
          | FnPtr => cases cc with
            | Rust => cases args with
              | cons a rest => cases rest with
                | nil => cases a with
                  | ByValue av => cases av with
                    | AddrOf _ rpt => cases rpt with
                      | Raw _ => cases ret with
                        | Local _ => cases nextOpt with
                          | some _ => simp only [asDropCallTerm?, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
                          | none => simp [asDropCallTerm?] at h
                        | _ => simp [asDropCallTerm?] at h
                      | _ => simp [asDropCallTerm?] at h
                    | _ => simp [asDropCallTerm?] at h
                  | _ => simp [asDropCallTerm?] at h
                | _ => simp [asDropCallTerm?] at h
              | _ => simp [asDropCallTerm?] at h
            | _ => simp [asDropCallTerm?] at h
          | _ => simp [asDropCallTerm?] at h
        | _ => simp [asDropCallTerm?] at h
      | _ => simp [asDropCallTerm?] at h
    | _ => simp [asDropCallTerm?] at h
  | _ => simp [asDropCallTerm?] at h

/-- Check `AstBlockInst T bundle prog tbl pf env mfn pbb bb`. -/
def checkAstBlockInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function)
    (bcert : BlockCert) (pbb : PolyBasicBlock) (bb : BasicBlock) : Bool :=
  match pbb.terminator with
  | .Drop place ty callee nextBlock unwindBlock packAlign? _ placeDeads =>
    (bb.kind == pbb.kind) &&
    let deadStmts := placeDeads.map (fun l => Statement.StorageDead ⟨mkName l⟩)
    match resolveCalleeFull? T bundle env callee with
    | .ok rc =>
      match dropCalleeNeedsDropTotal? T bundle env callee rc with
      | .ok false =>
        (bb.terminator == .Goto ⟨mkName nextBlock⟩) &&
        if bb.statements.length < deadStmts.length + 1 then false
        else
          let prefixLen := bb.statements.length - (deadStmts.length + 1)
          match bb.statements.drop prefixLen with
          | .PlaceMention mPlace :: actualDeads =>
            (actualDeads == deadStmts) &&
            match checkStmtListInst T bundle prog tbl env mfn.locals bcert.stmtList bcert.hints
                pbb.statements (bb.statements.take prefixLen) with
            | some hints' => (checkPlaceInstCore T bundle prog tbl env true hints' place mPlace).isSome
            | none => false
          | _ => false
      | .ok true =>
        (dropNeedsStage? T bundle env ty packAlign? == .ok false) &&
        match asDropCallTerm? bb.terminator with
        | some (fnName, argPlace, mk, retLoc, afterBb, uwBb?) =>
          checkCalleeInst T bundle prog tbl env callee (some fnName) &&
          (resolveMetaKind? T bundle env ty == .ok mk) &&
          (mfn.locals.get retLoc == some MiniRust.Poly.unitTy) &&
          (pf.locals.all fun (lid, _) => (⟨mkName lid⟩ : LocalName) != retLoc) &&
          if bb.statements.length < 1 then false
          else
            let prefixLen := bb.statements.length - 1
            (bb.statements.drop prefixLen == [.StorageLive retLoc]) &&
            (match checkStmtListInst T bundle prog tbl env mfn.locals bcert.stmtList bcert.hints
                pbb.statements (bb.statements.take prefixLen) with
             | some hints' => (checkPlaceInstCore T bundle prog tbl env true hints' place argPlace).isSome
             | none => false) &&
            checkDropCleanupBlock mfn afterBb retLoc placeDeads nextBlock pbb.kind &&
            (match unwindBlock, uwBb? with
             | none, none => true
             | some u, some uwBb => checkDropCleanupBlock mfn uwBb retLoc placeDeads u (dropUnwindBbKind pf pbb.kind u)
             | _, _ => false)
        | none => false
      | .error _ => false
    | .error _ => false
  | _ => checkBlockInst T bundle prog tbl env mfn.locals bcert pbb bb

private theorem checkAstBlockInst_drop_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {mfn : Function}
    {bcert : BlockCert} {pbb : PolyBasicBlock} {bb : BasicBlock} {place : PolyPlaceExpr} {ty : PolyTyId}
    {callee : PolyCallee} {nextBlock : Nat} {unwindBlock packAlign? : Option Nat}
    {packedSub? : Option (PolyPlaceExpr × Nat × Nat)} {placeDeads : List Nat}
    (hterm : pbb.terminator = .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads)
    (h : checkAstBlockInst T bundle prog tbl pf env mfn bcert pbb bb = true) :
    AstBlockInst T bundle prog tbl pf env mfn pbb bb := by
  unfold checkAstBlockInst at h; rw [hterm] at h; dsimp only at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨hkind, hrest⟩; have hkind' : bb.kind = pbb.kind := beq_iff_eq.mp hkind
  cases hrc : resolveCalleeFull? T bundle env callee with
  | error _ => simp [hrc] at hrest
  | ok rc =>
    simp only [hrc] at hrest
    cases hnd : dropCalleeNeedsDropTotal? T bundle env callee rc with
    | error _ => simp [hnd] at hrest
    | ok b => cases b with
      | false =>
        simp only [hnd, List.length_map] at hrest
        let deadStmts := placeDeads.map (fun l => Statement.StorageDead ⟨mkName l⟩)
        by_cases hlen : bb.statements.length < placeDeads.length + 1
        · simp only [hlen, ↓reduceIte, Bool.and_eq_true, Bool.false_eq_true, and_false] at hrest
        · simp only [hlen, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
          rcases hrest with ⟨hgoto, hdrop⟩
          let prefixLen := bb.statements.length - (placeDeads.length + 1)
          cases htail : bb.statements.drop prefixLen with
          | nil => simp [prefixLen, htail] at hdrop
          | cons hd tl => cases hd with
            | PlaceMention mPlace =>
              simp only [prefixLen] at htail; simp only [htail, Bool.and_eq_true, beq_iff_eq] at hdrop
              rcases hdrop with ⟨htl, hst⟩
              cases hss : checkStmtListInst T bundle prog tbl env mfn.locals bcert.stmtList bcert.hints pbb.statements (bb.statements.take prefixLen) with
              | none => simp [prefixLen, hss] at hst
              | some _ =>
                simp only [prefixLen, hss] at hst; obtain ⟨_, hp⟩ := Option.isSome_iff_exists.mp hst
                have hstmts : bb.statements = bb.statements.take prefixLen ++ (.PlaceMention mPlace :: deadStmts) := by
                  dsimp only [deadStmts]; rw [← htl, ← htail]; exact (List.take_append_drop prefixLen bb.statements).symm
                exact AstBlockInst.dropNoop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
                  (bb.statements.take prefixLen) mPlace hterm ⟨rc, hrc, hnd⟩
                  (checkPlaceInstCore_sound T hp) (checkStmtListInst_sound T hss) hstmts hgoto hkind'
            | _ => simp [prefixLen, htail] at hdrop
      | true =>
        simp only [hnd] at hrest
        cases hdc : asDropCallTerm? bb.terminator with
        | none => simp [hdc] at hrest
        | some dc =>
          rcases dc with ⟨fnName, argPlace, mk, retLoc, afterBb, uwBb?⟩
          simp only [hdc, Bool.and_eq_true] at hrest
          rcases hrest with ⟨hns, ⟨⟨⟨⟨hcal, hmk⟩, hrloc⟩, hfresh⟩, hbody⟩⟩
          by_cases hlen : bb.statements.length < 1
          · simp [hlen] at hbody
          · simp only [hlen, ↓reduceIte, Bool.and_eq_true] at hbody
            rcases hbody with ⟨⟨⟨hdrop, hss⟩, hafter⟩, huw⟩
            let prefixLen := bb.statements.length - 1
            have hstmts : bb.statements = bb.statements.take prefixLen ++ [.StorageLive retLoc] := by
              rw [← beq_iff_eq.mp hdrop]; exact (List.take_append_drop prefixLen bb.statements).symm
            cases hsl : checkStmtListInst T bundle prog tbl env mfn.locals bcert.stmtList bcert.hints pbb.statements (bb.statements.take prefixLen) with
            | none => simp [prefixLen, hsl] at hss
            | some _ =>
              simp only [prefixLen, hsl] at hss; obtain ⟨_, hp⟩ := Option.isSome_iff_exists.mp hss
              have huw' : dropUnwindOk pf mfn pbb.kind retLoc placeDeads unwindBlock uwBb? := by
                unfold dropUnwindOk; cases unwindBlock with
                | none => cases uwBb? with | none => trivial | some _ => simp at huw
                | some _ => cases uwBb? with | none => simp at huw | some _ => exact checkDropCleanupBlock_sound huw
              have hfresh' : ∀ lid pty, (lid, pty) ∈ pf.locals → (⟨mkName lid⟩ : LocalName) ≠ retLoc :=
                fun lid pty hm => bne_iff_ne.mp (List.all_eq_true.mp hfresh (lid, pty) hm)
              exact AstBlockInst.dropCall place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
                fnName argPlace mk retLoc afterBb uwBb? (bb.statements.take prefixLen) hterm ⟨rc, hrc, hnd⟩
                (except_beq_ok hns) (checkCalleeInst_sound T hcal) (checkPlaceInstCore_sound T hp) (except_beq_ok hmk)
                (checkStmtListInst_sound T hsl) hstmts (beq_iff_eq.mp hrloc) hfresh'
                (asDropCallTerm?_some hdc) hkind' (checkDropCleanupBlock_sound hafter) huw'

theorem checkAstBlockInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {pf : PolyFunction} {env : MonoEnv} {mfn : Function} {bcert : BlockCert}
    {pbb : PolyBasicBlock} {bb : BasicBlock}
    (h : checkAstBlockInst T bundle prog tbl pf env mfn bcert pbb bb = true) :
    AstBlockInst T bundle prog tbl pf env mfn pbb bb := by
  cases ht : pbb.terminator with
  | Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads =>
    exact checkAstBlockInst_drop_sound T ht h
  | Goto _ | Switch _ _ _ | Unreachable | Intrinsic _ _ _ _ | Call _ _ _ _ _ _
  | CallIndirect _ _ _ _ _ _ | Return | StartUnwind _ _ | StopUnwind _ | ResumeUnwind =>
    unfold checkAstBlockInst at h; rw [ht] at h
    exact AstBlockInst.standard (by rw [ht]; rfl) (checkBlockInst_sound T h)

/-- Kernel-decidable `.Drop`-aware validator for `AstFunInst` (`[P0-2]`, `[P1-1]`). -/
def checkAstFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function)
    (cert : StandardFunInstCert) : Bool :=
  checkFunHeader T bundle pf env mfn &&
  (pf.blocks.all fun (bid, pbb) =>
    match mfn.blocks.get ⟨mkName bid⟩ with
    | some bb => checkAstBlockInst T bundle prog tbl pf env mfn (cert.blockCert bid) pbb bb
    | none => false)

theorem checkAstFunInst_sound (T : Type) [Target T]
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {pf : PolyFunction} {env : MonoEnv} {mfn : Function} {cert : StandardFunInstCert}
    (h : checkAstFunInst T bundle prog tbl pf env mfn cert = true) :
    AstFunInst T bundle prog tbl pf env mfn := by
  unfold checkAstFunInst at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases checkFunHeader_sound T h.1 with ⟨hargs, hret, hstart, hcc, hiw, hlocs⟩
  have hblks := h.2
  refine { args_eq := hargs, ret_eq := hret, start_eq := hstart, cc_eq := hcc, iw_eq := hiw,
           locals_ok := hlocs, blocks_ok := fun bid pbb hmem => ?_ }
  have hb := hblks (bid, pbb) hmem; dsimp only at hb
  cases hget : mfn.blocks.get ⟨mkName bid⟩ with
  | none => simp [hget] at hb
  | some bb => simp only [hget] at hb; exact ⟨bb, rfl, checkAstBlockInst_sound T hb⟩

end Checkers

/-! ## Section 4: Total Table & Certificate Synthesizers -/

section Synthesizers

private def traitConstGlobal? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (trId : TraitRefId) (cid : Nat) : Option (List ResolvedTy × PolyGlobalDecl) := do
  let .Impl implId implTys _ _ ← (resolveTraitRef? T bundle env trId).toOption | none
  let timpl ← (findTraitImpl? bundle implId).toOption
  let gref ← timpl.consts.find? (fun p => p.1 == cid)
  let g ← bundle.globals.find? (·.id == gref.2.declId)
  return (implTys, g)

private def polyConstShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (c : PolyConst) (mv : ValueExpr) : Bool :=
  match c, mv with
  | .Bool b, .Constant (.Bool b') .Bool => b == b'
  | .Int v _, .Constant (.Int v') _ | .Int v _, .UnOp (.Cast (.Transmute (.PatternedPrim _ _))) (.Constant (.Int v') (.Int _)) => v == v'
  | .Var 0 vid, .Constant (.Bool b') .Bool => env.constArgs[vid]?.map (· != 0) == some b'
  | .Var 0 vid, .Constant (.Int n') _ | .Var 0 vid, .UnOp (.Cast (.Transmute (.PatternedPrim _ _))) (.Constant (.Int n') (.Int _)) => env.constArgs[vid]? == some n'
  | .SizeOf pty, .Constant (.Int sz') _ => resolveConstInt? T bundle env (.SizeOf pty) == .ok sz'
  | .AlignOf pty, .Constant (.Int al') _ => resolveConstInt? T bundle env (.AlignOf pty) == .ok al'
  | .OffsetOf a v f, .Constant (.Int off') _ => resolveConstInt? T bundle env (.OffsetOf a v f) == .ok off'
  | .PtrNoProvenance addr, .Constant (.PointerWithoutProvenance addr') _ => addr == addr'
  | .FnPtr .., .Constant (.FnPointer _) _ | .TraitFnPtr .., .Constant (.FnPointer _) _
  | .VTablePtr .., .Constant (.VTablePointer _) _ | .TraitVTablePtr .., .Constant (.VTablePointer _) _ => true
  | .GlobalRef declId _ _, .Load (.Deref ptr _) =>
    match asRawNoneGlobalPtr? ptr with | some (gName, off) => off == Size.ZERO && gName == ⟨mkName declId⟩ | none => false
  | .TraitConst trId cid, .Constant (.Bool b') .Bool =>
    match traitConstGlobal? T bundle env trId cid with
    | some (implTys, g) => (g.bytes == none) && !g.isLocal && g.isStdSizedTypeProp && (evalSizedTypePropInt? T g.name implTys .Bool).map (· != 0) == some b'
    | none => false
  | .TraitConst trId cid, .Constant (.Int n') ty' =>
    match traitConstGlobal? T bundle env trId cid with
    | some (implTys, g) => (g.bytes == none) && !g.isLocal && g.isStdSizedTypeProp && evalSizedTypePropInt? T g.name implTys ty' == some n'
    | none => false
  | .TraitConst trId cid, .Load (.Deref ptr _) =>
    match asRawNoneGlobalPtr? ptr, traitConstGlobal? T bundle env trId cid with
    | some (gName, off), some (_, g) => off == Size.ZERO && gName == ⟨mkName g.id⟩
    | _, _ => false
  | _, _ => false

private def polyUnOpShapeMatches (op : PolyUnOp) (mv : ValueExpr) : Bool :=
  match op, mv with
  | .Int iop, .UnOp (.Int miop) _ => iop == miop
  | .BoolNot, .BinOp (.Rel .Eq) _ (.Constant (.Bool false) .Bool) => true
  | .Cast (.IntToInt it), .UnOp (.Cast (.IntToInt mit)) _ => it == mit
  | .Cast (.Transmute _), .UnOp (.Cast (.Transmute _)) _
  | .Cast (.RawPtrCast _ _), .UnOp .GetThinPointer _ | .Cast (.RawPtrCast _ _), .UnOp (.Cast (.Transmute _)) _
  | .GetThinPointer, .UnOp .GetThinPointer _ | .GetMetadata, .UnOp .GetMetadata _
  | .GetUserMetadata _, .UnOp (.Cast (.Transmute _)) (.UnOp .GetMetadata _) | .GetUserMetadata _, .UnOp .GetMetadata _
  | .ComputeSize _, .UnOp (.ComputeSize _) _ | .ComputeAlign _, .UnOp (.ComputeAlign _) _ => true
  | .VTableMethodLookup mid, .UnOp (.VTableMethodLookup mmid) _ => mmid == ⟨mkName mid⟩
  | _, _ => false

private def polyBinOpShapeMatches (op : PolyBinOp) (mv : ValueExpr) : Bool :=
  match op, mv with
  | .Int iop, .BinOp (.Int miop) _ _ => iop == miop
  | .IntWithOverflow iop, .BinOp (.IntWithOverflow miop) _ _ => iop == miop
  | .BoolXor, .BinOp (.Rel .Ne) _ _ | .BoolBitAnd, .UnOp (.Cast (.Transmute .Bool)) (.BinOp (.Int .BitAnd) _ _)
  | .BoolBitOr, .UnOp (.Cast (.Transmute .Bool)) (.BinOp (.Int .BitOr) _ _) | .ConstructWidePointer _ _, .BinOp (.ConstructWidePointer _) _ _ => true
  | .Rel rop, .BinOp (.Rel mrop) _ _ => rop == mrop
  | .PtrOffset ib, .BinOp (.PtrOffset mib) _ _ => ib == mib
  | .PtrOffsetFrom ib nn, .BinOp (.PtrOffsetFrom mib mnn) _ _ => ib == mib && nn == mnn
  | _, _ => false

mutual
  private def polyPlaceShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (mp : PlaceExpr) : Bool :=
    match p, mp with
    | .Local id, .Local mId => mId == ⟨mkName id⟩
    | .Global declId _ _, .Deref (.Constant (.GlobalPointer { name := gName, offset := off }) (.Ptr (.Raw .None))) _ => off == Size.ZERO && gName == ⟨mkName declId⟩
    | .Global declId _ _, .Deref (.BinOp (.ConstructWidePointer _) (.Constant (.GlobalPointer { name := gName, offset := off }) (.Ptr (.Raw .None))) _) _ => off == Size.ZERO && gName == ⟨mkName declId⟩
    | .Deref op _, .Deref mOp _ => polyValueShapeMatches T bundle env op mOp
    | .Field root f, .Field mRoot mf => mf == Int.ofNat f && polyPlaceShapeMatches T bundle env root mRoot
    | .Index root idx, .Index mRoot mIdx => polyPlaceShapeMatches T bundle env root mRoot && polyValueShapeMatches T bundle env idx mIdx
    | .Downcast root adtId vIdx, .Downcast mRoot disc => variantDiscriminant? bundle adtId vIdx == .ok disc && polyPlaceShapeMatches T bundle env root mRoot
    | _, _ => false
  termination_by sizeOf p

  private def polyValueListShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (mvs : List ValueExpr) : Bool :=
    match vs, mvs with
    | [], [] => true
    | v :: vs', mv :: mvs' => polyValueShapeMatches T bundle env v mv && polyValueListShapeMatches T bundle env vs' mvs'
    | _, _ => false
  termination_by sizeOf vs

  private def polyValueShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (mv : ValueExpr) : Bool :=
    match v with
    | .Constant c _ => match c, mv with
      | .Int disc _, .Variant disc' (.Tuple [] _) (.Enum ..) => disc == disc'
      | .Var 0 vid, .Variant disc (.Tuple [] _) (.Enum ..) => env.constArgs[vid]? == some disc
      | .Int _ _, .Tuple [] (.Tuple [] _ _) | .Var _ _, .Tuple [] (.Tuple [] _ _) => true
      | _, _ => polyConstShapeMatches T bundle env c mv
    | .Tuple elems _ => match mv with | .Tuple mElems _ => polyValueListShapeMatches T bundle env elems mElems | _ => false
    | .Repeat val count _ => match mv, resolveConstInt? T bundle env count with
      | .Tuple mElems _, .ok n => if n < 0 then false else if n == 0 then mElems.isEmpty else match mElems with | mVal :: _ => mElems.length == n.toNat && polyValueShapeMatches T bundle env val mVal | [] => false
      | _, _ => false
    | .Union field expr _ => match mv with | .Union mf mExpr _ => mf == Int.ofNat field && polyValueShapeMatches T bundle env expr mExpr | _ => false
    | .Variant adtId vIdx data _ => match mv with
      | .Variant disc mData _ =>
        if variantDiscriminant? bundle adtId vIdx != .ok disc then false
        else match hdt : polyValAsTuple? data with
          | some (elems, _) => match mData with
            | .Tuple mElems _ => have : sizeOf elems < sizeOf data := polyValAsTuple?_sizeOf hdt; polyValueListShapeMatches T bundle env elems mElems
            | _ => false
          | none => polyValueShapeMatches T bundle env data mData
      | _ => false
    | .GetDiscriminant place placeTy? => match mv with
      | .GetDiscriminant mPlace => polyPlaceShapeMatches T bundle env place mPlace
      | .Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }) => placeTy?.isSome | _ => false
    | .Load place => match mv with | .Load mp => polyPlaceShapeMatches T bundle env place mp | _ => false
    | .AddrOf target _ => match mv with | .AddrOf mt _ => polyPlaceShapeMatches T bundle env target mt | _ => false
    | .UnOp op operand => polyUnOpShapeMatches op mv && match extractUnOpOperand? op mv with | some mOp => polyValueShapeMatches T bundle env operand mOp | none => false
    | .BinOp op left right => polyBinOpShapeMatches op mv && match extractBinOpOperands? T bundle env op mv with | some (mL, mR) => polyValueShapeMatches T bundle env left mL && polyValueShapeMatches T bundle env right mR | none => false
    | .SizeOf pty => match mv with | .Constant (.Int sz) (.Int it) => it == IntType.usizeTy T && resolveConstInt? T bundle env (.SizeOf pty) == .ok sz | _ => false
    | .AlignOf pty => match mv with | .Constant (.Int al) (.Int it) => it == IntType.usizeTy T && resolveConstInt? T bundle env (.AlignOf pty) == .ok al | _ => false
  termination_by sizeOf v
end

private def polyArgListShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    List PolyArgumentExpr → List ArgumentExpr → Bool
  | [], [] => true
  | .ByValue v :: as', .ByValue mv :: mas' => polyValueShapeMatches T bundle env v mv && polyArgListShapeMatches T bundle env as' mas'
  | .InPlace p :: as', .InPlace mp :: mas' => polyPlaceShapeMatches T bundle env p mp && polyArgListShapeMatches T bundle env as' mas'
  | _, _ => false

private def polyStmtShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) : PolyStatement → Statement → Bool
  | .Assign d src, .Assign md mSrc => polyPlaceShapeMatches T bundle env d md && polyValueShapeMatches T bundle env src mSrc
  | .PlaceMention p, .PlaceMention mp | .Deinit p, .Deinit mp => polyPlaceShapeMatches T bundle env p mp
  | .Validate p fe, .Validate mp fe' => fe == fe' && polyPlaceShapeMatches T bundle env p mp
  | .SetDiscriminant d adtId vIdx, .SetDiscriminant md disc => variantDiscriminant? bundle adtId vIdx == .ok disc && polyPlaceShapeMatches T bundle env d md
  | .StorageLive l, .StorageLive ml | .StorageDead l, .StorageDead ml => ml == ⟨mkName l⟩
  | _, _ => false

private def polyStmtsShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (fnLocals : SpecMap LocalName Ty) : List PolyStatement → List Statement → Bool
  | [], [] => true
  | .Validate (.Local lid) false :: ss, mss =>
    if canSkipValidate fnLocals lid then
      match mss with
      | .Validate (.Local mLid) false :: mss' =>
        if mLid == ⟨mkName lid⟩ then polyStmtsShapeMatches T bundle env fnLocals ss mss'
        else polyStmtsShapeMatches T bundle env fnLocals ss mss
      | _ => polyStmtsShapeMatches T bundle env fnLocals ss mss
    else match mss with
      | .Validate (.Local mLid) false :: mss' => mLid == ⟨mkName lid⟩ && polyStmtsShapeMatches T bundle env fnLocals ss mss'
      | _ => false
  | s :: ss, ms :: mss' => polyStmtShapeMatches T bundle env s ms && polyStmtsShapeMatches T bundle env fnLocals ss mss'
  | _, _ => false

private def polyTermShapeMatches (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) : PolyTerminator → Terminator → Bool
  | .Goto bid, .Goto mBid | .StopUnwind bid, .StopUnwind mBid => mBid == ⟨mkName bid⟩
  | .Switch val cases fb, .Switch mVal cmap mFb =>
    mFb == ⟨mkName fb⟩ && cmap == cases.foldl (fun m (k, bid) => (m.insert k ⟨mkName bid⟩).2) SpecMap.empty && polyValueShapeMatches T bundle env val mVal
  | .Unreachable, .Unreachable | .Return, .Return | .ResumeUnwind, .ResumeUnwind => true
  | .Intrinsic intr args ret nextOpt, .Intrinsic mIntr mArgs mRet mNextOpt =>
    mIntr == intr.toMini && polyValueListShapeMatches T bundle env args mArgs && polyPlaceShapeMatches T bundle env ret mRet && mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩)
  | .Call _ _ _ _ (some nb) _, .Goto mNb => mNb == ⟨mkName nb⟩
  | .Call _ _ _ _ none _, .Unreachable => true
  | .Call _ cc args ret nextOpt uwOpt, .Call _ cc' mArgs mRet mNextOpt mUwOpt =>
    cc' == cc && polyArgListShapeMatches T bundle env args mArgs && polyPlaceShapeMatches T bundle env ret mRet &&
    mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩) && mUwOpt == uwOpt.map (fun b => ⟨mkName b⟩)
  | .CallIndirect fnVal cc args ret nextOpt uwOpt, .Call mFnVal cc' mArgs mRet mNextOpt mUwOpt =>
    cc' == cc && polyValueShapeMatches T bundle env fnVal mFnVal && polyArgListShapeMatches T bundle env args mArgs &&
    polyPlaceShapeMatches T bundle env ret mRet && mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩) && mUwOpt == uwOpt.map (fun b => ⟨mkName b⟩)
  | .StartUnwind pay ub, .StartUnwind mPay mUb => mUb == ⟨mkName ub⟩ && polyValueShapeMatches T bundle env pay mPay
  | _, _ => false

private def polyBlockMatchesMonoBlock (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (mfn : Function) (pbb : PolyBasicBlock) (bb : BasicBlock) : Bool :=
  (bb.kind == pbb.kind) &&
  match pbb.terminator with
  | .Drop place _ _ nextBlock unwindBlock _ _ placeDeads =>
    let deadStmts := placeDeads.map (fun l => Statement.StorageDead ⟨mkName l⟩)
    match bb.terminator with
    | .Goto mNb =>
      (mNb == ⟨mkName nextBlock⟩) &&
      if bb.statements.length < placeDeads.length + 1 then false
      else let prefixLen := bb.statements.length - (placeDeads.length + 1)
        match bb.statements.drop prefixLen with
        | .PlaceMention mPlace :: actualDeads =>
          (actualDeads == deadStmts) && polyPlaceShapeMatches T bundle env place mPlace &&
          polyStmtsShapeMatches T bundle env mfn.locals pbb.statements (bb.statements.take prefixLen)
        | _ => false
    | .Call _ _ _ _ .. =>
      match asDropCallTerm? bb.terminator with
      | some (_, argPlace, _, retLoc, afterBb, uwBb?) =>
        if bb.statements.length < 1 then false
        else let prefixLen := bb.statements.length - 1
          (bb.statements.drop prefixLen == [.StorageLive retLoc]) && (mfn.locals.get retLoc == some MiniRust.Poly.unitTy) &&
          polyPlaceShapeMatches T bundle env place argPlace &&
          polyStmtsShapeMatches T bundle env mfn.locals pbb.statements (bb.statements.take prefixLen) &&
          checkDropCleanupBlock mfn afterBb retLoc placeDeads nextBlock pbb.kind && (unwindBlock.isSome == uwBb?.isSome)
      | none => false
    | _ => false
  | _ => polyStmtsShapeMatches T bundle env mfn.locals pbb.statements bb.statements && polyTermShapeMatches T bundle env pbb.terminator bb.terminator

private def polyFunMatchesMonoFn (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) (pf : PolyFunction) (mfn : Function) : Bool :=
  (mfn.args == pf.args.map (fun id => ⟨mkName id⟩)) && (mfn.ret == ⟨mkName pf.ret⟩) &&
  (mfn.calling_convention == pf.callingConvention) && (mfn.implicit_writes == pf.implicitWrites) &&
  (pf.locals.all fun (lid, pty) => match resolvePoly? T bundle env pty false with | .ok rty => mfn.locals.get ⟨mkName lid⟩ == some rty.ty | .error _ => false) &&
  match pf.specialOp? with
  | none => (mfn.start == ⟨mkName pf.start⟩) && (pf.blocks.all fun (bid, pbb) =>
    match mfn.blocks.get ⟨mkName bid⟩ with | some bb => polyBlockMatchesMonoBlock T bundle env mfn pbb bb | none => false)
  | some _ => mfn.start == ⟨mkName 0⟩

private def matchStaticGetterFn (gid : Nat) (gTy : Ty) (mfn : Function) : Bool :=
  mfn.args.isEmpty && mfn.ret == ⟨mkName 0⟩ && mfn.start == ⟨mkName 0⟩ &&
  mfn.calling_convention == .Rust && mfn.implicit_writes == true && mfn.locals.get ⟨mkName 0⟩ == some gTy &&
  match mfn.blocks.get ⟨mkName 0⟩ with
  | some bb0 => bb0.kind == .Regular && bb0.terminator == .Return &&
    bb0.statements == [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref (.Constant (.GlobalPointer ⟨⟨mkName gid⟩, Size.ZERO⟩) (.Ptr (.Raw gTy.metaKind))) gTy))]
  | none => false

/-- Total, `Std.HashMap`-free `MonoTables` builder (`[P2-1]`, `[P2-2]`). -/
def buildMonoTablesForBundleProg (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (extraFns : List (MonoKey × FnName) := []) (extraVTables : List (VTableMonoKey × VTableName) := [])
    (extraSynthVTables : List ((Nat × MonoEnv) × VTableName) := []) : MonoTables :=
  let fnOfKey (k : MonoKey) : Option FnName :=
    match (extraFns.find? (fun p => p.1 == k)).map Prod.snd with
    | some nm => some nm
    | none => match findFun? bundle k.funId with
      | .ok pf => (prog.functions.entries.find? (fun p => polyFunMatchesMonoFn T bundle k.env pf p.2)).map Prod.fst | .error _ => none
  { fnOfKey := fnOfKey
    vtOfKey := fun k => match (extraVTables.find? (fun p => p.1 == k)).map Prod.snd with
      | some nm => some nm
      | none => match findVTableDecl? bundle k.globalId with
        | .ok vtDecl => match resolvePoly? T bundle k.env vtDecl.selfTy true with
          | .ok rSelf => match rSelf.pointee.layout, rSelf.pointee.unsafe_cells with
            | .Sized sz al, .Sized cells =>
              let methodsOk (vt : VTable) : Bool := vtDecl.methods.all fun (slotIdx, mFun) =>
                match mFun.typeArgs.mapM (resolvePoly? T bundle k.env · true),
                      mFun.constArgs.mapM (resolveConstInt? T bundle k.env),
                      resolveTraitRefsWithParents? T bundle k.env mFun.traitRefs with
                | .ok fTys, .ok fConsts, .ok (fTrs, fTrParents) =>
                  match vt.methods.get ⟨mkName slotIdx⟩, fnOfKey { funId := mFun.funId, env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs, traitArgParents := fTrParents } } with
                  | some fn1, some fn2 => fn1 == fn2 | _, _ => false
                | _, _, _ => false
              (prog.vtables.entries.find? fun (_, vt) =>
                vt.trait_name == ⟨mkName vtDecl.traitId⟩ && vt.size == sz && vt.align == al &&
                vt.cells == cells && vt.methods.entries.length == vtDecl.methods.length + vtDecl.superSlots.length &&
                methodsOk vt).map Prod.fst
            | _, _ => none
          | .error _ => none
        | .error _ => none
    synthVtOf := fun implId env => (extraSynthVTables.find? (fun p => p.1 == (implId, env))).map Prod.snd
    builtinVtOf := fun _ _ _ => none
    dropShim := fun _ _ _ => none
    vtableMethodShim := fun _ _ _ _ _ => none
    dynTrampoline := fun _ _ _ _ _ _ => none
    superGetter := fun _ _ => none
    staticGetter := fun gid gTy => (prog.functions.entries.find? (fun p => matchStaticGetterFn gid gTy p.2)).map Prod.fst
    builtinCopyClone := fun _ _ => none
    staticInitAddr := fun _ _ => none
    staticInitLock := none
    constInitCache := fun _ _ => none
    staticInitData := fun _ => none
    globalOfId := fun gid => if (prog.globals.get ⟨mkName gid⟩).isSome then some ⟨mkName gid⟩ else none }

private def synthCalleeFn? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (callee : PolyCallee) : Option FnName :=
  match resolveCalleeFull? T bundle env callee with
  | .ok (.mono key) => match tbl.fnOfKey key with | some f => if (prog.functions.get f).isSome then some f else none | none => none
  | .ok (.staticGlobalGetter gid gTy) => match tbl.staticGetter gid gTy with
    | some f => if tbl.globalOfId gid == some ⟨mkName gid⟩ && (prog.functions.get f).isSome then some f else none | none => none
  | _ => none

private def synthConstExpr? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (c : PolyConst) (ty : Ty) : Option ValueExpr :=
  match c with
  | .Bool b => match ty with | .Bool => some (.Constant (.Bool b) .Bool) | _ => none
  | .Int v _ => match ty with
    | .PatternedPrim bt pat => some (.UnOp (.Cast (.Transmute (.PatternedPrim bt pat))) (.Constant (.Int v) (.Int (patternedInnerIntTy bt))))
    | _ => some (.Constant (.Int v) ty)
  | .Var 0 vid => match ty, env.constArgs[vid]? with
    | .Bool, some n => some (.Constant (.Bool (n != 0)) .Bool)
    | .PatternedPrim bt pat, some n => some (.UnOp (.Cast (.Transmute (.PatternedPrim bt pat))) (.Constant (.Int n) (.Int (patternedInnerIntTy bt))))
    | _, some n => some (.Constant (.Int n) ty) | _, none => none
  | .SizeOf pty => (resolveConstInt? T bundle env (.SizeOf pty)).toOption.map (fun sz => .Constant (.Int sz) ty)
  | .AlignOf pty => (resolveConstInt? T bundle env (.AlignOf pty)).toOption.map (fun al => .Constant (.Int al) ty)
  | .OffsetOf a v f => (resolveConstInt? T bundle env (.OffsetOf a v f)).toOption.map (fun off => .Constant (.Int off) ty)
  | .FnPtr fid ts cs trs => (synthCalleeFn? T bundle prog tbl env (.Fun { funId := fid, typeArgs := ts, constArgs := cs, traitRefs := trs })).map fun f => .Constant (.FnPointer f) ty
  | .TraitFnPtr tr mid ts cs trs st? => (synthCalleeFn? T bundle prog tbl env (.Trait tr mid ts cs trs st?)).map fun f => .Constant (.FnPointer f) ty
  | .PtrNoProvenance addr => some (.Constant (.PointerWithoutProvenance addr) ty)
  | .GlobalRef declId _ _ => if ty.metaKind != .None || tbl.globalOfId declId != some ⟨mkName declId⟩ then none else some (.Load (.Deref (.Constant (.GlobalPointer ⟨⟨mkName declId⟩, Size.ZERO⟩) (.Ptr (.Raw .None))) ty))
  | .VTablePtr gid _ ts cs trs => do
    let rTys ← (ts.mapM (resolvePoly? T bundle env · true)).toOption
    let mCs ← (cs.mapM (resolveConstInt? T bundle env)).toOption
    let (rTrs, rTrParents) ← (resolveTraitRefsWithParents? T bundle env trs).toOption
    return .Constant (.VTablePointer (← tbl.vtOfKey { globalId := gid, env := { tyArgs := rTys, constArgs := mCs, traitArgs := rTrs, traitArgParents := rTrParents } })) ty
  | .TraitVTablePtr trId _ => do
    let .Impl implId ts cs trs ← (resolveTraitRef? T bundle env trId).toOption | none
    let timpl ← (findTraitImpl? bundle implId).toOption
    let vtEnv : MonoEnv := { tyArgs := ts, constArgs := cs, traitArgs := trs }
    return .Constant (.VTablePointer (← match timpl.vtableGlobalId with | some vg => tbl.vtOfKey { globalId := vg, env := vtEnv } | none => tbl.synthVtOf implId vtEnv)) ty
  | .TraitConst trId cid => do
    let (implTys, g) ← traitConstGlobal? T bundle env trId cid
    if (g.bytes == none) && !g.isLocal && g.isStdSizedTypeProp then
      let n ← evalSizedTypePropInt? T g.name implTys ty
      return match ty with | .Bool => .Constant (.Bool (n != 0)) .Bool | _ => .Constant (.Int n) ty
    else if g.bytes.isSome && ty.metaKind == .None && tbl.globalOfId g.id == some ⟨mkName g.id⟩ then
      return .Load (.Deref (.Constant (.GlobalPointer ⟨⟨mkName g.id⟩, Size.ZERO⟩) (.Ptr (.Raw .None))) ty)
    else none
  | _ => none

mutual
  private def synthPlaceExpr? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) (allowPo : Bool) (p : PolyPlaceExpr) : Option (PlaceExpr × List InstHint) :=
    match p with
    | .Local id => some (.Local ⟨mkName id⟩, [])
    | .Global declId _ _ => do
      let gName : GlobalName := ⟨mkName declId⟩; if tbl.globalOfId declId != some gName then none
      let g ← bundle.globals.find? (·.id == declId)
      let gty ← (resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty).toOption
      let basePtr : ValueExpr := .Constant (.GlobalPointer ⟨gName, Size.ZERO⟩) (.Ptr (.Raw .None))
      if gty.metaKind == .None then return (.Deref basePtr gty, [])
      let mv ← synthConstExpr? T bundle prog tbl { tyArgs := [], constArgs := [], traitArgs := [] } (← g.ptrMetadata?) (gty.metaKind.ty T)
      return (.Deref (.BinOp (.ConstructWidePointer (.Raw gty.metaKind)) basePtr mv) gty, [])
    | .Deref op pty => do
      let mTy ← (if allowPo then (resolvePoly? T bundle env pty true).map (·.ty) else resolvePolyTy? T bundle env pty).toOption
      let (mOp, hs) ← synthValueExpr? T bundle prog tbl env op; return (.Deref mOp mTy, hs)
    | .Field r f => (synthPlaceExpr? T bundle prog tbl env allowPo r).map fun (mr, hs) => (.Field mr (Int.ofNat f), hs)
    | .Index r idx => do let (mr, h1) ← synthPlaceExpr? T bundle prog tbl env allowPo r; let (mi, h2) ← synthValueExpr? T bundle prog tbl env idx; return (.Index mr mi, h1 ++ h2)
    | .Downcast r adtId vIdx => do let d ← (variantDiscriminant? bundle adtId vIdx).toOption; let (mr, hs) ← synthPlaceExpr? T bundle prog tbl env allowPo r; return (.Downcast mr d, hs)
  termination_by sizeOf p

  private def synthValueListExpr? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) (vs : List PolyValueExpr) : Option (List ValueExpr × List InstHint) :=
    match vs with | [] => some ([], []) | v :: vs' => do
      let (mv, h1) ← synthValueExpr? T bundle prog tbl env v; let (mvs, h2) ← synthValueListExpr? T bundle prog tbl env vs'; return (mv :: mvs, h1 ++ h2)
  termination_by sizeOf vs

  private def synthValueExpr? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) (v : PolyValueExpr) : Option (ValueExpr × List InstHint) :=
    match v with
    | .Constant c pty => do
      let mTy ← (resolvePolyTy? T bundle env pty).toOption
      match mTy with
      | .Enum variants _ _ _ _ => match c with
        | .Int disc _ => (variants.get disc).map fun var => (.Variant disc (.Tuple [] var.ty) mTy, [])
        | .Var 0 vid => do let d ← env.constArgs[vid]?; let var ← variants.get d; return (.Variant d (.Tuple [] var.ty) mTy, [])
        | _ => (synthConstExpr? T bundle prog tbl env c mTy).map (·, [])
      | .Tuple [] _ _ => match c with | .Int _ _ | .Var _ _ => some (.Tuple [] mTy, []) | _ => (synthConstExpr? T bundle prog tbl env c mTy).map (·, [])
      | _ => (synthConstExpr? T bundle prog tbl env c mTy).map (·, [])
    | .Tuple es pty => do let mTy ← (resolvePolyTy? T bundle env pty).toOption; let (mes, hs) ← synthValueListExpr? T bundle prog tbl env es; return (.Tuple mes mTy, hs)
    | .Repeat val cnt pty => do
      let mTy ← (resolvePolyTy? T bundle env pty).toOption; let n ← (resolveConstInt? T bundle env cnt).toOption; if n < 0 then none
      let (mv, hs) ← synthValueExpr? T bundle prog tbl env val
      if n == 0 then return (.Tuple [] mTy, .val mv :: hs) else return (.Tuple (List.replicate n.toNat mv) mTy, hs)
    | .Union f e uty => do let mTy ← (resolvePolyTy? T bundle env uty).toOption; let (me, hs) ← synthValueExpr? T bundle prog tbl env e; return (.Union (Int.ofNat f) me mTy, hs)
    | .Variant adtId vIdx data ety => do
      let .Enum vs dt d sz al ← (resolvePolyTy? T bundle env ety).toOption | none
      let disc ← (variantDiscriminant? bundle adtId vIdx).toOption
      let var ← vs.get disc
      let mET := Ty.Enum vs dt d sz al
      match hdt : polyValAsTuple? data with
      | some (es, _) =>
        have : sizeOf es < sizeOf data := polyValAsTuple?_sizeOf hdt
        let (mes, hs) ← synthValueListExpr? T bundle prog tbl env es
        return (.Variant disc (.Tuple mes var.ty) mET, hs)
      | none =>
        let (md, hs) ← synthValueExpr? T bundle prog tbl env data
        return (.Variant disc md mET, hs)
    | .GetDiscriminant place pt? => do
      let (mp, hs) ← synthPlaceExpr? T bundle prog tbl env false place
      match pt? with | none => return (.GetDiscriminant mp, hs) | some ptId => match ← (resolvePolyTy? T bundle env ptId).toOption with
        | .Enum .. => return (.GetDiscriminant mp, hs)
        | _ => return (.Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }), .place mp :: hs)
    | .Load p => (synthPlaceExpr? T bundle prog tbl env false p).map fun (mp, hs) => (.Load mp, hs)
    | .AddrOf t pty => do
      let .Ptr pt ← (resolvePolyTy? T bundle env pty).toOption | none
      let (mt, hs) ← synthPlaceExpr? T bundle prog tbl env true t
      return (.AddrOf mt pt, hs)
    | .UnOp op opnd => do let (mo, hs) ← synthValueExpr? T bundle prog tbl env opnd; return (← (lowerUnOpExpr? T bundle env op mo).toOption, hs)
    | .BinOp op l r => do
      let (ml, h1) ← synthValueExpr? T bundle prog tbl env l
      let (mr, h2) ← synthValueExpr? T bundle prog tbl env r
      return (← (lowerBinOpExpr? T bundle env op ml mr).toOption, h1 ++ h2)
    | .SizeOf pty => (resolveConstInt? T bundle env (.SizeOf pty)).toOption.map fun sz => (.Constant (.Int sz) (.Int (IntType.usizeTy T)), [])
    | .AlignOf pty => (resolveConstInt? T bundle env (.AlignOf pty)).toOption.map fun al => (.Constant (.Int al) (.Int (IntType.usizeTy T)), [])
  termination_by sizeOf v
end

mutual
  private def hasHintPlace : PolyPlaceExpr → Bool
    | .Deref op _ => hasHintVal op | .Field r _ | .Downcast r _ _ => hasHintPlace r | .Index r i => hasHintPlace r || hasHintVal i | _ => false
  termination_by p => sizeOf p
  private def hasHintValList : List PolyValueExpr → Bool | [] => false | v :: vs => hasHintVal v || hasHintValList vs
  termination_by vs => sizeOf vs
  private def hasHintVal : PolyValueExpr → Bool
    | .Tuple es _ => hasHintValList es | .Repeat _ _ _ | .GetDiscriminant _ _ => true | .Union _ e _ | .UnOp _ e => hasHintVal e
    | .Variant _ _ d _ => match hdt : polyValAsTuple? d with | some (es, _) => have : sizeOf es < sizeOf d := polyValAsTuple?_sizeOf hdt; hasHintValList es | none => hasHintVal d
    | .Load p | .AddrOf p _ => hasHintPlace p | .BinOp _ l r => hasHintVal l || hasHintVal r | _ => false
  termination_by v => sizeOf v
end

private def synthPlaceHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) (a : Bool) (p : PolyPlaceExpr) : Option (List InstHint) :=
  if !hasHintPlace p then some [] else (synthPlaceExpr? T b prog tbl env a p).map Prod.snd
private def synthValHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) (v : PolyValueExpr) : Option (List InstHint) :=
  if !hasHintVal v then some [] else (synthValueExpr? T b prog tbl env v).map Prod.snd
private def synthValListHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) : List PolyValueExpr → Option (List InstHint)
  | [] => some [] | v :: vs => do return (← synthValHints? T b prog tbl env v) ++ (← synthValListHints? T b prog tbl env vs)
private def synthArgListHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) : List PolyArgumentExpr → Option (List InstHint)
  | [] => some [] | .ByValue v :: as' => do return (← synthValHints? T b prog tbl env v) ++ (← synthArgListHints? T b prog tbl env as')
  | .InPlace p :: as' => do return (← synthPlaceHints? T b prog tbl env false p) ++ (← synthArgListHints? T b prog tbl env as')
private def synthStmtHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) : PolyStatement → Option (List InstHint)
  | .Assign d src => do return (← synthPlaceHints? T b prog tbl env false d) ++ (← synthValHints? T b prog tbl env src)
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p => synthPlaceHints? T b prog tbl env false p
  | .StorageLive _ | .StorageDead _ => some []
private def synthTermHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) : PolyTerminator → Terminator → Option (List InstHint)
  | .Goto _, .Goto _ | .Unreachable, .Unreachable | .Return, .Return | .StopUnwind _, .StopUnwind _ | .ResumeUnwind, .ResumeUnwind
  | .Call _ _ _ _ (some _) _, .Goto _ | .Call _ _ _ _ none _, .Unreachable => some []
  | .Switch v _ _, .Switch .. | .StartUnwind v _, .StartUnwind .. => synthValHints? T b prog tbl env v
  | .Intrinsic _ args ret _, .Intrinsic .. => do return (← synthValListHints? T b prog tbl env args) ++ (← synthPlaceHints? T b prog tbl env false ret)
  | .Call _ _ args ret _ _, .Call .. => do return (← synthArgListHints? T b prog tbl env args) ++ (← synthPlaceHints? T b prog tbl env false ret)
  | .CallIndirect fv _ args ret _ _, .Call .. => do return (← synthValHints? T b prog tbl env fv) ++ (← synthArgListHints? T b prog tbl env args) ++ (← synthPlaceHints? T b prog tbl env false ret)
  | _, _ => none

private def synthStmtListHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) (fnLocals : SpecMap LocalName Ty) :
    StmtListCert → List PolyStatement → List Statement → Option (List InstHint)
  | .auto, [], [] => some []
  | .auto, s :: ss, mss =>
    let doSkip : Bool := match asLocalNonEntryValidate? s with
      | some lid => canSkipValidate fnLocals lid && (match mss with | .Validate (.Local ml) false :: _ => ml != ⟨mkName lid⟩ | _ => true)
      | none => false
    if doSkip then synthStmtListHints? T b prog tbl env fnLocals .auto ss mss
    else match mss with | _ :: mss' => do return (← synthStmtHints? T b prog tbl env s) ++ (← synthStmtListHints? T b prog tbl env fnLocals .auto ss mss') | [] => none
  | .explicit [], [], [] => some []
  | .explicit (true :: m'), s :: ss, mss => match asLocalNonEntryValidate? s with
    | some lid => if canSkipValidate fnLocals lid then synthStmtListHints? T b prog tbl env fnLocals (.explicit m') ss mss else none | none => none
  | .explicit (false :: m'), s :: ss, _ :: mss' => do return (← synthStmtHints? T b prog tbl env s) ++ (← synthStmtListHints? T b prog tbl env fnLocals (.explicit m') ss mss')
  | _, _, _ => none

private def splitBlockTermHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv)
    (pbb : PolyBasicBlock) (bb : BasicBlock) : Option (List Statement × List InstHint) :=
  match pbb.terminator with
  | .Drop place _ callee _ _ _ _ placeDeads => do
    let rc ← (resolveCalleeFull? T b env callee).toOption
    if !(← (dropCalleeNeedsDropTotal? T b env callee rc).toOption) then
      if bb.statements.length < placeDeads.length + 1 then none
      return (bb.statements.take (bb.statements.length - (placeDeads.length + 1)), ← synthPlaceHints? T b prog tbl env true place)
    else
      let some _ := asDropCallTerm? bb.terminator | none
      if bb.statements.length < 1 then none
      return (bb.statements.take (bb.statements.length - 1), ← synthPlaceHints? T b prog tbl env true place)
  | _ => (synthTermHints? T b prog tbl env pbb.terminator bb.terminator).map (bb.statements, ·)

/-- Synthesize `InstHint`s for zero-length `.Repeat` and non-enum `.GetDiscriminant` in a block (`[P2-3]`). -/
def synthBlockHints? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv)
    (fnLocals : SpecMap LocalName Ty) (stmtCert : StmtListCert) (pbb : PolyBasicBlock) (bb : BasicBlock) : Option (List InstHint) := do
  let (stmtPrefix, termHints) ← splitBlockTermHints? T bundle prog tbl env pbb bb
  return (← synthStmtListHints? T bundle prog tbl env fnLocals stmtCert pbb.statements stmtPrefix) ++ termHints

private def buildSkipMaskAndHints? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) (fnLocals : SpecMap LocalName Ty) :
    List PolyStatement → List Statement → Option (List Bool × List InstHint)
  | [], [] => some ([], [])
  | .Validate (.Local lid) false :: ss, mss =>
    match if canSkipValidate fnLocals lid then (buildSkipMaskAndHints? T b prog tbl env fnLocals ss mss).map fun (m, hs) => (true :: m, hs) else none with
    | some r => some r
    | none => match mss with
      | ms :: mss' => do
        let hs1 ← synthStmtHints? T b prog tbl env (.Validate (.Local lid) false)
        let some [] := checkStmtInst T b prog tbl env hs1 (.Validate (.Local lid) false) ms | none
        let (m, hs2) ← buildSkipMaskAndHints? T b prog tbl env fnLocals ss mss'; return (false :: m, hs1 ++ hs2)
      | [] => none
  | s :: ss, ms :: mss' => do
    let hs1 ← synthStmtHints? T b prog tbl env s
    let some [] := checkStmtInst T b prog tbl env hs1 s ms | none
    let (m, hs2) ← buildSkipMaskAndHints? T b prog tbl env fnLocals ss mss'; return (false :: m, hs1 ++ hs2)
  | _, _ => none

private def buildBlockCertWith? (T : Type) [Target T] (b : PolyBundle) (prog : Program) (tbl : MonoTables) (env : MonoEnv) (mfn : Function)
    (checkBlk : BlockCert → PolyBasicBlock → BasicBlock → Bool) (pbb : PolyBasicBlock) (bb : BasicBlock) : Option BlockCert := do
  if checkBlk {} pbb bb then return {}
  let bcAuto : BlockCert := { stmtList := .auto, hints := (synthBlockHints? T b prog tbl env mfn.locals .auto pbb bb).getD [] }
  if checkBlk bcAuto pbb bb then return bcAuto
  let (stmtPrefix, termHints) ← splitBlockTermHints? T b prog tbl env pbb bb
  let (mask, stmtHints) ← buildSkipMaskAndHints? T b prog tbl env mfn.locals pbb.statements stmtPrefix
  let bc : BlockCert := { stmtList := .explicit mask, hints := stmtHints ++ termHints }
  if checkBlk bc pbb bb then return bc else none

/-- Total tactic-time certificate synthesizer for `StandardFunInst` (with `[P2-3]` hints). -/
def buildStandardFunInstCert? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function) : Option StandardFunInstCert := do
  let mut bcs : List (Nat × BlockCert) := []
  for (bid, pbb) in pf.blocks do
    let bc ← buildBlockCertWith? T bundle prog tbl env mfn (checkBlockInst T bundle prog tbl env mfn.locals) pbb (← mfn.blocks.get ⟨mkName bid⟩)
    if bc.stmtList != .auto || !bc.hints.isEmpty then bcs := bcs ++ [(bid, bc)]
  let cert : StandardFunInstCert := { blocks := bcs }
  if checkStandardFunInst T bundle prog tbl pf env mfn cert then some cert else none

/-- Total tactic-time certificate synthesizer for `.Drop`-aware `AstFunInst` (`[P0-2]`, `[P2-3]`). -/
def buildAstFunInstCert? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function) : Option StandardFunInstCert := do
  let mut bcs : List (Nat × BlockCert) := []
  for (bid, pbb) in pf.blocks do
    let bc ← buildBlockCertWith? T bundle prog tbl env mfn (checkAstBlockInst T bundle prog tbl pf env mfn) pbb (← mfn.blocks.get ⟨mkName bid⟩)
    if bc.stmtList != .auto || !bc.hints.isEmpty then bcs := bcs ++ [(bid, bc)]
  let cert : StandardFunInstCert := { blocks := bcs }
  if checkAstFunInst T bundle prog tbl pf env mfn cert then some cert else none

end Synthesizers

/-! ## Section 5: Kernel-Verified Smoke Tests (`by cbv`) -/

section SmokeTests

private def smokeIntType : IntType := { signed := .Unsigned, size := Size.fromBytesConst 8 }
private def smokeU64Ty : Ty := .Int smokeIntType
private def smokeRefMutTy : Ty := .Ptr (.Ref .Mutable {
  layout := .Sized (Size.fromBytesConst 8) ⟨3⟩, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true })

private def smokeBundle : PolyBundle := {
  crateName := "smoke", targetTriple := "x86_64-unknown-linux-gnu", targetPtrBytes := 8
  polyTypes := #[.Int smokeIntType, .Bool, .Ref .Mutable 0]
  monoTypes := #[], traitRefs := #[], oracle := { entries := [] }
  adts := #[], traits := #[], traitImpls := #[], globals := #[], vtables := #[]
  functions := #[
    { id := 0, name := "callee_id", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0
      locals := [(0, 0), (1, 0)], args := [1], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false
      blocks := [(0, { statements := [.Validate (.Local 1) true, .Assign (.Local 0) (.Load (.Local 1))], terminator := .Return, kind := .Regular })] },
    { id := 1, name := "gcd_loop_smoke", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (5, 2)], args := [1, 2], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false,
      blocks := [
        (0, { statements := [.Validate (.Local 1) true, .Validate (.Local 2) true], terminator := .Goto 1, kind := .Regular }),
        (1, { statements := [.StorageLive 3, .Assign (.Local 3) (.BinOp (.Rel .Ne) (.Load (.Local 2)) (.Constant (.Int 0 smokeIntType) 0)), .Validate (.Local 3) false], terminator := .Switch (.UnOp (.Cast (.Transmute 0)) (.Load (.Local 3))) [(0, 3)] 2, kind := .Regular }),
        (2, { statements := [.StorageLive 4, .Assign (.Local 4) (.BinOp (.Int .Rem) (.Load (.Local 1)) (.Load (.Local 2))), .Assign (.Local 1) (.Load (.Local 2)), .Assign (.Local 2) (.Load (.Local 4)), .StorageDead 4, .StorageDead 3], terminator := .Goto 1, kind := .Regular }),
        (3, { statements := [.StorageDead 3, .StorageLive 5, .Assign (.Local 5) (.AddrOf (.Local 1) 2), .Validate (.Local 5) false], terminator := .Call (.Fun { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }) .Rust [.ByValue (.Load (.Local 1))] (.Local 0) (some 4) none, kind := .Regular }),
        (4, { statements := [.Validate (.Local 0) false, .StorageDead 5], terminator := .Return, kind := .Regular })] }], startFn := some 1 }
private def smokeCalleeFn : Function := { locals := ((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ smokeU64Ty).2, args := [⟨mkName 1⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, start := ⟨mkName 0⟩, implicit_writes := false, blocks := (SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Validate (.Local ⟨mkName 1⟩) true, .Assign (.Local ⟨mkName 0⟩) (.Load (.Local ⟨mkName 1⟩))], terminator := .Return, kind := .Regular }).2 }

private def smokeGcdFn : Function :=
  let locs := ((((((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ smokeU64Ty).2.insert ⟨mkName 2⟩ smokeU64Ty).2.insert ⟨mkName 3⟩ .Bool).2.insert ⟨mkName 4⟩ smokeU64Ty).2.insert ⟨mkName 5⟩ smokeRefMutTy).2
  let blks := (((((SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true], terminator := .Goto ⟨mkName 1⟩, kind := .Regular }).2.insert
    ⟨mkName 1⟩ { statements := [.StorageLive ⟨mkName 3⟩, .Assign (.Local ⟨mkName 3⟩) (.BinOp (.Rel .Ne) (.Load (.Local ⟨mkName 2⟩)) (.Constant (.Int 0) smokeU64Ty))], terminator := .Switch (.UnOp (.Cast (.Transmute smokeU64Ty)) (.Load (.Local ⟨mkName 3⟩))) ((SpecMap.empty.insert 0 ⟨mkName 3⟩).2) ⟨mkName 2⟩, kind := .Regular }).2.insert
    ⟨mkName 2⟩ { statements := [.StorageLive ⟨mkName 4⟩, .Assign (.Local ⟨mkName 4⟩) (.BinOp (.Int .Rem) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩))), .Assign (.Local ⟨mkName 1⟩) (.Load (.Local ⟨mkName 2⟩)), .Assign (.Local ⟨mkName 2⟩) (.Load (.Local ⟨mkName 4⟩)), .StorageDead ⟨mkName 4⟩, .StorageDead ⟨mkName 3⟩], terminator := .Goto ⟨mkName 1⟩, kind := .Regular }).2.insert
    ⟨mkName 3⟩ { statements := [.StorageDead ⟨mkName 3⟩, .StorageLive ⟨mkName 5⟩, .Assign (.Local ⟨mkName 5⟩) (.AddrOf (.Local ⟨mkName 1⟩) (.Ref .Mutable { layout := .Sized (Size.fromBytesConst 8) ⟨3⟩, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true })), .Validate (.Local ⟨mkName 5⟩) false], terminator := .Call (.Constant (.FnPointer ⟨mkName 10⟩) (.Ptr .FnPtr)) .Rust [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 4⟩) none, kind := .Regular }).2.insert
    ⟨mkName 4⟩ { statements := [.StorageDead ⟨mkName 5⟩], terminator := .Return, kind := .Regular }).2
  { locals := locs, args := [⟨mkName 1⟩, ⟨mkName 2⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, blocks := blks, start := ⟨mkName 0⟩, implicit_writes := false }
private def smokeProg : Program := { functions := ((SpecMap.empty.insert ⟨mkName 10⟩ smokeCalleeFn).2.insert ⟨mkName 11⟩ smokeGcdFn).2, start := ⟨mkName 11⟩, globals := SpecMap.empty, traits := SpecMap.empty, vtables := SpecMap.empty }
private def smokeEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
private def smokeTbl : MonoTables := buildMonoTablesForBundleProg MiniRust.X86_64 smokeBundle smokeProg (extraFns := [({ funId := 0, env := smokeEnv }, ⟨mkName 10⟩)])
private theorem smoke_gcd_standardFunInst : StandardFunInst MiniRust.X86_64 smokeBundle smokeProg smokeTbl (smokeBundle.functions[1]' (by decide)) smokeEnv smokeGcdFn := checkStandardFunInst_sound MiniRust.X86_64 (cert := {}) (by cbv)

-- `[P3-3]` Smoke 1: `PolyTerminator.Drop` (`dropNoop` + `dropCall` via `Destruct` `TraitImpl` + `afterBb` + `uwBb`)
private def dropSmokePt : PointeeInfo := { layout := .Sized (Size.fromBytesConst 8) ⟨3⟩, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
private def dropSmokeStructTy : Ty := .Tuple [(Size.ZERO, smokeU64Ty)] { «end» := Size.fromBytesConst 8, align := ⟨3⟩, packed_align := none } none
private def dropSmokeBundle : PolyBundle := {
  crateName := "drop_smoke", targetTriple := "x86_64-unknown-linux-gnu", targetPtrBytes := 8
  polyTypes := #[.Int smokeIntType, .Adt 0 [] [] [], .RawPtr 0, .RawPtr 1, .FnDef], monoTypes := #[], startFn := some 2, globals := #[], vtables := #[]
  traitRefs := #[.BuiltinOrAuto 0 true [] [] none false, .TraitImpl 0 0 [] [] []]
  adts := #[{ id := 0, name := "MyDrop", numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Struct [0] }]
  oracle := { entries := [{ declId := 0, name := "MyDrop", typeArgs := [], constArgs := [], monoTy := dropSmokeStructTy, pointeeInfo := some dropSmokePt, markerTraitsExact := true }] }
  traits := #[{ id := 0, name := "Destruct", methods := ["drop_glue"], langItem := some "Destruct" }]
  traitImpls := #[{ id := 0, name := "Destruct_MyDrop", traitId := 0, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, implTypeArgs := [1], methods := [(0, { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })] }]
  functions := #[
    { id := 0, name := "real_drop_helper", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 4), (1, 3)], args := [1], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false, blocks := [(0, { statements := [.Assign (.Local 0) (.Load (.Local 0))], terminator := .Return, kind := .Regular })] },
    { id := 1, name := "MyDrop_drop_glue", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 4), (1, 3)], args := [1], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false, blocks := [(0, { statements := [], terminator := .Call (.Fun { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }) .Rust [.ByValue (.Load (.Local 1))] (.Local 0) (some 1) none, kind := .Regular }), (1, { statements := [], terminator := .Return, kind := .Regular })] },
    { id := 2, name := "drop_caller", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 0), (1, 0), (2, 1)], args := [1, 2], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false,
      blocks := [(0, { statements := [], terminator := .Drop (.Local 1) 0 (.Trait 0 0 [] [] [] none) 1 none none none [1], kind := .Regular }),
                 (1, { statements := [], terminator := .Drop (.Local 2) 1 (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] }) 2 (some 3) none none [2], kind := .Regular }),
                 (2, { statements := [.Assign (.Local 0) (.Load (.Local 1))], terminator := .Return, kind := .Regular }),
                 (3, { statements := [], terminator := .ResumeUnwind, kind := .Cleanup })] }]}
private def dropSmokeHelperFn : Function := { locals := ((SpecMap.empty.insert ⟨mkName 0⟩ MiniRust.Poly.unitTy).2.insert ⟨mkName 1⟩ (.Ptr (.Raw .None))).2, args := [⟨mkName 1⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, start := ⟨mkName 0⟩, implicit_writes := false, blocks := (SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Local ⟨mkName 0⟩))], terminator := .Return, kind := .Regular }).2 }
private def dropSmokeGlueFn : Function := { locals := ((SpecMap.empty.insert ⟨mkName 0⟩ MiniRust.Poly.unitTy).2.insert ⟨mkName 1⟩ (.Ptr (.Raw .None))).2, args := [⟨mkName 1⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, start := ⟨mkName 0⟩, implicit_writes := false, blocks := ((SpecMap.empty.insert ⟨mkName 0⟩ { statements := [], terminator := .Call (.Constant (.FnPointer ⟨mkName 100⟩) (.Ptr .FnPtr)) .Rust [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none, kind := .Regular }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2 }
private def dropSmokeCallerFn : Function :=
  let locs := ((((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ smokeU64Ty).2.insert ⟨mkName 2⟩ dropSmokeStructTy).2.insert ⟨mkName 99⟩ MiniRust.Poly.unitTy).2
  let blks := ((((((SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.PlaceMention (.Local ⟨mkName 1⟩), .StorageDead ⟨mkName 1⟩], terminator := .Goto ⟨mkName 1⟩, kind := .Regular }).2.insert
    ⟨mkName 1⟩ { statements := [.StorageLive ⟨mkName 99⟩], terminator := .Call (.Constant (.FnPointer ⟨mkName 101⟩) (.Ptr .FnPtr)) .Rust [.ByValue (.AddrOf (.Local ⟨mkName 2⟩) (.Raw .None))] (.Local ⟨mkName 99⟩) (some ⟨mkName 4⟩) (some ⟨mkName 5⟩), kind := .Regular }).2.insert
    ⟨mkName 2⟩ { statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Local ⟨mkName 1⟩))], terminator := .Return, kind := .Regular }).2.insert
    ⟨mkName 3⟩ { statements := [], terminator := .ResumeUnwind, kind := .Cleanup }).2.insert
    ⟨mkName 4⟩ (mkDropCleanupBlock ⟨mkName 99⟩ [2] 2 .Regular)).2.insert ⟨mkName 5⟩ (mkDropCleanupBlock ⟨mkName 99⟩ [2] 3 .Cleanup)).2
  { locals := locs, args := [⟨mkName 1⟩, ⟨mkName 2⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, blocks := blks, start := ⟨mkName 0⟩, implicit_writes := false }
private def dropSmokeProg : Program := { functions := (((SpecMap.empty.insert ⟨mkName 100⟩ dropSmokeHelperFn).2.insert ⟨mkName 101⟩ dropSmokeGlueFn).2.insert ⟨mkName 102⟩ dropSmokeCallerFn).2, start := ⟨mkName 102⟩, globals := SpecMap.empty, traits := SpecMap.empty, vtables := SpecMap.empty }
private def dropSmokeTbl : MonoTables := buildMonoTablesForBundleProg MiniRust.X86_64 dropSmokeBundle dropSmokeProg
private theorem smoke_drop_astFunInst : AstFunInst MiniRust.X86_64 dropSmokeBundle dropSmokeProg dropSmokeTbl (dropSmokeBundle.functions[2]' (by decide)) smokeEnv dropSmokeCallerFn := checkAstFunInst_sound MiniRust.X86_64 (cert := {}) (by cbv)

-- `[P3-3]` Smoke 2: Two same-layout `(8B, align 8)` structs `ConstVal(u64)` / `DoubleVal(u64)` unsized to `&dyn Eval` (`[P2-1]`, `[P2-2]`)
private def dynSmokeRefTy : Ty := .Ptr (.Ref .Immutable { layout := .TraitObject ⟨mkName 0⟩, inhabited := true, unsafe_cells := .TraitObject, freeze := true, unpin := true })
private def dynSmokeBundle : PolyBundle := {
  crateName := "dyn_smoke", targetTriple := "x86_64-unknown-linux-gnu", targetPtrBytes := 8
  polyTypes := #[.Int smokeIntType, .Adt 0 [] [] [], .Adt 1 [] [] [], .RawPtr 1, .RawPtr 2, .DynTrait 0 [] true true, .Ref .Immutable 5, .VTablePtr 0]
  monoTypes := #[], traitRefs := #[], startFn := some 2, globals := #[], traitImpls := #[], traits := #[{ id := 0, name := "Eval", methods := ["eval"] }]
  adts := #[{ id := 0, name := "ConstVal", numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Struct [0] },
            { id := 1, name := "DoubleVal", numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, isUnsafeCell := false, isBox := false, kind := .Struct [0] }]
  oracle := { entries := [{ declId := 0, name := "ConstVal", typeArgs := [], constArgs := [], monoTy := dropSmokeStructTy, pointeeInfo := some dropSmokePt, markerTraitsExact := true },
                          { declId := 1, name := "DoubleVal", typeArgs := [], constArgs := [], monoTy := dropSmokeStructTy, pointeeInfo := some dropSmokePt, markerTraitsExact := true }] }
  vtables := #[{ id := 0, name := "vt_ConstVal", traitId := 0, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, selfTy := 1, methods := [(0, { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] })] },
               { id := 1, name := "vt_DoubleVal", traitId := 0, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, selfTy := 2, methods := [(0, { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] })] }]
  functions := #[
    { id := 0, name := "ConstVal::eval", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 0), (1, 3)], args := [1], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false, blocks := [(0, { statements := [.Assign (.Local 0) (.Load (.Field (.Deref (.Load (.Local 1)) 1) 0))], terminator := .Return, kind := .Regular })] },
    { id := 1, name := "DoubleVal::eval", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 0), (1, 4)], args := [1], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false, blocks := [(0, { statements := [.Assign (.Local 0) (.BinOp (.Int .Mul) (.Load (.Field (.Deref (.Load (.Local 1)) 2) 0)) (.Constant (.Int 2 smokeIntType) 0))], terminator := .Return, kind := .Regular })] },
    { id := 2, name := "dyn_unsize", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 6), (1, 6), (2, 1), (3, 2)], args := [], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false,
      blocks := [(0, { statements := [.Assign (.Local 0) (.BinOp (.ConstructWidePointer 6 false) (.AddrOf (.Local 2) 3) (.Constant (.VTablePtr 0 0 [] [] []) 7)), .Assign (.Local 1) (.BinOp (.ConstructWidePointer 6 false) (.AddrOf (.Local 3) 4) (.Constant (.VTablePtr 1 0 [] [] []) 7))], terminator := .Return, kind := .Regular })] }]}
private def dynConstEvalFn : Function := { locals := ((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ (.Ptr (.Raw .None))).2, args := [⟨mkName 1⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, start := ⟨mkName 0⟩, implicit_writes := false, blocks := (SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) dropSmokeStructTy) 0))], terminator := .Return, kind := .Regular }).2 }
private def dynDoubleEvalFn : Function := { locals := ((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ (.Ptr (.Raw .None))).2, args := [⟨mkName 1⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, start := ⟨mkName 0⟩, implicit_writes := false, blocks := (SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Assign (.Local ⟨mkName 0⟩) (.BinOp (.Int .Mul) (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) dropSmokeStructTy) 0)) (.Constant (.Int 2) smokeU64Ty))], terminator := .Return, kind := .Regular }).2 }
private def dynUnsizeFn : Function :=
  let locs := ((((SpecMap.empty.insert ⟨mkName 0⟩ dynSmokeRefTy).2.insert ⟨mkName 1⟩ dynSmokeRefTy).2.insert ⟨mkName 2⟩ dropSmokeStructTy).2.insert ⟨mkName 3⟩ dropSmokeStructTy).2
  let pt : PtrType := .Ref .Immutable { layout := .TraitObject ⟨mkName 0⟩, inhabited := true, unsafe_cells := .TraitObject, freeze := true, unpin := true }
  let blks := (SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Assign (.Local ⟨mkName 0⟩) (.BinOp (.ConstructWidePointer pt) (.AddrOf (.Local ⟨mkName 2⟩) (.Raw .None)) (.Constant (.VTablePointer ⟨mkName 300⟩) (.Ptr (.VTablePtr ⟨mkName 0⟩)))), .Assign (.Local ⟨mkName 1⟩) (.BinOp (.ConstructWidePointer pt) (.AddrOf (.Local ⟨mkName 3⟩) (.Raw .None)) (.Constant (.VTablePointer ⟨mkName 301⟩) (.Ptr (.VTablePtr ⟨mkName 0⟩))))], terminator := .Return, kind := .Regular }).2
  { locals := locs, args := [], ret := ⟨mkName 0⟩, calling_convention := .Rust, blocks := blks, start := ⟨mkName 0⟩, implicit_writes := false }
private def dynSmokeProg : Program := {
  functions := (((SpecMap.empty.insert ⟨mkName 201⟩ dynDoubleEvalFn).2.insert ⟨mkName 200⟩ dynConstEvalFn).2.insert ⟨mkName 202⟩ dynUnsizeFn).2
  start := ⟨mkName 202⟩, globals := SpecMap.empty, traits := SpecMap.empty
  vtables := ((SpecMap.empty.insert ⟨mkName 301⟩ { trait_name := ⟨mkName 0⟩, size := Size.fromBytesConst 8, align := ⟨3⟩, cells := [], methods := (SpecMap.empty.insert ⟨mkName 0⟩ ⟨mkName 201⟩).2 }).2.insert ⟨mkName 300⟩ { trait_name := ⟨mkName 0⟩, size := Size.fromBytesConst 8, align := ⟨3⟩, cells := [], methods := (SpecMap.empty.insert ⟨mkName 0⟩ ⟨mkName 200⟩).2 }).2 }
private def dynSmokeTbl : MonoTables := buildMonoTablesForBundleProg MiniRust.X86_64 dynSmokeBundle dynSmokeProg
private theorem smoke_dyn_astFunInst : AstFunInst MiniRust.X86_64 dynSmokeBundle dynSmokeProg dynSmokeTbl (dynSmokeBundle.functions[2]' (by decide)) smokeEnv dynUnsizeFn := checkAstFunInst_sound MiniRust.X86_64 (cert := {}) (by cbv)

-- `[P2-3]` Hint synthesis smoke: zero-length `.Repeat` + non-enum `.GetDiscriminant`
private def hintSmokeBundle : PolyBundle := {
  crateName := "hint_smoke", targetTriple := "x86_64-unknown-linux-gnu", targetPtrBytes := 8
  polyTypes := #[.Int smokeIntType, .Array 0 (.Int 0 smokeIntType), .Int { signed := .Unsigned, size := ⟨1⟩ }]
  monoTypes := #[], traitRefs := #[], oracle := { entries := [] }, adts := #[], traits := #[], traitImpls := #[], globals := #[], vtables := #[], startFn := some 0
  functions := #[
    { id := 0, name := "hint_fn", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0, locals := [(0, 0), (1, 1), (2, 2)], args := [0], ret := 0, callingConvention := .Rust, start := 0, implicitWrites := false,
      blocks := [(0, { statements := [.Assign (.Local 1) (.Repeat (.Constant (.Int 7 smokeIntType) 0) (.Int 0 smokeIntType) 1), .Assign (.Local 2) (.GetDiscriminant (.Local 0) (some 0))], terminator := .Return, kind := .Regular })] }] }
private def hintSmokeFn : Function :=
  let locs := (((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ (.Array smokeU64Ty 0)).2.insert ⟨mkName 2⟩ (.Int { signed := .Unsigned, size := ⟨1⟩ })).2
  let blks := (SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Assign (.Local ⟨mkName 1⟩) (.Tuple [] (.Array smokeU64Ty 0)), .Assign (.Local ⟨mkName 2⟩) (.Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }))], terminator := .Return, kind := .Regular }).2
  { locals := locs, args := [⟨mkName 0⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, blocks := blks, start := ⟨mkName 0⟩, implicit_writes := false }
private def hintSmokeProg : Program := { functions := (SpecMap.empty.insert ⟨mkName 0⟩ hintSmokeFn).2, start := ⟨mkName 0⟩, globals := SpecMap.empty, traits := SpecMap.empty, vtables := SpecMap.empty }
private def hintSmokeTbl : MonoTables := buildMonoTablesForBundleProg MiniRust.X86_64 hintSmokeBundle hintSmokeProg
private theorem smoke_hint_astFunInst : AstFunInst MiniRust.X86_64 hintSmokeBundle hintSmokeProg hintSmokeTbl (hintSmokeBundle.functions[0]' (by decide)) smokeEnv hintSmokeFn :=
  checkAstFunInst_sound MiniRust.X86_64 (cert := { blocks := [(0, { hints := [.val (.Constant (.Int 7) smokeU64Ty), .place (.Local ⟨mkName 0⟩)] })] }) (by cbv)

example :
    (dropCalleeNeedsDropTotal? MiniRust.X86_64 dropSmokeBundle smokeEnv (.Trait 0 0 [] [] [] none) .noopDestruct,
     dropCalleeNeedsDropTotal? MiniRust.X86_64 dropSmokeBundle smokeEnv (.Trait 1 0 [] [] [] none) (.mono { funId := 1, env := smokeEnv }),
     dropCalleeNeedsDropTotal? MiniRust.X86_64 dropSmokeBundle smokeEnv (.Fun { funId := 1, typeArgs := [], constArgs := [], traitRefs := [] }) (.mono { funId := 1, env := smokeEnv }),
     dynSmokeTbl.vtOfKey { globalId := 0, env := smokeEnv },
     dynSmokeTbl.vtOfKey { globalId := 1, env := smokeEnv },
     (buildAstFunInstCert? MiniRust.X86_64 hintSmokeBundle hintSmokeProg hintSmokeTbl (hintSmokeBundle.functions[0]' (by decide)) smokeEnv hintSmokeFn).isSome) =
    (.ok false, .ok true, .ok true, some ⟨mkName 300⟩, some ⟨mkName 301⟩, true) := by cbv

end SmokeTests

end LLBC
