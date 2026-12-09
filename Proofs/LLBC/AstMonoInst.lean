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
   Non-trivial `decide +kernel` tests exercising `checkStandardFunInst_sound`, loops, switches,
   calls, retagging, pointers, and `skipNoSafePtrValidate`.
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

private theorem bool_rec_false_eq_true {x y : Bool} (h : Bool.rec false y x = true) :
    x = true ∧ y = true := by
  cases x <;> simp_all

private theorem bool_rec_false_self {x y : Bool} (hx : x = true) (hy : y = true) :
    Bool.rec false y x = true := by
  subst hx; subst hy; rfl

instance : LawfulBEq Relocation where
  eq_of_beq {a b} h := by
    cases a with | mk n1 o1 => cases b with | mk n2 o2 =>
    change Bool.rec false (o1 == o2) (n1 == n2) = true at h
    rcases bool_rec_false_eq_true h with ⟨h1, h2⟩
    rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
  rfl {a} := by
    cases a with | mk n o =>
    change Bool.rec false (o == o) (n == n) = true
    exact bool_rec_false_self (beq_self_eq_true n) (beq_self_eq_true o)

instance : LawfulBEq Constant where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | cases h
      | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by
    cases a <;> (rename_i x; change (x == x) = true; exact beq_self_eq_true x)

instance : LawfulBEq IntUnOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq IntBinOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq IntBinOpWithOverflow where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq RelOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq IntrinsicLockOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq IntrinsicOp where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl | cases h
      | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by
    cases a <;> first | rfl | (rename_i x; change (x == x) = true; exact beq_self_eq_true x)

instance : LawfulBEq BbKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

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
    case PtrOffsetFrom.PtrOffsetFrom =>
      rename_i i1 n1 i2 n2; change Bool.rec false (n1 == n2) (i1 == i2) = true at h
      rcases bool_rec_false_eq_true h with ⟨h1, h2⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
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
      rename_i a1 b1 a2 b2; change Bool.rec false (b1 == b2) (a1 == a2) = true at h
      rcases bool_rec_false_eq_true h with ⟨h1, h2⟩; rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    all_goals first | cases h | (rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h])
  rfl {a} := by
    cases a
    case Assign | SetDiscriminant | Validate => rename_i x y; change Bool.rec false (y == y) (x == x) = true; exact bool_rec_false_self (beq_self_eq_true x) (beq_self_eq_true y)
    all_goals (rename_i x; change (x == x) = true; exact beq_self_eq_true x)

instance : LawfulBEq Terminator where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    case Goto.Goto | StopUnwind.StopUnwind =>
      rename_i x y; change (x == y) = true at h; rw [beq_iff_eq.mp h]
    case Unreachable.Unreachable | Return.Return | ResumeUnwind.ResumeUnwind => rfl
    case StartUnwind.StartUnwind =>
      rename_i a1 b1 a2 b2
      change Bool.rec false (b1 == b2) (a1 == a2) = true at h
      rcases bool_rec_false_eq_true h with ⟨h1, h2⟩
      rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    case Switch.Switch =>
      rename_i a1 b1 c1 a2 b2 c2
      change Bool.rec false (Bool.rec false (c1 == c2) (b1 == b2)) (a1 == a2) = true at h
      rcases bool_rec_false_eq_true h with ⟨h1, h23⟩; rcases bool_rec_false_eq_true h23 with ⟨h2, h3⟩
      rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3]
    case Intrinsic.Intrinsic =>
      rename_i a1 b1 c1 d1 a2 b2 c2 d2
      change Bool.rec false (Bool.rec false (Bool.rec false (d1 == d2) (c1 == c2)) (b1 == b2)) (a1 == a2) = true at h
      rcases bool_rec_false_eq_true h with ⟨h1, h234⟩; rcases bool_rec_false_eq_true h234 with ⟨h2, h34⟩
      rcases bool_rec_false_eq_true h34 with ⟨h3, h4⟩
      rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4]
    case Call.Call =>
      rename_i a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
      change Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (f1 == f2) (e1 == e2)) (d1 == d2)) (c1 == c2)) (b1 == b2)) (a1 == a2) = true at h
      rcases bool_rec_false_eq_true h with ⟨h1, h23456⟩; rcases bool_rec_false_eq_true h23456 with ⟨h2, h3456⟩
      rcases bool_rec_false_eq_true h3456 with ⟨h3, h456⟩; rcases bool_rec_false_eq_true h456 with ⟨h4, h56⟩
      rcases bool_rec_false_eq_true h56 with ⟨h5, h6⟩
      rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4, beq_iff_eq.mp h5, beq_iff_eq.mp h6]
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
            trArgs.mapM (resolveTraitRef? T bundle env) with
      | .ok rTys, .ok mConsts, .ok rTrs =>
        let vtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }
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
    | Int v' =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      rcases h with ⟨⟨hpat, rfl⟩, rfl⟩
      exact ConstInst.intPlain v it _ (isPatternedPrim_false_iff.mp hpat)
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
                  simp only [Bool.and_eq_true, beq_iff_eq] at h
                  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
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
      | Bool b' => cases t with
        | Bool => cases ty with
          | Bool =>
            cases hca : env.constArgs[vid]? with
            | none => simp [hca] at h
            | some n => simp only [hca, beq_iff_eq] at h; subst h; exact ConstInst.varBool vid n hca
          | _ => cases h
        | _ => cases h
      | Int n' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨hpat, hne⟩, rfl⟩, hca⟩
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
                    | some n =>
                      simp only [hca, Bool.and_eq_true, beq_iff_eq] at h
                      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                      exact ConstInst.varPatterned vid _ _ _ (patternedInnerIntTy _) rfl hca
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
  | Bool b =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k t => cases k with
      | Bool b' => cases t with | Bool => simp only [beq_iff_eq] at h; subst h; exact ConstInst.bool b ty | _ => cases h
      | _ => cases h
    | _ => cases h
  | Int v it => exact checkConstInst_int_sound T h
  | Var d vid => exact checkConstInst_var_sound T h
  | SizeOf pty =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | Int sz' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hres⟩; exact ConstInst.sizeOf pty sz' _ (except_beq_ok hres)
      | _ => cases h
    | _ => cases h
  | AlignOf pty =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | Int al' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hres⟩; exact ConstInst.alignOf pty al' _ (except_beq_ok hres)
      | _ => cases h
    | _ => cases h
  | OffsetOf adtTy vIdx? fIdx =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | Int off' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hres⟩; exact ConstInst.offsetOf adtTy vIdx? fIdx off' _ (except_beq_ok hres)
      | _ => cases h
    | _ => cases h
  | FnPtr funId tArgs cArgs trArgs =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | FnPointer fnName => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hcal⟩; exact ConstInst.fnPtr funId tArgs cArgs trArgs _ fnName (checkCalleeInst_sound T hcal)
      | _ => cases h
    | _ => cases h
  | TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | FnPointer fnName => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hcal⟩; exact ConstInst.traitFnPtr tr mid tArgs cArgs trArgs selfTy? _ fnName (checkCalleeInst_sound T hcal)
      | _ => cases h
    | _ => cases h
  | PtrNoProvenance addr =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Constant k ty' => cases k with
      | PointerWithoutProvenance addr' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; exact ConstInst.ptrNoProv _ _
      | _ => cases h
    | _ => cases h
  | GlobalRef declId tArgs cArgs =>
    dsimp only [checkConstInst] at h
    cases mv with
    | Load pl => cases pl with
      | Deref ptr ty' =>
        cases hgp : asRawNoneGlobalPtr? ptr with
        | none => simp [hgp] at h
        | some gp =>
          rcases gp with ⟨gName, off⟩
          simp only [hgp, Bool.and_eq_true, beq_iff_eq] at h
          rcases asRawNoneGlobalPtr?_some hgp with rfl
          rcases h with ⟨⟨⟨⟨rfl, rfl⟩, hmk⟩, rfl⟩, hglob⟩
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
              cases htr : trArgs.mapM (resolveTraitRef? T bundle env) with
              | error _ => simp [ht, hc, htr] at h
              | ok rTrs =>
                simp only [ht, hc, htr, Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨vt, hprog⟩ := Option.isSome_iff_exists.mp h.2
                exact ConstInst.vtablePtr globalId tid tArgs cArgs trArgs
                  { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs } _ vtName vt
                  ⟨rTys, mConsts, rTrs, ht, hc, htr, rfl⟩ h.1 hprog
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

/-- Kernel-decidable validator for `StandardFunInst T bundle prog tbl pf env mfn`. -/
def checkStandardFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function)
    (cert : StandardFunInstCert) : Bool :=
  (mfn.args == pf.args.map (fun id => ⟨mkName id⟩)) &&
  (mfn.ret == ⟨mkName pf.ret⟩) &&
  (mfn.start == ⟨mkName pf.start⟩) &&
  (mfn.calling_convention == pf.callingConvention) &&
  (mfn.implicit_writes == pf.implicitWrites) &&
  (pf.locals.all fun (lid, pty) =>
    match resolvePoly? T bundle env pty false with
    | .ok rty => mfn.locals.get ⟨mkName lid⟩ == some rty.ty
    | .error _ => false) &&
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
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hargs, hret⟩, hstart⟩, hcc⟩, hiw⟩, hlocs⟩, hblks⟩
  refine {
    args_eq := hargs
    ret_eq := hret
    start_eq := hstart
    cc_eq := hcc
    iw_eq := hiw
    locals_ok := fun lid pty hmem => ?_
    blocks_ok := fun bid pbb hmem => ?_
  }
  · have hl := hlocs (lid, pty) hmem
    dsimp only at hl
    cases hr : resolvePoly? T bundle env pty false with
    | error _ => simp [hr] at hl
    | ok rty => simp only [hr] at hl; exact ⟨rty, rfl, beq_iff_eq.mp hl⟩
  · have hb := hblks (bid, pbb) hmem
    dsimp only at hb
    cases hget : mfn.blocks.get ⟨mkName bid⟩ with
    | none => simp [hget] at hb
    | some bb => simp only [hget] at hb; exact ⟨bb, rfl, checkBlockInst_sound T hb⟩

end Checkers

/-! ## Section 4: Total Table & Certificate Synthesizers -/

section Synthesizers

private def polyPlaceShapeMatches : PolyPlaceExpr → PlaceExpr → Bool
  | .Local id, .Local mId => mId == ⟨mkName id⟩
  | .Global declId _ _, .Deref (.Constant (.GlobalPointer { name := gName, offset := off }) (.Ptr (.Raw .None))) _ =>
    off == Size.ZERO && gName == ⟨mkName declId⟩
  | .Global declId _ _,
      .Deref (.BinOp (.ConstructWidePointer _)
        (.Constant (.GlobalPointer { name := gName, offset := off }) (.Ptr (.Raw .None))) _) _ =>
    off == Size.ZERO && gName == ⟨mkName declId⟩
  | .Deref _ _, .Deref _ _ => true
  | .Field root field, .Field mRoot mField =>
    mField == Int.ofNat field && polyPlaceShapeMatches root mRoot
  | .Index root _, .Index mRoot _ => polyPlaceShapeMatches root mRoot
  | .Downcast root _ _, .Downcast mRoot _ => polyPlaceShapeMatches root mRoot
  | _, _ => false

private def polyStmtShapeMatches : PolyStatement → Statement → Bool
  | .Assign d _, .Assign md _ => polyPlaceShapeMatches d md
  | .PlaceMention p, .PlaceMention mp => polyPlaceShapeMatches p mp
  | .SetDiscriminant d _ _, .SetDiscriminant md _ => polyPlaceShapeMatches d md
  | .Validate p fe, .Validate mp fe' => fe == fe' && polyPlaceShapeMatches p mp
  | .Deinit p, .Deinit mp => polyPlaceShapeMatches p mp
  | .StorageLive l, .StorageLive ml => ml == ⟨mkName l⟩
  | .StorageDead l, .StorageDead ml => ml == ⟨mkName l⟩
  | _, _ => false

private def polyStmtsShapeMatches (fnLocals : SpecMap LocalName Ty) :
    List PolyStatement → List Statement → Bool
  | [], [] => true
  | .Validate (.Local lid) false :: ss, mss =>
    if canSkipValidate fnLocals lid then
      match mss with
      | .Validate (.Local mLid) false :: mss' =>
        if mLid == ⟨mkName lid⟩ then polyStmtsShapeMatches fnLocals ss mss'
        else polyStmtsShapeMatches fnLocals ss mss
      | _ => polyStmtsShapeMatches fnLocals ss mss
    else
      match mss with
      | .Validate (.Local mLid) false :: mss' =>
        mLid == ⟨mkName lid⟩ && polyStmtsShapeMatches fnLocals ss mss'
      | _ => false
  | s :: ss, ms :: mss' =>
    polyStmtShapeMatches s ms && polyStmtsShapeMatches fnLocals ss mss'
  | _, _ => false

private def polyTermShapeMatches : PolyTerminator → Terminator → Bool
  | .Goto bid, .Goto mBid => mBid == ⟨mkName bid⟩
  | .Switch _ cases fb, .Switch _ cmap mFb =>
    let expectedCmap := cases.foldl (fun m (k, bid) => (m.insert k ⟨mkName bid⟩).2) SpecMap.empty
    mFb == ⟨mkName fb⟩ && cmap == expectedCmap
  | .Unreachable, .Unreachable => true
  | .Intrinsic intr args ret nextOpt, .Intrinsic mIntr mArgs mRet mNextOpt =>
    mIntr == intr.toMini && mArgs.length == args.length &&
    polyPlaceShapeMatches ret mRet && mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩)
  | .Call _ _ _ _ (some nb) _, .Goto mNb => mNb == ⟨mkName nb⟩
  | .Call _ _ _ _ none _, .Unreachable => true
  | .Call _ cc args ret nextOpt unwindOpt, .Call _ cc' mArgs mRet mNextOpt mUwOpt =>
    cc' == cc && mArgs.length == args.length &&
    polyPlaceShapeMatches ret mRet &&
    mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩) &&
    mUwOpt == unwindOpt.map (fun b => ⟨mkName b⟩)
  | .Drop _ _ _ nb _ _ _ _, .Goto mNb => mNb == ⟨mkName nb⟩
  | .Drop _ _ _ _ _ _ _ _, .Call _ .Rust [_] (.Local _) (some _) _ => true
  | .CallIndirect _ cc args ret nextOpt unwindOpt, .Call _ cc' mArgs mRet mNextOpt mUwOpt =>
    cc' == cc && mArgs.length == args.length &&
    polyPlaceShapeMatches ret mRet &&
    mNextOpt == nextOpt.map (fun b => ⟨mkName b⟩) &&
    mUwOpt == unwindOpt.map (fun b => ⟨mkName b⟩)
  | .Return, .Return => true
  | .StartUnwind _ ub, .StartUnwind _ mUb => mUb == ⟨mkName ub⟩
  | .StopUnwind nb, .StopUnwind mNb => mNb == ⟨mkName nb⟩
  | .ResumeUnwind, .ResumeUnwind => true
  | _, _ => false

private def polyFunMatchesMonoFn (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (pf : PolyFunction) (mfn : Function) : Bool :=
  (mfn.args == pf.args.map (fun id => ⟨mkName id⟩)) &&
  (mfn.ret == ⟨mkName pf.ret⟩) &&
  (mfn.calling_convention == pf.callingConvention) &&
  (mfn.implicit_writes == pf.implicitWrites) &&
  (pf.locals.all fun (lid, _) => (mfn.locals.get ⟨mkName lid⟩).isSome) &&
  (pf.locals.all fun (lid, pty) =>
    match resolvePoly? T bundle env pty false with
    | .ok rty => mfn.locals.get ⟨mkName lid⟩ == some rty.ty
    | .error _ => false) &&
  match pf.specialOp? with
  | none =>
    (mfn.start == ⟨mkName pf.start⟩) &&
    (pf.blocks.all fun (bid, pbb) =>
      match mfn.blocks.get ⟨mkName bid⟩ with
      | some bb =>
        bb.kind == pbb.kind &&
        polyStmtsShapeMatches mfn.locals pbb.statements bb.statements &&
        polyTermShapeMatches pbb.terminator bb.terminator
      | none => false)
  | some _ =>
    mfn.start == ⟨mkName 0⟩

private def matchStaticGetterFn (gid : Nat) (gTy : Ty) (mfn : Function) : Bool :=
  mfn.args.isEmpty &&
  mfn.ret == ⟨mkName 0⟩ &&
  mfn.start == ⟨mkName 0⟩ &&
  mfn.calling_convention == .Rust &&
  mfn.implicit_writes == true &&
  mfn.locals.get ⟨mkName 0⟩ == some gTy &&
  match mfn.blocks.get ⟨mkName 0⟩ with
  | some bb0 =>
    bb0.kind == .Regular &&
    bb0.terminator == .Return &&
    bb0.statements ==
      [.Assign (.Local ⟨mkName 0⟩)
        (.Load (.Deref (.Constant (.GlobalPointer { name := ⟨mkName gid⟩, offset := Size.ZERO })
          (.Ptr (.Raw gTy.metaKind))) gTy))]
  | none => false

/-- Total, `Std.HashMap`-free `MonoTables` builder matching `PolyBundle` items to `prog`
    entries (checking explicit `extraFns`/`extraVTables` overrides first). -/
def buildMonoTablesForBundleProg (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (extraFns : List (MonoKey × FnName) := [])
    (extraVTables : List (VTableMonoKey × VTableName) := []) : MonoTables where
  fnOfKey k :=
    match (extraFns.find? (fun p => p.1 == k)).map Prod.snd with
    | some nm => some nm
    | none =>
      match findFun? bundle k.funId with
      | .ok pf => (prog.functions.entries.find? (fun p => polyFunMatchesMonoFn T bundle k.env pf p.2)).map Prod.fst
      | .error _ => none
  vtOfKey k :=
    match (extraVTables.find? (fun p => p.1 == k)).map Prod.snd with
    | some nm => some nm
    | none =>
      match findVTableDecl? bundle k.globalId with
      | .ok vtDecl =>
        match resolvePoly? T bundle k.env vtDecl.selfTy true with
        | .ok rSelf =>
          match rSelf.pointee.layout, rSelf.pointee.unsafe_cells with
          | .Sized sz al, .Sized cells =>
            (prog.vtables.entries.find? fun (_, vt) =>
              vt.trait_name == ⟨mkName vtDecl.traitId⟩ && vt.size == sz && vt.align == al &&
              vt.cells == cells && vt.methods.entries.length == vtDecl.methods.length).map Prod.fst
          | _, _ => none
        | .error _ => none
      | .error _ => none
  synthVtOf _ _ := none; builtinVtOf _ _ _ := none; dropShim _ _ _ := none
  vtableMethodShim _ _ _ _ _ := none; dynTrampoline _ _ _ _ _ _ := none; superGetter _ _ := none
  staticGetter gid gTy := (prog.functions.entries.find? (fun p => matchStaticGetterFn gid gTy p.2)).map Prod.fst
  builtinCopyClone _ _ := none; staticInitAddr _ _ := none; staticInitLock := none
  constInitCache _ _ := none; staticInitData _ := none
  globalOfId gid := if (prog.globals.get ⟨mkName gid⟩).isSome then some ⟨mkName gid⟩ else none

/-- Synthesize a backtracking `skipMask` for `StmtListCert.explicit` when `.auto` is ambiguous. -/
private def buildSkipMask? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (fnLocals : SpecMap LocalName Ty)
    (hints : List InstHint) : List PolyStatement → List Statement → Option (List Bool)
  | [], [] => some []
  | .Validate (.Local lid) false :: ss, mss =>
    let trySkip :=
      if canSkipValidate fnLocals lid then
        (buildSkipMask? T bundle prog tbl env fnLocals hints ss mss).map (true :: ·)
      else none
    match trySkip with
    | some m => some m
    | none =>
      match mss with
      | ms :: mss' =>
        match checkStmtInst T bundle prog tbl env hints (.Validate (.Local lid) false) ms with
        | some hints' =>
          (buildSkipMask? T bundle prog tbl env fnLocals hints' ss mss').map (false :: ·)
        | none => none
      | [] => none
  | s :: ss, ms :: mss' =>
    match checkStmtInst T bundle prog tbl env hints s ms with
    | some hints' => (buildSkipMask? T bundle prog tbl env fnLocals hints' ss mss').map (false :: ·)
    | none => none
  | _, _ => none

/-- Total tactic-time certificate synthesizer for `StandardFunInst`. -/
def buildStandardFunInstCert? (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (mfn : Function) :
    Option StandardFunInstCert := do
  let mut blockCerts : List (Nat × BlockCert) := []
  for (bid, pbb) in pf.blocks do
    let bb ← mfn.blocks.get ⟨mkName bid⟩
    if checkBlockInst T bundle prog tbl env mfn.locals {} pbb bb then
      pure ()
    else
      let mask ← buildSkipMask? T bundle prog tbl env mfn.locals [] pbb.statements bb.statements
      let bc : BlockCert := { stmtList := .explicit mask, hints := [] }
      if checkBlockInst T bundle prog tbl env mfn.locals bc pbb bb then
        blockCerts := blockCerts ++ [(bid, bc)]
      else
        none
  let cert : StandardFunInstCert := { blocks := blockCerts }
  if checkStandardFunInst T bundle prog tbl pf env mfn cert then
    some cert
  else none

end Synthesizers

/-! ## Section 5: Kernel-Verified Smoke Tests (`decide +kernel`) -/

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
    { id := 1, name := "gcd_loop_smoke", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0
      locals := [(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (5, 2)], args := [1, 2], ret := 0
      callingConvention := .Rust, start := 0, implicitWrites := false
      blocks := [
        (0, { statements := [.Validate (.Local 1) true, .Validate (.Local 2) true], terminator := .Goto 1, kind := .Regular }),
        (1, { statements := [.StorageLive 3, .Assign (.Local 3) (.BinOp (.Rel .Ne) (.Load (.Local 2)) (.Constant (.Int 0 smokeIntType) 0)), .Validate (.Local 3) false]
              terminator := .Switch (.UnOp (.Cast (.Transmute 0)) (.Load (.Local 3))) [(0, 3)] 2, kind := .Regular }),
        (2, { statements := [.StorageLive 4, .Assign (.Local 4) (.BinOp (.Int .Rem) (.Load (.Local 1)) (.Load (.Local 2))), .Assign (.Local 1) (.Load (.Local 2)), .Assign (.Local 2) (.Load (.Local 4)), .StorageDead 4, .StorageDead 3]
              terminator := .Goto 1, kind := .Regular }),
        (3, { statements := [.StorageDead 3, .StorageLive 5, .Assign (.Local 5) (.AddrOf (.Local 1) 2), .Validate (.Local 5) false]
              terminator := .Call (.Fun { funId := 0, typeArgs := [], constArgs := [], traitRefs := [] }) .Rust [.ByValue (.Load (.Local 1))] (.Local 0) (some 4) none, kind := .Regular }),
        (4, { statements := [.Validate (.Local 0) false, .StorageDead 5], terminator := .Return, kind := .Regular })] }
  ]
  startFn := some 1
}

private def smokeCalleeFn : Function := {
  locals := ((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ smokeU64Ty).2
  args := [⟨mkName 1⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, start := ⟨mkName 0⟩, implicit_writes := false
  blocks := (SpecMap.empty.insert ⟨mkName 0⟩ { statements := [.Validate (.Local ⟨mkName 1⟩) true, .Assign (.Local ⟨mkName 0⟩) (.Load (.Local ⟨mkName 1⟩))], terminator := .Return, kind := .Regular }).2
}

private def smokeGcdFn : Function :=
  let locs := ((((((SpecMap.empty.insert ⟨mkName 0⟩ smokeU64Ty).2.insert ⟨mkName 1⟩ smokeU64Ty).2.insert ⟨mkName 2⟩ smokeU64Ty).2.insert ⟨mkName 3⟩ .Bool).2.insert ⟨mkName 4⟩ smokeU64Ty).2.insert ⟨mkName 5⟩ smokeRefMutTy).2
  let blks := (((((SpecMap.empty.insert ⟨mkName 0⟩ {
      statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true], terminator := .Goto ⟨mkName 1⟩, kind := .Regular
    }).2.insert ⟨mkName 1⟩ {
      statements := [.StorageLive ⟨mkName 3⟩, .Assign (.Local ⟨mkName 3⟩) (.BinOp (.Rel .Ne) (.Load (.Local ⟨mkName 2⟩)) (.Constant (.Int 0) smokeU64Ty))]
      terminator := .Switch (.UnOp (.Cast (.Transmute smokeU64Ty)) (.Load (.Local ⟨mkName 3⟩))) ((SpecMap.empty.insert 0 ⟨mkName 3⟩).2) ⟨mkName 2⟩, kind := .Regular
    }).2.insert ⟨mkName 2⟩ {
      statements := [.StorageLive ⟨mkName 4⟩, .Assign (.Local ⟨mkName 4⟩) (.BinOp (.Int .Rem) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩))), .Assign (.Local ⟨mkName 1⟩) (.Load (.Local ⟨mkName 2⟩)), .Assign (.Local ⟨mkName 2⟩) (.Load (.Local ⟨mkName 4⟩)), .StorageDead ⟨mkName 4⟩, .StorageDead ⟨mkName 3⟩]
      terminator := .Goto ⟨mkName 1⟩, kind := .Regular
    }).2.insert ⟨mkName 3⟩ {
      statements := [.StorageDead ⟨mkName 3⟩, .StorageLive ⟨mkName 5⟩, .Assign (.Local ⟨mkName 5⟩) (.AddrOf (.Local ⟨mkName 1⟩) (.Ref .Mutable { layout := .Sized (Size.fromBytesConst 8) ⟨3⟩, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true })), .Validate (.Local ⟨mkName 5⟩) false]
      terminator := .Call (.Constant (.FnPointer ⟨mkName 10⟩) (.Ptr .FnPtr)) .Rust [.ByValue (.Load (.Local ⟨mkName 1⟩))] (.Local ⟨mkName 0⟩) (some ⟨mkName 4⟩) none, kind := .Regular
    }).2.insert ⟨mkName 4⟩ { statements := [.StorageDead ⟨mkName 5⟩], terminator := .Return, kind := .Regular }).2
  { locals := locs, args := [⟨mkName 1⟩, ⟨mkName 2⟩], ret := ⟨mkName 0⟩, calling_convention := .Rust, blocks := blks, start := ⟨mkName 0⟩, implicit_writes := false }

private def smokeProg : Program := {
  functions := ((SpecMap.empty.insert ⟨mkName 10⟩ smokeCalleeFn).2.insert ⟨mkName 11⟩ smokeGcdFn).2
  start := ⟨mkName 11⟩, globals := SpecMap.empty, traits := SpecMap.empty, vtables := SpecMap.empty
}

private def smokeEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }

private def smokeTbl : MonoTables :=
  buildMonoTablesForBundleProg MiniRust.X86_64 smokeBundle smokeProg
    (extraFns := [({ funId := 0, env := smokeEnv }, ⟨mkName 10⟩)])

theorem smoke_gcd_standardFunInst :
    StandardFunInst MiniRust.X86_64 smokeBundle smokeProg smokeTbl
      (smokeBundle.functions[1]' (by decide)) smokeEnv smokeGcdFn :=
  checkStandardFunInst_sound MiniRust.X86_64 (cert := {}) (by cbv)

example :
    (buildStandardFunInstCert? MiniRust.X86_64 smokeBundle smokeProg smokeTbl
      (smokeBundle.functions[0]' (by decide)) smokeEnv smokeCalleeFn).isSome = true := by
  cbv

end SmokeTests

end LLBC
