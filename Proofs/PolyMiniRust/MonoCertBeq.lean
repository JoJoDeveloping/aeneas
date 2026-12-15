import PolyMiniRust.MonoSpec

/-!
# Fuel-Bounded Kernel-Reducible Equality & `eq_of_beq` Lemmas for `MonoCert`

Provides 100% kernel-reducible (`Nat.rec` / `List.rec`, zero `WellFounded.fix`, zero
`Std.HashMap`) structural equality checkers `fastEq*` and their soundness theorems
(`fastEq* = true → a = b`), plus flat `eq_of_beq` helpers for `MiniRust` AST and
`PolyMiniRust` key types.

Used by `Proofs/PolyMiniRust/MonoCert.lean` (`MonoTables.ofCert`, `checkMonoInst`,
and `checkMonoInst_sound`).
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset IntrinsicLockOp IntrinsicOp)

/-! ## Section 1: List / Option / Prod / SpecSet / SpecMap Helpers -/

theorem list_find?_some_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {a : α}, xs.find? p = some a → a ∈ xs ∧ p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.find?] at h
    cases hx : p x with
    | true =>
      simp [hx] at h
      subst h
      exact ⟨List.Mem.head _, hx⟩
    | false =>
      simp [hx] at h
      obtain ⟨hmem, hpa⟩ := list_find?_some_mem p xs h
      exact ⟨List.Mem.tail _ hmem, hpa⟩

def fastEqList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && fastEqList eq xs ys
  | _, _ => false

theorem fastEqList_eq {α : Type} (eq : α → α → Bool)
    (heq : ∀ a b, eq a b = true → a = b) :
    ∀ {xs ys : List α}, fastEqList eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [fastEqList, Bool.and_eq_true] at h
    rw [heq x y h.1, fastEqList_eq eq heq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [fastEqList] at h

def fastEqOption {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => eq a b
  | _, _ => false

theorem fastEqOption_eq {α : Type} (eq : α → α → Bool)
    (heq : ∀ a b, eq a b = true → a = b) :
    ∀ {a b : Option α}, fastEqOption eq a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => congrArg some (heq a b h)
  | none, some _, h | some _, none, h => by simp [fastEqOption] at h

def fastEqProd {α β : Type} (eqA : α → α → Bool) (eqB : β → β → Bool) :
    α × β → α × β → Bool
  | (a1, b1), (a2, b2) => eqA a1 a2 && eqB b1 b2

theorem fastEqProd_eq {α β : Type} (eqA : α → α → Bool) (eqB : β → β → Bool)
    (ha : ∀ a1 a2, eqA a1 a2 = true → a1 = a2)
    (hb : ∀ b1 b2, eqB b1 b2 = true → b1 = b2)
    {p q : α × β} (h : fastEqProd eqA eqB p q = true) : p = q := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  simp only [fastEqProd, Bool.and_eq_true] at h
  rw [ha a1 a2 h.1, hb b1 b2 h.2]

def fastEqSpecSet {K : Type} (eqK : K → K → Bool) (a b : SpecSet K) : Bool :=
  fastEqList eqK a.elements b.elements

theorem fastEqSpecSet_eq {K : Type} (eqK : K → K → Bool)
    (hk : ∀ a b, eqK a b = true → a = b)
    {a b : SpecSet K} (h : fastEqSpecSet eqK a b = true) : a = b := by
  cases a; cases b
  exact congrArg SpecSet.mk (fastEqList_eq eqK hk h)

def fastEqSpecMap {K V : Type} (eqK : K → K → Bool) (eqV : V → V → Bool)
    (a b : SpecMap K V) : Bool :=
  fastEqList (fastEqProd eqK eqV) a.entries b.entries

theorem fastEqSpecMap_eq {K V : Type} (eqK : K → K → Bool) (eqV : V → V → Bool)
    (hk : ∀ a b, eqK a b = true → a = b)
    (hv : ∀ a b, eqV a b = true → a = b)
    {a b : SpecMap K V} (h : fastEqSpecMap eqK eqV a b = true) : a = b := by
  cases a; cases b
  exact congrArg SpecMap.mk (fastEqList_eq _ (fun _ _ hp => fastEqProd_eq eqK eqV hk hv hp) h)

/-! ## Section 2: Flat `eq_of_beq` Helpers -/

theorem name_eq_of_beq {a b : Name} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 => cases b with | mk r2 =>
  have h' : (r1 == r2) = true := h
  rw [beq_iff_eq] at h'; subst h'; rfl

theorem size_eq_of_beq {a b : Size} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Size.mk (Nat.eq_of_beq_eq_true h)

theorem align_eq_of_beq {a b : Align} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Align.mk (Nat.eq_of_beq_eq_true h)

theorem signedness_eq_of_beq {a b : Signedness} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem mutability_eq_of_beq {a b : Mutability} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem traitName_eq_of_beq {a b : TraitName} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg TraitName.mk (name_eq_of_beq h)

theorem traitMethodName_eq_of_beq {a b : TraitMethodName} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg TraitMethodName.mk (name_eq_of_beq h)

theorem fnName_eq_of_beq {a b : FnName} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg FnName.mk (name_eq_of_beq h)

theorem globalName_eq_of_beq {a b : GlobalName} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg GlobalName.mk (name_eq_of_beq h)

theorem vtableName_eq_of_beq {a b : VTableName} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg VTableName.mk (name_eq_of_beq h)

theorem localName_eq_of_beq {a b : LocalName} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg LocalName.mk (name_eq_of_beq h)

theorem bbName_eq_of_beq {a b : BbName} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg BbName.mk (name_eq_of_beq h)

theorem relocation_eq_of_beq {a b : Relocation} (h : (a == b) = true) : a = b := by
  cases a with | mk n1 o1 => cases b with | mk n2 o2 =>
  change (n1 == n2 && o1 == o2) = true at h
  simp only [Bool.and_eq_true] at h
  rw [globalName_eq_of_beq h.1, size_eq_of_beq h.2]

theorem constant_eq_of_beq {a b : Constant} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first
    | exact False.elim (Bool.noConfusion (by exact h : false = true))
    | exact congrArg Constant.Int (beq_iff_eq.mp h)
    | (rename_i b1 b2; cases b1 <;> cases b2 <;> first | rfl | exact absurd h (by decide))
    | exact congrArg Constant.GlobalPointer (relocation_eq_of_beq h)
    | exact congrArg Constant.FnPointer (fnName_eq_of_beq h)
    | exact congrArg Constant.VTablePointer (vtableName_eq_of_beq h)
    | exact congrArg Constant.PointerWithoutProvenance (beq_iff_eq.mp h)

theorem callingConvention_eq_of_beq {a b : CallingConvention} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bbKind_eq_of_beq {a b : BbKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem intUnOp_eq_of_beq {a b : IntUnOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem intBinOp_eq_of_beq {a b : IntBinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim (Bool.noConfusion (by exact h : false = true))

theorem intBinOpWithOverflow_eq_of_beq {a b : IntBinOpWithOverflow} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem relOp_eq_of_beq {a b : RelOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem intrinsicLockOp_eq_of_beq {a b : IntrinsicLockOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem intrinsicOp_eq_of_beq {a b : IntrinsicOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact False.elim (Bool.noConfusion (by exact h : false = true))
    | exact congrArg IntrinsicOp.AtomicFetchAndOp (intBinOp_eq_of_beq h)
    | exact congrArg IntrinsicOp.Lock (intrinsicLockOp_eq_of_beq h)

theorem intType_eq_of_beq {a b : IntType} (h : (a == b) = true) : a = b := by
  cases a with | mk s1 z1 => cases b with | mk s2 z2 =>
  change Bool.rec false (z1 == z2) (s1 == s2) = true at h
  cases hs1 : (s1 == s2)
  · simp [hs1] at h
  · simp [hs1] at h
    rw [signedness_eq_of_beq hs1, size_eq_of_beq h]

theorem primPattern_eq_of_beq {a b : PrimPattern} (h : (a == b) = true) : a = b := by
  cases a with
  | PatternedPtrNonNull =>
    cases b with
    | PatternedPtrNonNull => rfl
    | PatternedInt _ => exact False.elim (Bool.noConfusion (by exact h : false = true))
  | PatternedInt n1 =>
    cases b with
    | PatternedPtrNonNull => exact False.elim (Bool.noConfusion (by exact h : false = true))
    | PatternedInt n2 =>
      congr 1
      have h' : (n1 == n2) = true := h
      rw [beq_iff_eq] at h'
      exact h'

theorem tupleHeadLayout_eq_of_beq {a b : TupleHeadLayout} (h : (a == b) = true) : a = b := by
  cases a with | mk e1 a1 p1 => cases b with | mk e2 a2 p2 =>
  change Bool.rec false (Bool.rec false (p1 == p2) (a1 == a2)) (e1 == e2) = true at h
  cases h1 : (e1 == e2) <;> cases h2 : (a1 == a2) <;> simp [h1, h2] at h
  have hp : p1 = p2 := by
    cases p1 <;> cases p2
    · rfl
    · exact False.elim (Bool.noConfusion (by exact h : false = true))
    · exact False.elim (Bool.noConfusion (by exact h : false = true))
    · exact congrArg some (align_eq_of_beq h)
  rw [size_eq_of_beq h1, align_eq_of_beq h2, hp]

theorem pointerMetaKind_eq_of_beq {a b : PointerMetaKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact False.elim (Bool.noConfusion (by exact h : false = true))
    | exact congrArg PointerMetaKind.VTablePointer (traitName_eq_of_beq h)

theorem layoutStrategy_eq_of_beq : ∀ {a b : LayoutStrategy}, (a == b) = true → a = b
  | .Sized s1 a1, .Sized s2 a2, h => by
    change Bool.rec false (a1 == a2) (s1 == s2) = true at h
    cases h1 : (s1 == s2) <;> simp [h1] at h
    rw [size_eq_of_beq h1, align_eq_of_beq h]
  | .Slice s1 a1, .Slice s2 a2, h => by
    change Bool.rec false (a1 == a2) (s1 == s2) = true at h
    cases h1 : (s1 == s2) <;> simp [h1] at h
    rw [size_eq_of_beq h1, align_eq_of_beq h]
  | .TraitObject t1, .TraitObject t2, h => congrArg LayoutStrategy.TraitObject (traitName_eq_of_beq h)
  | .Tuple h1 t1, .Tuple h2 t2, h => by
    change Bool.rec false (t1 == t2) (h1 == h2) = true at h
    cases ha : (h1 == h2) <;> simp [ha] at h
    rw [tupleHeadLayout_eq_of_beq ha, layoutStrategy_eq_of_beq h]
  | .Sized .., .Slice .., h | .Sized .., .TraitObject .., h | .Sized .., .Tuple .., h
  | .Slice .., .Sized .., h | .Slice .., .TraitObject .., h | .Slice .., .Tuple .., h
  | .TraitObject .., .Sized .., h | .TraitObject .., .Slice .., h | .TraitObject .., .Tuple .., h
  | .Tuple .., .Sized .., h | .Tuple .., .Slice .., h | .Tuple .., .TraitObject .., h => by
    cases h

instance : LawfulBEq Size where
  eq_of_beq h := size_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq Align where
  eq_of_beq h := align_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq IntType where
  eq_of_beq h := intType_eq_of_beq h
  rfl {a} := by
    cases a with | mk s z =>
    have hs : (s == s) = true := by cases s <;> rfl
    change Bool.rec false (z == z) (s == s) = true
    rw [hs]; exact beq_self_eq_true z

instance : LawfulBEq PrimPattern where
  eq_of_beq h := primPattern_eq_of_beq h
  rfl {a} := by
    cases a with
    | PatternedInt n => change (n == n) = true; exact beq_self_eq_true n
    | PatternedPtrNonNull => rfl

instance : LawfulBEq GlobalName where
  eq_of_beq h := globalName_eq_of_beq h
  rfl {a} := by cases a with | mk r => cases r with | mk u => change (u == u) = true; exact beq_self_eq_true u

instance : LawfulBEq Relocation where
  eq_of_beq h := relocation_eq_of_beq h
  rfl {a} := by
    cases a with | mk n o =>
    change (n == n && o == o) = true
    rw [beq_self_eq_true n, beq_self_eq_true o]; rfl

theorem unsafeCellStrategy_eq_of_beq : ∀ {a b : UnsafeCellStrategy}, (a == b) = true → a = b
  | .Sized c1, .Sized c2, h => by
    have h' : (c1 == c2) = true := h; rw [beq_iff_eq] at h'; rw [h']
  | .Slice c1, .Slice c2, h => by
    have h' : (c1 == c2) = true := h; rw [beq_iff_eq] at h'; rw [h']
  | .TraitObject, .TraitObject, _ => rfl
  | .Tuple h1 t1, .Tuple h2 t2, h => by
    change Bool.rec false (t1 == t2) (h1 == h2) = true at h
    cases ha : (h1 == h2) <;> simp [ha] at h
    have ha' : h1 = h2 := beq_iff_eq.mp ha
    rw [ha', unsafeCellStrategy_eq_of_beq h]
  | .Sized .., .Slice .., h | .Sized .., .TraitObject, h | .Sized .., .Tuple .., h
  | .Slice .., .Sized .., h | .Slice .., .TraitObject, h | .Slice .., .Tuple .., h
  | .TraitObject, .Sized .., h | .TraitObject, .Slice .., h | .TraitObject, .Tuple .., h
  | .Tuple .., .Sized .., h | .Tuple .., .Slice .., h | .Tuple .., .TraitObject, h => by
    cases h

theorem pointeeInfo_eq_of_beq {a b : PointeeInfo} (h : (a == b) = true) : a = b := by
  cases a with | mk l1 i1 u1 f1 p1 => cases b with | mk l2 i2 u2 f2 p2 =>
  change Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (p1 == p2) (f1 == f2)) (u1 == u2)) (i1 == i2)) (l1 == l2) = true at h
  cases hl : (l1 == l2) <;> cases hi : (i1 == i2) <;> cases hu : (u1 == u2) <;> cases hf : (f1 == f2) <;>
    simp [hl, hi, hu, hf] at h
  have hi' : i1 = i2 := by cases i1 <;> cases i2 <;> first | rfl | cases hi
  have hf' : f1 = f2 := by cases f1 <;> cases f2 <;> first | rfl | cases hf
  have hp' : p1 = p2 := by cases p1 <;> cases p2 <;> first | rfl | cases h
  rw [layoutStrategy_eq_of_beq hl, hi', unsafeCellStrategy_eq_of_beq hu, hf', hp']

theorem ptrType_eq_of_beq {a b : PtrType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try (simp [BEq.beq, MiniRust.instBEqPtrType.beq] at h; done)
  · rename_i m1 p1 m2 p2
    change Bool.rec false (p1 == p2) (m1 == m2) = true at h
    cases hm : (m1 == m2) <;> simp [hm] at h
    rw [mutability_eq_of_beq hm, pointeeInfo_eq_of_beq h]
  · exact congrArg PtrType.Box (pointeeInfo_eq_of_beq h)
  · exact congrArg PtrType.Raw (pointerMetaKind_eq_of_beq h)
  · rfl
  · exact congrArg PtrType.VTablePtr (traitName_eq_of_beq h)

/-! ## Section 3: Fuel-Bounded Kernel-Reducible `Discriminator`, `Ty`, and `MiniRust` AST Equality -/

def fastEqDiscChildren (rec : Discriminator → Discriminator → Bool) :
    List ((Int × Int) × Discriminator) → List ((Int × Int) × Discriminator) → Bool
  | [], [] => true
  | (k1, d1) :: r1, (k2, d2) :: r2 => k1 == k2 && rec d1 d2 && fastEqDiscChildren rec r1 r2
  | _, _ => false

def fastEqDisc : Nat → Discriminator → Discriminator → Bool
  | 0, _, _ => false
  | _ + 1, .Known a, .Known b => a == b
  | _ + 1, .Invalid, .Invalid => true
  | fuel + 1, .Branch o1 t1 f1 ⟨e1⟩, .Branch o2 t2 f2 ⟨e2⟩ =>
    o1 == o2 && t1 == t2 && fastEqDisc fuel f1 f2 && fastEqDiscChildren (fastEqDisc fuel) e1 e2
  | _ + 1, _, _ => false

private theorem fastEqDiscChildren_eq (rec : Discriminator → Discriminator → Bool)
    (hrec : ∀ a b, rec a b = true → a = b) :
    ∀ {xs ys : List ((Int × Int) × Discriminator)},
      fastEqDiscChildren rec xs ys = true → xs = ys
  | [], [], _ => rfl
  | (k1, d1) :: r1, (k2, d2) :: r2, h => by
    simp only [fastEqDiscChildren, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, hrec d1 d2 h.1.2, fastEqDiscChildren_eq rec hrec h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [fastEqDiscChildren] at h

theorem fastEqDisc_eq (fuel : Nat) : ∀ {a b : Discriminator}, fastEqDisc fuel a b = true → a = b := by
  induction fuel with
  | zero => intro a b h; simp [fastEqDisc] at h
  | succ fuel ih =>
    intro a b h
    cases a <;> cases b <;> try (simp [fastEqDisc] at h; done)
    · simp only [fastEqDisc, beq_iff_eq] at h; rw [h]
    · rfl
    · rename_i o1 t1 f1 c1 o2 t2 f2 c2
      cases c1 with | mk e1 =>
      cases c2 with | mk e2 =>
      simp only [fastEqDisc, Bool.and_eq_true] at h
      have h1 := size_eq_of_beq h.1.1.1
      have h2 := intType_eq_of_beq h.1.1.2
      have h3 := ih h.1.2
      have h4 := fastEqDiscChildren_eq _ (fun _ _ hx => ih hx) h.2
      subst h1; subst h2; subst h3; subst h4; rfl

def fastEqTyFields (rec : Ty → Ty → Bool) : List (Offset × Ty) → List (Offset × Ty) → Bool
  | [], [] => true
  | (o1, t1) :: r1, (o2, t2) :: r2 => o1 == o2 && rec t1 t2 && fastEqTyFields rec r1 r2
  | _, _ => false

def fastEqTyVariants (rec : Ty → Ty → Bool) : List (Int × Variant) → List (Int × Variant) → Bool
  | [], [] => true
  | (d1, ⟨t1, tag1⟩) :: r1, (d2, ⟨t2, tag2⟩) :: r2 =>
    d1 == d2 && rec t1 t2 && fastEqSpecMap (· == ·) (· == ·) tag1 tag2 &&
    fastEqTyVariants rec r1 r2
  | _, _ => false

def fastEqTy : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | _ + 1, .Int a, .Int b => a == b
  | _ + 1, .Bool, .Bool => true
  | _ + 1, .Ptr a, .Ptr b => a == b
  | fuel + 1, .PatternedPrim t1 p1, .PatternedPrim t2 p2 => fastEqTy fuel t1 t2 && p1 == p2
  | fuel + 1, .Tuple f1 l1 u1, .Tuple f2 l2 u2 =>
    fastEqTyFields (fastEqTy fuel) f1 f2 && l1 == l2 && fastEqOption (fastEqTy fuel) u1 u2
  | fuel + 1, .Array e1 c1, .Array e2 c2 => fastEqTy fuel e1 e2 && c1 == c2
  | fuel + 1, .Slice e1, .Slice e2 => fastEqTy fuel e1 e2
  | fuel + 1, .Union f1 c1 s1 a1, .Union f2 c2 s2 a2 =>
    fastEqTyFields (fastEqTy fuel) f1 f2 && c1 == c2 && s1 == s2 && a1 == a2
  | fuel + 1, .Enum ⟨v1⟩ dt1 disc1 s1 a1, .Enum ⟨v2⟩ dt2 disc2 s2 a2 =>
    fastEqTyVariants (fastEqTy fuel) v1 v2 && dt1 == dt2 &&
    fastEqDisc fuel disc1 disc2 && s1 == s2 && a1 == a2
  | _ + 1, .TraitObject n1, .TraitObject n2 => n1 == n2
  | _ + 1, _, _ => false

private theorem fastEqTyFields_eq (rec : Ty → Ty → Bool) (hrec : ∀ a b, rec a b = true → a = b) :
    ∀ {xs ys : List (Offset × Ty)}, fastEqTyFields rec xs ys = true → xs = ys
  | [], [], _ => rfl
  | (o1, t1) :: r1, (o2, t2) :: r2, h => by
    simp only [fastEqTyFields, Bool.and_eq_true] at h
    rw [size_eq_of_beq h.1.1, hrec t1 t2 h.1.2, fastEqTyFields_eq rec hrec h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [fastEqTyFields] at h

private theorem fastEqTyVariants_eq (rec : Ty → Ty → Bool) (hrec : ∀ a b, rec a b = true → a = b) :
    ∀ {xs ys : List (Int × Variant)}, fastEqTyVariants rec xs ys = true → xs = ys
  | [], [], _ => rfl
  | (d1, ⟨t1, tag1⟩) :: r1, (d2, ⟨t2, tag2⟩) :: r2, h => by
    simp only [fastEqTyVariants, Bool.and_eq_true] at h
    have hd : d1 = d2 := beq_iff_eq.mp h.1.1.1
    have ht : t1 = t2 := hrec t1 t2 h.1.1.2
    have htag : tag1 = tag2 :=
      fastEqSpecMap_eq (· == ·) (· == ·) (fun _ _ hx => size_eq_of_beq hx)
        (fun a b hx => by
          rcases a with ⟨it1, v1⟩; rcases b with ⟨it2, v2⟩
          change (it1 == it2 && v1 == v2) = true at hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          rw [hx.1, hx.2]) h.1.2
    rw [hd, ht, htag, fastEqTyVariants_eq rec hrec h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [fastEqTyVariants] at h

theorem fastEqTy_eq (fuel : Nat) : ∀ {a b : Ty}, fastEqTy fuel a b = true → a = b := by
  induction fuel with
  | zero => intro a b h; simp [fastEqTy] at h
  | succ fuel ih =>
    intro a b h
    cases a <;> cases b <;> try (simp [fastEqTy] at h; done)
    · exact congrArg Ty.Int (intType_eq_of_beq h)
    · rfl
    · exact congrArg Ty.Ptr (ptrType_eq_of_beq h)
    · simp only [fastEqTy, Bool.and_eq_true] at h
      rw [ih h.1, primPattern_eq_of_beq h.2]
    · simp only [fastEqTy, Bool.and_eq_true] at h
      rw [fastEqTyFields_eq _ (fun _ _ hx => ih hx) h.1.1,
          tupleHeadLayout_eq_of_beq h.1.2,
          fastEqOption_eq _ (fun _ _ hx => ih hx) h.2]
    · simp only [fastEqTy, Bool.and_eq_true, beq_iff_eq] at h
      rw [ih h.1, h.2]
    · exact congrArg Ty.Slice (ih h)
    · simp only [fastEqTy, Bool.and_eq_true] at h
      have hc : _ = _ := beq_iff_eq.mp h.1.1.2
      rw [fastEqTyFields_eq _ (fun _ _ hx => ih hx) h.1.1.1, hc,
          size_eq_of_beq h.1.2, align_eq_of_beq h.2]
    · rename_i v1 _ _ _ _ v2 _ _ _ _
      cases v1; cases v2
      simp only [fastEqTy, Bool.and_eq_true] at h
      rw [fastEqTyVariants_eq _ (fun _ _ hx => ih hx) h.1.1.1.1,
          intType_eq_of_beq h.1.1.1.2, fastEqDisc_eq fuel h.1.1.2,
          size_eq_of_beq h.1.2, align_eq_of_beq h.2]
    · exact congrArg Ty.TraitObject (traitName_eq_of_beq h)

def fastEqCastOp (fuel : Nat) : CastOp → CastOp → Bool
  | .IntToInt a, .IntToInt b => a == b
  | .Transmute a, .Transmute b => fastEqTy fuel a b
  | _, _ => false

theorem fastEqCastOp_eq (fuel : Nat) {a b : CastOp} (h : fastEqCastOp fuel a b = true) : a = b := by
  cases a <;> cases b <;> simp [fastEqCastOp] at h
  · exact congrArg CastOp.IntToInt h
  · exact congrArg CastOp.Transmute (fastEqTy_eq fuel h)

def fastEqUnOp (fuel : Nat) : UnOp → UnOp → Bool
  | .Int a, .Int b => a == b
  | .Cast a, .Cast b => fastEqCastOp fuel a b
  | .GetThinPointer, .GetThinPointer => true
  | .GetMetadata, .GetMetadata => true
  | .ComputeSize a, .ComputeSize b => fastEqTy fuel a b
  | .ComputeAlign a, .ComputeAlign b => fastEqTy fuel a b
  | .VTableMethodLookup a, .VTableMethodLookup b => a == b
  | _, _ => false

theorem fastEqUnOp_eq (fuel : Nat) {a b : UnOp} (h : fastEqUnOp fuel a b = true) : a = b := by
  cases a <;> cases b <;> simp [fastEqUnOp] at h
  · exact congrArg UnOp.Int (intUnOp_eq_of_beq h)
  · exact congrArg UnOp.Cast (fastEqCastOp_eq fuel h)
  · rfl
  · rfl
  · exact congrArg UnOp.ComputeSize (fastEqTy_eq fuel h)
  · exact congrArg UnOp.ComputeAlign (fastEqTy_eq fuel h)
  · exact congrArg UnOp.VTableMethodLookup (traitMethodName_eq_of_beq h)

def fastEqBinOp : BinOp → BinOp → Bool
  | .Int a, .Int b => a == b
  | .IntWithOverflow a, .IntWithOverflow b => a == b
  | .Rel a, .Rel b => a == b
  | .PtrOffset a, .PtrOffset b => a == b
  | .PtrOffsetFrom a1 b1, .PtrOffsetFrom a2 b2 => a1 == a2 && b1 == b2
  | .ConstructWidePointer a, .ConstructWidePointer b => a == b
  | _, _ => false

theorem fastEqBinOp_eq {a b : BinOp} (h : fastEqBinOp a b = true) : a = b := by
  cases a <;> cases b <;> simp [fastEqBinOp] at h
  · exact congrArg BinOp.Int (intBinOp_eq_of_beq h)
  · exact congrArg BinOp.IntWithOverflow (intBinOpWithOverflow_eq_of_beq h)
  · exact congrArg BinOp.Rel (relOp_eq_of_beq h)
  · exact congrArg BinOp.PtrOffset h
  · rcases h with ⟨h1, h2⟩; rw [h1, h2]
  · exact congrArg BinOp.ConstructWidePointer (ptrType_eq_of_beq h)

mutual
  def fastEqValueExpr : Nat → ValueExpr → ValueExpr → Bool
    | 0, _, _ => false
    | fuel + 1, .Constant c1 t1, .Constant c2 t2 => c1 == c2 && fastEqTy fuel t1 t2
    | fuel + 1, .Tuple e1 t1, .Tuple e2 t2 =>
      fastEqList (fastEqValueExpr fuel) e1 e2 && fastEqTy fuel t1 t2
    | fuel + 1, .Union f1 e1 t1, .Union f2 e2 t2 =>
      f1 == f2 && fastEqValueExpr fuel e1 e2 && fastEqTy fuel t1 t2
    | fuel + 1, .Variant d1 e1 t1, .Variant d2 e2 t2 =>
      d1 == d2 && fastEqValueExpr fuel e1 e2 && fastEqTy fuel t1 t2
    | fuel + 1, .GetDiscriminant p1, .GetDiscriminant p2 => fastEqPlaceExpr fuel p1 p2
    | fuel + 1, .Load p1, .Load p2 => fastEqPlaceExpr fuel p1 p2
    | fuel + 1, .AddrOf p1 t1, .AddrOf p2 t2 => fastEqPlaceExpr fuel p1 p2 && t1 == t2
    | fuel + 1, .UnOp o1 e1, .UnOp o2 e2 => fastEqUnOp fuel o1 o2 && fastEqValueExpr fuel e1 e2
    | fuel + 1, .BinOp o1 l1 r1, .BinOp o2 l2 r2 =>
      fastEqBinOp o1 o2 && fastEqValueExpr fuel l1 l2 && fastEqValueExpr fuel r1 r2
    | _ + 1, _, _ => false

  def fastEqPlaceExpr : Nat → PlaceExpr → PlaceExpr → Bool
    | 0, _, _ => false
    | _ + 1, .Local n1, .Local n2 => n1 == n2
    | fuel + 1, .Deref e1 t1, .Deref e2 t2 => fastEqValueExpr fuel e1 e2 && fastEqTy fuel t1 t2
    | fuel + 1, .Field r1 f1, .Field r2 f2 => fastEqPlaceExpr fuel r1 r2 && f1 == f2
    | fuel + 1, .Index r1 i1, .Index r2 i2 =>
      fastEqPlaceExpr fuel r1 r2 && fastEqValueExpr fuel i1 i2
    | fuel + 1, .Downcast r1 d1, .Downcast r2 d2 => fastEqPlaceExpr fuel r1 r2 && d1 == d2
    | _ + 1, _, _ => false
end

theorem fastEqExpr_eq (fuel : Nat) :
    (∀ {a b : ValueExpr}, fastEqValueExpr fuel a b = true → a = b) ∧
    (∀ {a b : PlaceExpr}, fastEqPlaceExpr fuel a b = true → a = b) := by
  induction fuel with
  | zero =>
    constructor <;> intro a b h <;> simp [fastEqValueExpr, fastEqPlaceExpr] at h
  | succ fuel ih =>
    constructor
    · intro a b h
      cases a <;> cases b <;> try (simp [fastEqValueExpr] at h; done)
      · simp only [fastEqValueExpr, Bool.and_eq_true] at h
        rw [constant_eq_of_beq h.1, fastEqTy_eq fuel h.2]
      · simp only [fastEqValueExpr, Bool.and_eq_true] at h
        rw [fastEqList_eq _ (fun _ _ hx => ih.1 hx) h.1, fastEqTy_eq fuel h.2]
      · simp only [fastEqValueExpr, Bool.and_eq_true] at h
        rw [beq_iff_eq.mp h.1.1, ih.1 h.1.2, fastEqTy_eq fuel h.2]
      · simp only [fastEqValueExpr, Bool.and_eq_true] at h
        rw [beq_iff_eq.mp h.1.1, ih.1 h.1.2, fastEqTy_eq fuel h.2]
      · exact congrArg ValueExpr.GetDiscriminant (ih.2 h)
      · exact congrArg ValueExpr.Load (ih.2 h)
      · simp only [fastEqValueExpr, Bool.and_eq_true] at h
        rw [ih.2 h.1, ptrType_eq_of_beq h.2]
      · simp only [fastEqValueExpr, Bool.and_eq_true] at h
        rw [fastEqUnOp_eq fuel h.1, ih.1 h.2]
      · simp only [fastEqValueExpr, Bool.and_eq_true] at h
        rw [fastEqBinOp_eq h.1.1, ih.1 h.1.2, ih.1 h.2]
    · intro a b h
      cases a <;> cases b <;> try (simp [fastEqPlaceExpr] at h; done)
      · exact congrArg PlaceExpr.Local (localName_eq_of_beq h)
      · simp only [fastEqPlaceExpr, Bool.and_eq_true] at h
        rw [ih.1 h.1, fastEqTy_eq fuel h.2]
      · simp only [fastEqPlaceExpr, Bool.and_eq_true] at h
        rw [ih.2 h.1, beq_iff_eq.mp h.2]
      · simp only [fastEqPlaceExpr, Bool.and_eq_true] at h
        rw [ih.2 h.1, ih.1 h.2]
      · simp only [fastEqPlaceExpr, Bool.and_eq_true] at h
        rw [ih.2 h.1, beq_iff_eq.mp h.2]

theorem fastEqValueExpr_eq (fuel : Nat) {a b : ValueExpr}
    (h : fastEqValueExpr fuel a b = true) : a = b :=
  (fastEqExpr_eq fuel).1 h

theorem fastEqPlaceExpr_eq (fuel : Nat) {a b : PlaceExpr}
    (h : fastEqPlaceExpr fuel a b = true) : a = b :=
  (fastEqExpr_eq fuel).2 h

def fastEqArgExpr (fuel : Nat) : ArgumentExpr → ArgumentExpr → Bool
  | .ByValue a, .ByValue b => fastEqValueExpr fuel a b
  | .InPlace a, .InPlace b => fastEqPlaceExpr fuel a b
  | _, _ => false

theorem fastEqArgExpr_eq (fuel : Nat) {a b : ArgumentExpr}
    (h : fastEqArgExpr fuel a b = true) : a = b := by
  cases a <;> cases b <;> simp [fastEqArgExpr] at h
  · exact congrArg ArgumentExpr.ByValue (fastEqValueExpr_eq fuel h)
  · exact congrArg ArgumentExpr.InPlace (fastEqPlaceExpr_eq fuel h)

def fastEqStatement (fuel : Nat) : Statement → Statement → Bool
  | .Assign d1 s1, .Assign d2 s2 => fastEqPlaceExpr fuel d1 d2 && fastEqValueExpr fuel s1 s2
  | .PlaceMention p1, .PlaceMention p2 => fastEqPlaceExpr fuel p1 p2
  | .SetDiscriminant d1 v1, .SetDiscriminant d2 v2 => fastEqPlaceExpr fuel d1 d2 && v1 == v2
  | .Validate p1 f1, .Validate p2 f2 => fastEqPlaceExpr fuel p1 p2 && f1 == f2
  | .Deinit p1, .Deinit p2 => fastEqPlaceExpr fuel p1 p2
  | .StorageLive l1, .StorageLive l2 => l1 == l2
  | .StorageDead l1, .StorageDead l2 => l1 == l2
  | _, _ => false

theorem fastEqStatement_eq (fuel : Nat) {a b : Statement}
    (h : fastEqStatement fuel a b = true) : a = b := by
  cases a <;> cases b <;> simp [fastEqStatement] at h
  · rw [fastEqPlaceExpr_eq fuel h.1, fastEqValueExpr_eq fuel h.2]
  · exact congrArg Statement.PlaceMention (fastEqPlaceExpr_eq fuel h)
  · rw [fastEqPlaceExpr_eq fuel h.1, h.2]
  · rw [fastEqPlaceExpr_eq fuel h.1, h.2]
  · exact congrArg Statement.Deinit (fastEqPlaceExpr_eq fuel h)
  · exact congrArg Statement.StorageLive (localName_eq_of_beq h)
  · exact congrArg Statement.StorageDead (localName_eq_of_beq h)

def fastEqTerminator (fuel : Nat) : Terminator → Terminator → Bool
  | .Goto a, .Goto b => a == b
  | .Switch v1 c1 f1, .Switch v2 c2 f2 =>
    fastEqValueExpr fuel v1 v2 &&
    fastEqSpecMap (· == ·) (· == ·) c1 c2 &&
    f1 == f2
  | .Unreachable, .Unreachable => true
  | .Intrinsic i1 a1 r1 n1, .Intrinsic i2 a2 r2 n2 =>
    i1 == i2 && fastEqList (fastEqValueExpr fuel) a1 a2 &&
    fastEqPlaceExpr fuel r1 r2 && fastEqOption (· == ·) n1 n2
  | .Call f1 c1 a1 r1 n1 u1, .Call f2 c2 a2 r2 n2 u2 =>
    fastEqValueExpr fuel f1 f2 && c1 == c2 &&
    fastEqList (fastEqArgExpr fuel) a1 a2 &&
    fastEqPlaceExpr fuel r1 r2 &&
    fastEqOption (· == ·) n1 n2 &&
    fastEqOption (· == ·) u1 u2
  | .Return, .Return => true
  | .StartUnwind p1 u1, .StartUnwind p2 u2 => fastEqValueExpr fuel p1 p2 && u1 == u2
  | .StopUnwind a, .StopUnwind b => a == b
  | .ResumeUnwind, .ResumeUnwind => true
  | _, _ => false

theorem fastEqTerminator_eq (fuel : Nat) {a b : Terminator}
    (h : fastEqTerminator fuel a b = true) : a = b := by
  cases a <;> cases b <;> simp [fastEqTerminator] at h
  · exact congrArg Terminator.Goto (bbName_eq_of_beq h)
  · rw [fastEqValueExpr_eq fuel h.1.1,
        fastEqSpecMap_eq (· == ·) (· == ·) (fun _ _ hx => beq_iff_eq.mp hx)
          (fun _ _ hx => bbName_eq_of_beq hx) h.1.2,
        bbName_eq_of_beq h.2]
  · rfl
  · rw [intrinsicOp_eq_of_beq h.1.1.1,
        fastEqList_eq _ (fun _ _ hx => fastEqValueExpr_eq fuel hx) h.1.1.2,
        fastEqPlaceExpr_eq fuel h.1.2,
        fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) h.2]
  · rw [fastEqValueExpr_eq fuel h.1.1.1.1.1,
        callingConvention_eq_of_beq h.1.1.1.1.2,
        fastEqList_eq _ (fun _ _ hx => fastEqArgExpr_eq fuel hx) h.1.1.1.2,
        fastEqPlaceExpr_eq fuel h.1.1.2,
        fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) h.1.2,
        fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) h.2]
  · rfl
  · rw [fastEqValueExpr_eq fuel h.1, bbName_eq_of_beq h.2]
  · exact congrArg Terminator.StopUnwind (bbName_eq_of_beq h)
  · rfl

def fastEqBasicBlock (fuel : Nat) (a b : BasicBlock) : Bool :=
  fastEqList (fastEqStatement fuel) a.statements b.statements &&
  fastEqTerminator fuel a.terminator b.terminator &&
  a.kind == b.kind

theorem fastEqBasicBlock_eq (fuel : Nat) {a b : BasicBlock}
    (h : fastEqBasicBlock fuel a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqBasicBlock, Bool.and_eq_true] at h
  rw [fastEqList_eq _ (fun _ _ hx => fastEqStatement_eq fuel hx) h.1.1,
      fastEqTerminator_eq fuel h.1.2,
      bbKind_eq_of_beq h.2]

def fastEqFunction (fuel : Nat) (a b : Function) : Bool :=
  fastEqSpecMap (· == ·) (fastEqTy fuel) a.locals b.locals &&
  fastEqList (· == ·) a.args b.args &&
  a.ret == b.ret &&
  a.calling_convention == b.calling_convention &&
  fastEqSpecMap (· == ·) (fastEqBasicBlock fuel) a.blocks b.blocks &&
  a.start == b.start &&
  a.implicit_writes == b.implicit_writes

theorem fastEqFunction_eq (fuel : Nat) {a b : Function}
    (h : fastEqFunction fuel a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqFunction, Bool.and_eq_true] at h
  have h1 := fastEqSpecMap_eq (· == ·) (fastEqTy fuel) (fun _ _ hx => localName_eq_of_beq hx)
    (fun _ _ hx => fastEqTy_eq fuel hx) h.1.1.1.1.1.1
  have h2 := fastEqList_eq _ (fun _ _ hx => localName_eq_of_beq hx) h.1.1.1.1.1.2
  have h3 := localName_eq_of_beq h.1.1.1.1.2
  have h4 := callingConvention_eq_of_beq h.1.1.1.2
  have h5 := fastEqSpecMap_eq (· == ·) (fastEqBasicBlock fuel) (fun _ _ hx => bbName_eq_of_beq hx)
    (fun _ _ hx => fastEqBasicBlock_eq fuel hx) h.1.1.2
  have h6 := bbName_eq_of_beq h.1.2
  have h7 : _ = _ := beq_iff_eq.mp h.2
  rw [h1, h2, h3, h4, h5, h6, h7]

def fastEqGlobal (a b : Global) : Bool :=
  a.bytes == b.bytes &&
  fastEqList (fastEqProd (· == ·) (· == ·)) a.relocations b.relocations &&
  a.align == b.align

theorem fastEqGlobal_eq {a b : Global} (h : fastEqGlobal a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqGlobal, Bool.and_eq_true, beq_iff_eq] at h
  have h2 := fastEqList_eq _ (fun _ _ hx =>
    fastEqProd_eq (· == ·) (· == ·) (fun _ _ hx => size_eq_of_beq hx) (fun _ _ hx => relocation_eq_of_beq hx) hx) h.1.2
  rw [h.1.1, h2, h.2]

def fastEqVTable (a b : VTable) : Bool :=
  a.trait_name == b.trait_name &&
  a.size == b.size &&
  a.align == b.align &&
  a.cells == b.cells &&
  fastEqSpecMap (· == ·) (· == ·) a.methods b.methods

theorem fastEqVTable_eq {a b : VTable} (h : fastEqVTable a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqVTable, Bool.and_eq_true] at h
  have hc : _ = _ := beq_iff_eq.mp h.1.2
  have h5 := fastEqSpecMap_eq (· == ·) (· == ·)
    (fun _ _ hx => traitMethodName_eq_of_beq hx) (fun _ _ hx => fnName_eq_of_beq hx) h.2
  rw [traitName_eq_of_beq h.1.1.1.1, size_eq_of_beq h.1.1.1.2, align_eq_of_beq h.1.1.2, hc, h5]

def fastEqTraitMap (a b : SpecMap TraitName (SpecSet TraitMethodName)) : Bool :=
  fastEqSpecMap (· == ·) (fastEqSpecSet (· == ·)) a b

theorem fastEqTraitMap_eq {a b : SpecMap TraitName (SpecSet TraitMethodName)}
    (h : fastEqTraitMap a b = true) : a = b :=
  fastEqSpecMap_eq (· == ·) (fastEqSpecSet (· == ·))
    (fun _ _ hx => traitName_eq_of_beq hx)
    (fun _ _ hx => fastEqSpecSet_eq (· == ·) (fun _ _ hy => traitMethodName_eq_of_beq hy) hx) h

/-! ## Section 4: Fuel-Bounded Strict Equality for `PolyMiniRust` Keys & Environments -/

mutual
  def fastEqFnDefKey : Nat → FnDefKey → FnDefKey → Bool
    | 0, _, _ => false
    | fuel + 1, .fun f1 ts1 cs1, .fun f2 ts2 cs2 =>
      f1 == f2 && cs1 == cs2 && fastEqList (fastEqNominalTyKey fuel) ts1 ts2
    | fuel + 1, .trait t1 m1 s1 ts1 cs1, .trait t2 m2 s2 ts2 cs2 =>
      t1 == t2 && m1 == m2 && fastEqOption (fastEqNominalTyKey fuel) s1 s2 &&
      cs1 == cs2 && fastEqList (fastEqNominalTyKey fuel) ts1 ts2
    | fuel + 1, .builtin g1 ts1 cs1, .builtin g2 ts2 cs2 =>
      g1 == g2 && cs1 == cs2 && fastEqList (fastEqNominalTyKey fuel) ts1 ts2
    | _ + 1, .generic, .generic => true
    | _ + 1, _, _ => false

  def fastEqNominalTyKey : Nat → NominalTyKey → NominalTyKey → Bool
    | 0, _, _ => false
    | _ + 1, .int a pa, .int b pb => a == b && pa == pb
    | _ + 1, .bool, .bool => true
    | _ + 1, .char, .char => true
    | _ + 1, .rawByte, .rawByte => true
    | _ + 1, .never, .never => true
    | _ + 1, .str, .str => true
    | fuel + 1, .ref m1 p1, .ref m2 p2 => m1 == m2 && fastEqNominalTyKey fuel p1 p2
    | fuel + 1, .rawPtr m1 p1, .rawPtr m2 p2 => m1 == m2 && fastEqNominalTyKey fuel p1 p2
    | fuel + 1, .box p1 a1, .box p2 a2 =>
      fastEqNominalTyKey fuel p1 p2 && fastEqOption (fastEqNominalTyKey fuel) a1 a2
    | fuel + 1, .nonNull p1, .nonNull p2 => fastEqNominalTyKey fuel p1 p2
    | fuel + 1, .dynMetadata p1, .dynMetadata p2 => fastEqNominalTyKey fuel p1 p2
    | _ + 1, .vtablePtr t1, .vtablePtr t2 => t1 == t2
    | fuel + 1, .fnDef k1, .fnDef k2 => fastEqFnDefKey fuel k1 k2
    | fuel + 1, .fnPtr a1 i1 o1 b1, .fnPtr a2 i2 o2 b2 =>
      a1 == a2 && b1 == b2 && fastEqList (fastEqNominalTyKey fuel) i1 i2 &&
      fastEqOption (fastEqNominalTyKey fuel) o1 o2
    | fuel + 1, .array e1 l1, .array e2 l2 => l1 == l2 && fastEqNominalTyKey fuel e1 e2
    | fuel + 1, .slice e1, .slice e2 => fastEqNominalTyKey fuel e1 e2
    | fuel + 1, .pattern b1 p1, .pattern b2 p2 => p1 == p2 && fastEqNominalTyKey fuel b1 b2
    | fuel + 1, .ptrMetadata p1, .ptrMetadata p2 => fastEqNominalTyKey fuel p1 p2
    | fuel + 1, .dynTrait t1 f1 u1 ru1 ruu1 at1 as1 ata1,
                .dynTrait t2 f2 u2 ru2 ruu2 at2 as2 ata2 =>
      t1 == t2 && f1 == f2 && u1 == u2 && ru1 == ru2 && ruu1 == ruu2 && at1 == at2 &&
      fastEqList (fun x y => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 &&
        fastEqOption (fastEqNominalTyKey fuel) x.2.2.2 y.2.2.2) as1 as2 &&
      fastEqList (fastEqOption (fastEqProd (fastEqList (fastEqNominalTyKey fuel)) (· == ·))) ata1 ata2
    | fuel + 1, .adt d1 ts1 cs1, .adt d2 ts2 cs2 =>
      d1 == d2 && cs1 == cs2 && fastEqList (fastEqNominalTyKey fuel) ts1 ts2
    | _ + 1, .float n1, .float n2 => n1 == n2
    | _ + 1, .unsupported m1, .unsupported m2 => m1 == m2
    | _ + 1, .unknown, .unknown => true
    | _ + 1, _, _ => false
end

theorem fastEqKeyPair_eq (fuel : Nat) :
    (∀ {a b : FnDefKey}, fastEqFnDefKey fuel a b = true → a = b) ∧
    (∀ {a b : NominalTyKey}, fastEqNominalTyKey fuel a b = true → a = b) := by
  induction fuel with
  | zero =>
    constructor <;> intro a b h <;> simp [fastEqFnDefKey, fastEqNominalTyKey] at h
  | succ fuel ih =>
    constructor
    · intro a b h
      cases a <;> cases b <;> try (simp [fastEqFnDefKey] at h; done)
      · simp only [fastEqFnDefKey, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, fastEqList_eq _ (fun _ _ hx => ih.2 hx) h.2]
      · simp only [fastEqFnDefKey, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.1.1, h.1.1.1.2, fastEqOption_eq _ (fun _ _ hx => ih.2 hx) h.1.1.2,
            h.1.2, fastEqList_eq _ (fun _ _ hx => ih.2 hx) h.2]
      · simp only [fastEqFnDefKey, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, fastEqList_eq _ (fun _ _ hx => ih.2 hx) h.2]
      · rfl
    · intro a b h
      cases a <;> cases b <;> try (simp [fastEqNominalTyKey] at h; done)
      any_goals rfl
      · simp only [fastEqNominalTyKey, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, h.2]
      · simp only [fastEqNominalTyKey, Bool.and_eq_true] at h
        rw [mutability_eq_of_beq h.1, ih.2 h.2]
      · simp only [fastEqNominalTyKey, Bool.and_eq_true] at h
        rw [mutability_eq_of_beq h.1, ih.2 h.2]
      · simp only [fastEqNominalTyKey, Bool.and_eq_true] at h
        rw [ih.2 h.1, fastEqOption_eq _ (fun _ _ hx => ih.2 hx) h.2]
      · exact congrArg NominalTyKey.nonNull (ih.2 h)
      · exact congrArg NominalTyKey.dynMetadata (ih.2 h)
      · simp only [fastEqNominalTyKey, beq_iff_eq] at h; rw [h]
      · exact congrArg NominalTyKey.fnDef (ih.1 h)
      · simp only [fastEqNominalTyKey, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.1, h.1.1.2, fastEqList_eq _ (fun _ _ hx => ih.2 hx) h.1.2,
            fastEqOption_eq _ (fun _ _ hx => ih.2 hx) h.2]
      · simp only [fastEqNominalTyKey, Bool.and_eq_true] at h
        have hp : _ = _ := beq_iff_eq.mp h.1
        rw [hp, ih.2 h.2]
      · exact congrArg NominalTyKey.slice (ih.2 h)
      · simp only [fastEqNominalTyKey, Bool.and_eq_true] at h
        have hp : _ = _ := beq_iff_eq.mp h.1
        rw [hp, ih.2 h.2]
      · exact congrArg NominalTyKey.ptrMetadata (ih.2 h)
      · simp only [fastEqNominalTyKey, Bool.and_eq_true, beq_iff_eq] at h
        have has := fastEqList_eq _ (fun x y hx => by
          rcases x with ⟨t1, a1, s1, v1⟩; rcases y with ⟨t2, a2, s2, v2⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          rw [hx.1.1.1, hx.1.1.2, hx.1.2, fastEqOption_eq _ (fun _ _ hy => ih.2 hy) hx.2]) h.1.2
        have hata := fastEqList_eq _ (fun _ _ hx =>
          fastEqOption_eq _ (fun _ _ hy =>
            fastEqProd_eq _ (· == ·)
              (fun _ _ hz => fastEqList_eq _ (fun _ _ hw => ih.2 hw) hz)
              (fun _ _ hz => beq_iff_eq.mp hz) hy) hx) h.2
        rw [h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
            h.1.1.1.2, h.1.1.2, has, hata]
      · simp only [fastEqNominalTyKey, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, fastEqList_eq _ (fun _ _ hx => ih.2 hx) h.2]
      · simp only [fastEqNominalTyKey, beq_iff_eq] at h; rw [h]
      · simp only [fastEqNominalTyKey, beq_iff_eq] at h; rw [h]

theorem fastEqNominalTyKey_eq (fuel : Nat) {a b : NominalTyKey}
    (h : fastEqNominalTyKey fuel a b = true) : a = b :=
  (fastEqKeyPair_eq fuel).2 h

def fastEqTraitArgKey : Nat → TraitArgKey → TraitArgKey → Bool
  | 0, _, _ => false
  | fuel + 1, .impl i1 ts1 cs1 trs1, .impl i2 ts2 cs2 trs2 =>
    i1 == i2 &&
    fastEqList (fastEqNominalTyKey fuel) ts1 ts2 &&
    cs1 == cs2 &&
    fastEqList (fastEqOption (fastEqTraitArgKey fuel)) trs1 trs2
  | fuel + 1, .builtin t1 as1, .builtin t2 as2 =>
    t1 == t2 &&
    fastEqList (fastEqProd (· == ·) (fastEqNominalTyKey fuel)) as1 as2
  | fuel + 1, .dyn t1 sp1 nsa1, .dyn t2 sp2 nsa2 =>
    t1 == t2 && sp1 == sp2 &&
    fastEqOption (fastEqProd (fastEqList (fastEqNominalTyKey fuel)) (· == ·)) nsa1 nsa2
  | _ + 1, _, _ => false

theorem fastEqTraitArgKey_eq (fuel : Nat) :
    ∀ {a b : TraitArgKey}, fastEqTraitArgKey fuel a b = true → a = b := by
  induction fuel with
  | zero => intro a b h; simp [fastEqTraitArgKey] at h
  | succ fuel ih =>
    intro a b h
    cases a <;> cases b <;> try (simp [fastEqTraitArgKey] at h; done)
    · simp only [fastEqTraitArgKey, Bool.and_eq_true] at h
      have hi : _ = _ := beq_iff_eq.mp h.1.1.1
      have hts := fastEqList_eq _ (fun _ _ hx => fastEqNominalTyKey_eq fuel hx) h.1.1.2
      have hcs : _ = _ := beq_iff_eq.mp h.1.2
      have htrs := fastEqList_eq _ (fun _ _ hx => fastEqOption_eq _ (fun _ _ hy => ih hy) hx) h.2
      rw [hi, hts, hcs, htrs]
    · simp only [fastEqTraitArgKey, Bool.and_eq_true] at h
      have ht : _ = _ := beq_iff_eq.mp h.1
      have has := fastEqList_eq _ (fun _ _ hx =>
        fastEqProd_eq _ _ (fun _ _ hy => beq_iff_eq.mp hy)
          (fun _ _ hy => fastEqNominalTyKey_eq fuel hy) hx) h.2
      rw [ht, has]
    · simp only [fastEqTraitArgKey, Bool.and_eq_true] at h
      have ht : _ = _ := beq_iff_eq.mp h.1.1
      have hsp : _ = _ := beq_iff_eq.mp h.1.2
      have hnsa := fastEqOption_eq _ (fun _ _ hx =>
        fastEqProd_eq _ (· == ·)
          (fun _ _ hy => fastEqList_eq _ (fun _ _ hz => fastEqNominalTyKey_eq fuel hz) hy)
          (fun _ _ hy => beq_iff_eq.mp hy) hx) h.2
      rw [ht, hsp, hnsa]

def fastEqAssocDestructInfo : AssocDestructInfo → AssocDestructInfo → Bool
  | .noop, .noop => true
  | .concreteImpl a, .concreteImpl b => a == b
  | .unknown, .unknown => true
  | _, _ => false

theorem fastEqAssocDestructInfo_eq {a b : AssocDestructInfo}
    (h : fastEqAssocDestructInfo a b = true) : a = b := by
  cases a <;> cases b <;> simp [fastEqAssocDestructInfo] at h
  · rfl
  · exact congrArg AssocDestructInfo.concreteImpl h
  · rfl

/-- Strict kernel-reducible equality on ALL 10 fields of `ResolvedTy`
    (so `fastEqResolvedTy fuel a b = true → a = b` propositionally!). -/
def fastEqResolvedTy (fuel : Nat) (a b : ResolvedTy) : Bool :=
  fastEqTy fuel a.ty b.ty &&
  (a.pointee == b.pointee) &&
  (a.isPointeeOnly == b.isPointeeOnly) &&
  (a.isCycleStub == b.isCycleStub) &&
  fastEqList (fun x y => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 &&
    fastEqOption (fastEqNominalTyKey fuel) x.2.2.2 y.2.2.2) a.dynAssocs b.dynAssocs &&
  fastEqList (fun x y => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 &&
    fastEqAssocDestructInfo x.2.2.2 y.2.2.2) a.dynAssocDestructs b.dynAssocDestructs &&
  fastEqList (fastEqOption (fastEqProd (fastEqList (fastEqNominalTyKey fuel)) (· == ·)))
    a.dynAssocTraitArgs b.dynAssocTraitArgs &&
  fastEqNominalTyKey fuel a.nominalKey b.nominalKey &&
  (a.rawUnpin? == b.rawUnpin?) &&
  (a.rawUnsafeUnpin? == b.rawUnsafeUnpin?)

theorem fastEqResolvedTy_eq (fuel : Nat) {a b : ResolvedTy}
    (h : fastEqResolvedTy fuel a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqResolvedTy, Bool.and_eq_true] at h
  have h1 := fastEqTy_eq fuel h.1.1.1.1.1.1.1.1.1
  have h2 := pointeeInfo_eq_of_beq h.1.1.1.1.1.1.1.1.2
  have h3 : _ = _ := beq_iff_eq.mp h.1.1.1.1.1.1.1.2
  have h4 : _ = _ := beq_iff_eq.mp h.1.1.1.1.1.1.2
  have h5 := fastEqList_eq _ (fun x y hx => by
    rcases x with ⟨t1, a1, s1, v1⟩; rcases y with ⟨t2, a2, s2, v2⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [hx.1.1.1, hx.1.1.2, hx.1.2,
        fastEqOption_eq _ (fun _ _ hy => fastEqNominalTyKey_eq fuel hy) hx.2]) h.1.1.1.1.1.2
  have h6 := fastEqList_eq _ (fun x y hx => by
    rcases x with ⟨t1, a1, s1, d1⟩; rcases y with ⟨t2, a2, s2, d2⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [hx.1.1.1, hx.1.1.2, hx.1.2, fastEqAssocDestructInfo_eq hx.2]) h.1.1.1.1.2
  have h7 := fastEqList_eq _ (fun _ _ hx =>
    fastEqOption_eq _ (fun _ _ hy =>
      fastEqProd_eq _ (· == ·)
        (fun _ _ hz => fastEqList_eq _ (fun _ _ hw => fastEqNominalTyKey_eq fuel hw) hz)
        (fun _ _ hz => beq_iff_eq.mp hz) hy) hx) h.1.1.1.2
  have h8 := fastEqNominalTyKey_eq fuel h.1.1.2
  have h9 : _ = _ := beq_iff_eq.mp h.1.2
  have h10 : _ = _ := beq_iff_eq.mp h.2
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Strict kernel-reducible equality on ALL fields of `ResolvedTraitRef`. -/
def fastEqResolvedTraitRef : Nat → ResolvedTraitRef → ResolvedTraitRef → Bool
  | 0, _, _ => false
  | fuel + 1, .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2 =>
    i1 == i2 && fastEqList (fastEqResolvedTy fuel) ts1 ts2 &&
    cs1 == cs2 && fastEqList (fastEqResolvedTraitRef fuel) trs1 trs2
  | _ + 1, .NoopDestruct, .NoopDestruct => true
  | _ + 1, .UnknownDestruct, .UnknownDestruct => true
  | _ + 1, .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
  | fuel + 1, .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2 =>
    tid1 == tid2 &&
    fastEqList (fastEqProd (· == ·) (fastEqResolvedTy fuel)) as1 as2 &&
    cc1 == cc2
  | fuel + 1, .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 nsk1,
              .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 nsk2 =>
    tid1 == tid2 &&
    fastEqList (fastEqResolvedTy fuel) ts1 ts2 &&
    cs1 == cs2 &&
    fastEqList (fun x y => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 &&
      fastEqOption (fastEqNominalTyKey fuel) x.2.2.2 y.2.2.2) as1 as2 &&
    fastEqList (fun x y => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 &&
      fastEqAssocDestructInfo x.2.2.2 y.2.2.2) ad1 ad2 &&
    sp1 == sp2 &&
    fastEqList (fastEqOption (fastEqProd (fastEqList (fastEqNominalTyKey fuel)) (· == ·))) ak1 ak2 &&
    fastEqOption (fastEqProd (fastEqList (fastEqNominalTyKey fuel)) (· == ·)) nsk1 nsk2
  | _ + 1, _, _ => false

theorem fastEqResolvedTraitRef_eq (fuel : Nat) :
    ∀ {a b : ResolvedTraitRef}, fastEqResolvedTraitRef fuel a b = true → a = b := by
  induction fuel with
  | zero => intro a b h; simp [fastEqResolvedTraitRef] at h
  | succ fuel ih =>
    intro a b h
    cases a <;> cases b <;> try (simp [fastEqResolvedTraitRef] at h; done)
    any_goals rfl
    · simp only [fastEqResolvedTraitRef, Bool.and_eq_true, beq_iff_eq] at h
      have hts := fastEqList_eq _ (fun _ _ hx => fastEqResolvedTy_eq fuel hx) h.1.1.2
      have htrs := fastEqList_eq _ (fun _ _ hx => ih hx) h.2
      rw [h.1.1.1, hts, h.1.2, htrs]
    · simp only [fastEqResolvedTraitRef, beq_iff_eq] at h; rw [h]
    · simp only [fastEqResolvedTraitRef, Bool.and_eq_true, beq_iff_eq] at h
      have has := fastEqList_eq _ (fun _ _ hx =>
        fastEqProd_eq _ _ (fun _ _ hy => beq_iff_eq.mp hy)
          (fun _ _ hy => fastEqResolvedTy_eq fuel hy) hx) h.1.2
      rw [h.1.1, has, h.2]
    · simp only [fastEqResolvedTraitRef, Bool.and_eq_true, beq_iff_eq] at h
      have hts := fastEqList_eq _ (fun _ _ hx => fastEqResolvedTy_eq fuel hx) h.1.1.1.1.1.1.2
      have has := fastEqList_eq _ (fun x y hx => by
        rcases x with ⟨t1, a1, s1, v1⟩; rcases y with ⟨t2, a2, s2, v2⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        rw [hx.1.1.1, hx.1.1.2, hx.1.2,
            fastEqOption_eq _ (fun _ _ hy => fastEqNominalTyKey_eq fuel hy) hx.2]) h.1.1.1.1.2
      have had := fastEqList_eq _ (fun x y hx => by
        rcases x with ⟨t1, a1, s1, d1⟩; rcases y with ⟨t2, a2, s2, d2⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        rw [hx.1.1.1, hx.1.1.2, hx.1.2, fastEqAssocDestructInfo_eq hx.2]) h.1.1.1.2
      have hak := fastEqList_eq _ (fun _ _ hx =>
        fastEqOption_eq _ (fun _ _ hy =>
          fastEqProd_eq _ (· == ·)
            (fun _ _ hz => fastEqList_eq _ (fun _ _ hw => fastEqNominalTyKey_eq fuel hw) hz)
            (fun _ _ hz => beq_iff_eq.mp hz) hy) hx) h.1.2
      have hnsk := fastEqOption_eq _ (fun _ _ hx =>
        fastEqProd_eq _ (· == ·)
          (fun _ _ hy => fastEqList_eq _ (fun _ _ hz => fastEqNominalTyKey_eq fuel hz) hy)
          (fun _ _ hy => beq_iff_eq.mp hy) hx) h.2
      rw [h.1.1.1.1.1.1.1, hts, h.1.1.1.1.1.2, has, had, h.1.1.2, hak, hnsk]

def fastEqMonoEnv (fuel : Nat) (a b : MonoEnv) : Bool :=
  fastEqList (fastEqResolvedTy fuel) a.tyArgs b.tyArgs &&
  (a.constArgs == b.constArgs) &&
  fastEqList (fastEqResolvedTraitRef fuel) a.traitArgs b.traitArgs &&
  fastEqOption (fastEqResolvedTraitRef fuel) a.selfTraitRef? b.selfTraitRef?

theorem fastEqMonoEnv_eq (fuel : Nat) {a b : MonoEnv}
    (h : fastEqMonoEnv fuel a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqMonoEnv, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := fastEqList_eq _ (fun _ _ hx => fastEqResolvedTy_eq fuel hx) h.1.1.1
  have h3 := fastEqList_eq _ (fun _ _ hx => fastEqResolvedTraitRef_eq fuel hx) h.1.2
  have h4 := fastEqOption_eq _ (fun _ _ hx => fastEqResolvedTraitRef_eq fuel hx) h.2
  rw [h1, h.1.1.2, h3, h4]

def fastEqCyclicTaintTree : Nat → CyclicTaintTree → CyclicTaintTree → Bool
  | 0, _, _ => false
  | _ + 1, .clean, .clean => true
  | _ + 1, .leaf, .leaf => true
  | fuel + 1, .indPtr a, .indPtr b => fastEqCyclicTaintTree fuel a b
  | fuel + 1, .fields fs1, .fields fs2 =>
    fastEqList (fastEqProd (· == ·) (fastEqCyclicTaintTree fuel)) fs1 fs2
  | fuel + 1, .variants vs1, .variants vs2 =>
    fastEqList (fastEqProd (· == ·) (fastEqCyclicTaintTree fuel)) vs1 vs2
  | _ + 1, _, _ => false

theorem fastEqCyclicTaintTree_eq (fuel : Nat) :
    ∀ {a b : CyclicTaintTree}, fastEqCyclicTaintTree fuel a b = true → a = b := by
  induction fuel with
  | zero => intro a b h; simp [fastEqCyclicTaintTree] at h
  | succ fuel ih =>
    intro a b h
    cases a <;> cases b <;> simp [fastEqCyclicTaintTree] at h
    · rfl
    · rfl
    · exact congrArg CyclicTaintTree.indPtr (ih h)
    · exact congrArg CyclicTaintTree.fields (fastEqList_eq _ (fun _ _ hx =>
        fastEqProd_eq _ _ (fun _ _ hy => Nat.eq_of_beq_eq_true hy) (fun _ _ hy => ih hy) hx) h)
    · exact congrArg CyclicTaintTree.variants (fastEqList_eq _ (fun _ _ hx =>
        fastEqProd_eq _ _ (fun _ _ hy => beq_iff_eq.mp hy) (fun _ _ hy => ih hy) hx) h)

def fastEqMonoKey (fuel : Nat) (a b : MonoKey) : Bool :=
  a.funId == b.funId &&
  fastEqMonoEnv fuel a.env b.env &&
  a.inStaticInit == b.inStaticInit &&
  a.cyclicGids == b.cyclicGids &&
  a.cyclicNoRetagArgs == b.cyclicNoRetagArgs &&
  fastEqList (fastEqProd (· == ·) (fastEqCyclicTaintTree fuel)) a.cyclicNoRetagArgTrees b.cyclicNoRetagArgTrees

theorem fastEqMonoKey_eq (fuel : Nat) {a b : MonoKey}
    (h : fastEqMonoKey fuel a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqMonoKey, Bool.and_eq_true, beq_iff_eq] at h
  have h2 := fastEqMonoEnv_eq fuel h.1.1.1.1.2
  have h6 := fastEqList_eq _ (fun _ _ hx =>
    fastEqProd_eq _ _ (fun _ _ hy => Nat.eq_of_beq_eq_true hy)
      (fun _ _ hy => fastEqCyclicTaintTree_eq fuel hy) hx) h.2
  rw [h.1.1.1.1.1, h2, h.1.1.1.2, h.1.1.2, h.1.2, h6]

def fastEqVTableMonoKey (fuel : Nat) (a b : VTableMonoKey) : Bool :=
  a.globalId == b.globalId && fastEqMonoEnv fuel a.env b.env

theorem fastEqVTableMonoKey_eq (fuel : Nat) {a b : VTableMonoKey}
    (h : fastEqVTableMonoKey fuel a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqVTableMonoKey, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, fastEqMonoEnv_eq fuel h.2]

def fastEqDynTrampKey (fuel : Nat) (a b : DynTrampKey) : Bool :=
  a.vtableTraitId == b.vtableTraitId &&
  a.tid == b.tid &&
  a.slotIdx == b.slotIdx &&
  a.superSlotPath == b.superSlotPath &&
  fastEqList (fastEqTy fuel) a.effArgTys b.effArgTys &&
  fastEqTy fuel a.retTy b.retTy &&
  fastEqOption (fastEqTy fuel) a.superTargetTy? b.superTargetTy? &&
  a.abi == b.abi

theorem fastEqDynTrampKey_eq (fuel : Nat) {a b : DynTrampKey}
    (h : fastEqDynTrampKey fuel a b = true) : a = b := by
  cases a; cases b
  simp only [fastEqDynTrampKey, Bool.and_eq_true, beq_iff_eq] at h
  have h5 := fastEqList_eq _ (fun _ _ hx => fastEqTy_eq fuel hx) h.1.1.1.2
  have h6 := fastEqTy_eq fuel h.1.1.2
  have h7 := fastEqOption_eq _ (fun _ _ hx => fastEqTy_eq fuel hx) h.1.2
  have h8 := callingConvention_eq_of_beq h.2
  rw [h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h5, h6, h7, h8]

end MiniRust.Poly
