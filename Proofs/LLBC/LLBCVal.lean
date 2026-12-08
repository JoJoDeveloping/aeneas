import Iris.Algebra.IProp
import Iris.Std.List
import Batteries.Data.List.Basic
import MiniRustSpec.Lang.Values
import MiniRustSpec.Mem.Basic

/-!
# Layout-Free LLBC Value Model (`LLBC.LLBCVal`)

Defines the layout-free runtime value domain `LLBCVal`, discrete identifiers
(`Loan`, `CellId`, `Unnamed`, `RtLoc`), the extensible abstract value domain
`AbsVal`/`AbsAux` for open ADTs and trait objects, and structural predicates
(`hasOuterLoan`, `hasNoLoanShr`, `hasNoLoans`, `hasNoBot`, `isUnshared`).
-/

namespace LLBC

/-! ## Core Discrete ID Types -/

/-- Loan / borrow identifier (`ℓ ∈ Loan`). -/
abbrev Loan := Nat

/-- Logical `UnsafeCell` identifier (`cid ∈ CellId`). -/
abbrev CellId := Nat

/-- Anonymous (ghost) variable identifier (`_x ∈ Unnamed`). -/
abbrev Unnamed := Nat

/-- Abstract memory byte with basic unit provenance. -/
abbrev ByteVal := MiniRust.AbstractByte (MiniRust.BasicProvenance Unit)

/-- MiniRust place with basic unit provenance. -/
abbrev MrPlace := MiniRust.Place (MiniRust.BasicProvenance Unit)

/-- MiniRust wide pointer with basic unit provenance. -/
abbrev MrPtr := MiniRust.Pointer (MiniRust.BasicProvenance Unit)

/-- MiniRust thin pointer with basic unit provenance. -/
abbrev MrThinPtr := MiniRust.ThinPointer (MiniRust.BasicProvenance Unit)

/-- MiniRust high-level mathematical value with basic unit provenance. -/
abbrev MrValue := MiniRust.Value (MiniRust.BasicProvenance Unit)

/-- Runtime location: either a MiniRust allocation or an anonymous ghost location. -/
inductive RtLoc where
  | alloc (id : MiniRust.AllocId)
  | anon  (u : Unnamed)
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Extensible Abstract Model Values (`AbsVal`, `AbsAux`) -/

/-- Extensible logical model values for open nominal ADTs and trait objects. -/
inductive AbsVal where
  | unit
  | bool    (b : Bool)
  | int     (n : Int)
  | nat     (n : Nat)
  | gname   (γ : Iris.GName)
  | cellId  (cid : CellId)
  | allocId (id : MiniRust.AllocId)
  | thinPtr (p : MrThinPtr)
  | ptr     (p : MrPtr)
  | place   (p : MrPlace)
  | byte    (b : ByteVal)
  | bytes   (bs : List ByteVal)
  | pair    (a b : AbsVal)
  | inl     (a : AbsVal)
  | inr     (b : AbsVal)
  | list    (vs : List AbsVal)
  | opt     (v : Option AbsVal)
  | tag     (k : Nat) (v : AbsVal)
  deriving Repr

instance : Inhabited AbsVal := ⟨.unit⟩

mutual
  def AbsVal.beq : AbsVal → AbsVal → Bool
    | .unit, .unit => true
    | .bool a, .bool b => a == b
    | .int a, .int b => a == b
    | .nat a, .nat b => a == b
    | .gname a, .gname b => a == b
    | .cellId a, .cellId b => a == b
    | .allocId a, .allocId b => a == b
    | .thinPtr a, .thinPtr b => a == b
    | .ptr a, .ptr b => a == b
    | .place a, .place b => a == b
    | .byte a, .byte b => a == b
    | .bytes a, .bytes b => a == b
    | .pair a1 b1, .pair a2 b2 => AbsVal.beq a1 a2 && AbsVal.beq b1 b2
    | .inl a, .inl b => AbsVal.beq a b
    | .inr a, .inr b => AbsVal.beq a b
    | .list a, .list b => AbsVal.beqList a b
    | .opt none, .opt none => true
    | .opt (some a), .opt (some b) => AbsVal.beq a b
    | .tag k1 v1, .tag k2 v2 => k1 == k2 && AbsVal.beq v1 v2
    | _, _ => false

  def AbsVal.beqList : List AbsVal → List AbsVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => AbsVal.beq x y && AbsVal.beqList xs ys
    | _, _ => false
end

instance : BEq AbsVal := ⟨AbsVal.beq⟩

/-- Auxiliary logical metadata for open nominal ADTs. -/
abbrev AbsAux := AbsVal

/-! ## Layout-Free LLBC Values (`LLBCVal`) -/

/-- Layout-free runtime values for LLBC over MiniRust. -/
inductive LLBCVal where
  | bool          (b : Bool)
  | int           (n : Int)
  | char          (c : UInt32)
  | rawByte       (b : ByteVal)
  | tuple         (fields : List LLBCVal)
  | variant       (disc : Int) (fields : List LLBCVal)
  | array         (elems : List LLBCVal)
  | slice         (elems : List LLBCVal)
  | union         (chunks : List (List ByteVal))
  | fnDef
  | fnPtr         (p : MrThinPtr)
  | rawPtr        (p : MrPtr)
  | bot
  | loanMut       (ℓ : Loan)
  | borrowMut     (ℓ : Loan) (inner : LLBCVal)
  | loanShr       (ℓ : Loan) (snapshot : LLBCVal)
  | borrowShr     (ℓ : Loan)
  | borrowRes     (ℓ : Loan)
  | box           (p' : MrPlace) (inner : LLBCVal)
  | unsafeCell    (cid : CellId) (bs : List ByteVal)
  | unsafeCellShr (cid : CellId) (γ_sh : Iris.GName)
  | adt           (mv : AbsVal) (aux : AbsAux)
  | adtShr        (mv : AbsVal) (aux : AbsAux)
  | dynObj        (vtable : MrThinPtr) (inner : AbsVal)
  deriving Repr

instance : Inhabited LLBCVal := ⟨.bot⟩

namespace LLBCVal

/-- Canonical unit value (`()`). -/
def unit : LLBCVal := .tuple []

mutual
  def beq : LLBCVal → LLBCVal → Bool
    | .bool a, .bool b => a == b
    | .int a, .int b => a == b
    | .char a, .char b => a == b
    | .rawByte a, .rawByte b => a == b
    | .tuple a, .tuple b => beqList a b
    | .variant d1 a, .variant d2 b => d1 == d2 && beqList a b
    | .array a, .array b => beqList a b
    | .slice a, .slice b => beqList a b
    | .union a, .union b => a == b
    | .fnDef, .fnDef => true
    | .fnPtr a, .fnPtr b => a == b
    | .rawPtr a, .rawPtr b => a == b
    | .bot, .bot => true
    | .loanMut a, .loanMut b => a == b
    | .borrowMut l1 i1, .borrowMut l2 i2 => l1 == l2 && beq i1 i2
    | .loanShr l1 s1, .loanShr l2 s2 => l1 == l2 && beq s1 s2
    | .borrowShr a, .borrowShr b => a == b
    | .borrowRes a, .borrowRes b => a == b
    | .box p1 i1, .box p2 i2 => p1 == p2 && beq i1 i2
    | .unsafeCell c1 b1, .unsafeCell c2 b2 => c1 == c2 && b1 == b2
    | .unsafeCellShr c1 g1, .unsafeCellShr c2 g2 => c1 == c2 && g1 == g2
    | .adt m1 a1, .adt m2 a2 => m1 == m2 && a1 == a2
    | .adtShr m1 a1, .adtShr m2 a2 => m1 == m2 && a1 == a2
    | .dynObj v1 i1, .dynObj v2 i2 => v1 == v2 && i1 == i2
    | _, _ => false

  def beqList : List LLBCVal → List LLBCVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => beq x y && beqList xs ys
    | _, _ => false
end

instance : BEq LLBCVal := ⟨beq⟩

/-! ### `sizeOf` Helpers and Structural Induction Principle -/

theorem list_mem_sizeOf_lt {x : LLBCVal} : ∀ {xs : List LLBCVal}, x ∈ xs → sizeOf x < sizeOf xs
  | _ :: _, .head _ => by simp_wf; omega
  | _ :: xs, .tail _ h => by
    have ih := list_mem_sizeOf_lt h
    simp_wf; omega

theorem mem_tuple_sizeOf_lt {x : LLBCVal} {fs : List LLBCVal} (h : x ∈ fs) :
    sizeOf x < sizeOf (LLBCVal.tuple fs) := by
  have := list_mem_sizeOf_lt h
  simp_wf; omega

theorem mem_variant_sizeOf_lt {x : LLBCVal} {d : Int} {fs : List LLBCVal} (h : x ∈ fs) :
    sizeOf x < sizeOf (LLBCVal.variant d fs) := by
  have := list_mem_sizeOf_lt h
  simp_wf; omega

theorem mem_array_sizeOf_lt {x : LLBCVal} {es : List LLBCVal} (h : x ∈ es) :
    sizeOf x < sizeOf (LLBCVal.array es) := by
  have := list_mem_sizeOf_lt h
  simp_wf; omega

theorem mem_slice_sizeOf_lt {x : LLBCVal} {es : List LLBCVal} (h : x ∈ es) :
    sizeOf x < sizeOf (LLBCVal.slice es) := by
  have := list_mem_sizeOf_lt h
  simp_wf; omega

theorem mem_box_sizeOf_lt {p' : MrPlace} {inner : LLBCVal} :
    sizeOf inner < sizeOf (LLBCVal.box p' inner) := by
  simp_wf; omega

/-- Structural induction principle for `LLBCVal` handling list-based constructors (`tuple`,
    `variant`, `array`, `slice`). -/
@[elab_as_elim]
theorem ind {motive : LLBCVal → Prop}
    (bool : ∀ b, motive (.bool b))
    (int : ∀ n, motive (.int n))
    (char : ∀ c, motive (.char c))
    (rawByte : ∀ b, motive (.rawByte b))
    (tuple : ∀ fs, (∀ f ∈ fs, motive f) → motive (.tuple fs))
    (variant : ∀ disc fs, (∀ f ∈ fs, motive f) → motive (.variant disc fs))
    (array : ∀ es, (∀ e ∈ es, motive e) → motive (.array es))
    (slice : ∀ es, (∀ e ∈ es, motive e) → motive (.slice es))
    (union : ∀ chunks, motive (.union chunks))
    (fnDef : motive .fnDef)
    (fnPtr : ∀ p, motive (.fnPtr p))
    (rawPtr : ∀ p, motive (.rawPtr p))
    (bot : motive .bot)
    (loanMut : ∀ ℓ, motive (.loanMut ℓ))
    (borrowMut : ∀ ℓ inner, motive inner → motive (.borrowMut ℓ inner))
    (loanShr : ∀ ℓ snap, motive snap → motive (.loanShr ℓ snap))
    (borrowShr : ∀ ℓ, motive (.borrowShr ℓ))
    (borrowRes : ∀ ℓ, motive (.borrowRes ℓ))
    (box : ∀ p' inner, motive inner → motive (.box p' inner))
    (unsafeCell : ∀ cid bs, motive (.unsafeCell cid bs))
    (unsafeCellShr : ∀ cid γ_sh, motive (.unsafeCellShr cid γ_sh))
    (adt : ∀ mv aux, motive (.adt mv aux))
    (adtShr : ∀ mv aux, motive (.adtShr mv aux))
    (dynObj : ∀ vtable inner, motive (.dynObj vtable inner)) :
    ∀ v, motive v
  | .bool b => bool b
  | .int n => int n
  | .char c => char c
  | .rawByte b => rawByte b
  | .tuple fs => tuple fs (fun f hf =>
      have : sizeOf f < sizeOf (LLBCVal.tuple fs) := mem_tuple_sizeOf_lt hf
      ind bool int char rawByte tuple variant array slice union fnDef fnPtr rawPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes box unsafeCell unsafeCellShr
        adt adtShr dynObj f)
  | .variant d fs => variant d fs (fun f hf =>
      have : sizeOf f < sizeOf (LLBCVal.variant d fs) := mem_variant_sizeOf_lt hf
      ind bool int char rawByte tuple variant array slice union fnDef fnPtr rawPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes box unsafeCell unsafeCellShr
        adt adtShr dynObj f)
  | .array es => array es (fun e he =>
      have : sizeOf e < sizeOf (LLBCVal.array es) := mem_array_sizeOf_lt he
      ind bool int char rawByte tuple variant array slice union fnDef fnPtr rawPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes box unsafeCell unsafeCellShr
        adt adtShr dynObj e)
  | .slice es => slice es (fun e he =>
      have : sizeOf e < sizeOf (LLBCVal.slice es) := mem_slice_sizeOf_lt he
      ind bool int char rawByte tuple variant array slice union fnDef fnPtr rawPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes box unsafeCell unsafeCellShr
        adt adtShr dynObj e)
  | .union chunks => union chunks
  | .fnDef => fnDef
  | .fnPtr p => fnPtr p
  | .rawPtr p => rawPtr p
  | .bot => bot
  | .loanMut ℓ => loanMut ℓ
  | .borrowMut ℓ inner => borrowMut ℓ inner
      (ind bool int char rawByte tuple variant array slice union fnDef fnPtr rawPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes box unsafeCell unsafeCellShr
        adt adtShr dynObj inner)
  | .loanShr ℓ snap => loanShr ℓ snap
      (ind bool int char rawByte tuple variant array slice union fnDef fnPtr rawPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes box unsafeCell unsafeCellShr
        adt adtShr dynObj snap)
  | .borrowShr ℓ => borrowShr ℓ
  | .borrowRes ℓ => borrowRes ℓ
  | .box p' inner => box p' inner
      (ind bool int char rawByte tuple variant array slice union fnDef fnPtr rawPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes box unsafeCell unsafeCellShr
        adt adtShr dynObj inner)
  | .unsafeCell cid bs => unsafeCell cid bs
  | .unsafeCellShr cid γ_sh => unsafeCellShr cid γ_sh
  | .adt mv aux => adt mv aux
  | .adtShr mv aux => adtShr mv aux
  | .dynObj vtable inner => dynObj vtable inner
termination_by v => sizeOf v

/-! ### Structural Predicates -/

mutual
  /-- Whether `v` has an outer loan (a `loanMut` or `loanShr` not behind `borrowMut`). -/
  def hasOuterLoan : LLBCVal → Bool
    | .loanMut _ => true
    | .loanShr _ _ => true
    | .tuple fs => hasOuterLoanList fs
    | .variant _ fs => hasOuterLoanList fs
    | .array es => hasOuterLoanList es
    | .slice es => hasOuterLoanList es
    | .box _ _ => false
    | _ => false

  def hasOuterLoanList : List LLBCVal → Bool
    | [] => false
    | v :: vs => v.hasOuterLoan || hasOuterLoanList vs
end

@[simp] theorem hasOuterLoanList_eq_any (fs : List LLBCVal) :
    hasOuterLoanList fs = fs.any hasOuterLoan := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [hasOuterLoanList, ih]

@[simp] theorem hasOuterLoan_bool (b : Bool) : (LLBCVal.bool b).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_int (n : Int) : (LLBCVal.int n).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_char (c : UInt32) : (LLBCVal.char c).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_rawByte (b : ByteVal) : (LLBCVal.rawByte b).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_tuple (fs : List LLBCVal) :
    (LLBCVal.tuple fs).hasOuterLoan = fs.any LLBCVal.hasOuterLoan := hasOuterLoanList_eq_any fs
@[simp] theorem hasOuterLoan_variant (d : Int) (fs : List LLBCVal) :
    (LLBCVal.variant d fs).hasOuterLoan = fs.any LLBCVal.hasOuterLoan := hasOuterLoanList_eq_any fs
@[simp] theorem hasOuterLoan_array (es : List LLBCVal) :
    (LLBCVal.array es).hasOuterLoan = es.any LLBCVal.hasOuterLoan := hasOuterLoanList_eq_any es
@[simp] theorem hasOuterLoan_slice (es : List LLBCVal) :
    (LLBCVal.slice es).hasOuterLoan = es.any LLBCVal.hasOuterLoan := hasOuterLoanList_eq_any es
@[simp] theorem hasOuterLoan_union (cs : List (List ByteVal)) : (LLBCVal.union cs).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_fnDef : LLBCVal.fnDef.hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_fnPtr (p : MrThinPtr) : (LLBCVal.fnPtr p).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_rawPtr (p : MrPtr) : (LLBCVal.rawPtr p).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_bot : LLBCVal.bot.hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_loanMut (ℓ : Loan) : (LLBCVal.loanMut ℓ).hasOuterLoan = true := rfl
@[simp] theorem hasOuterLoan_borrowMut (ℓ : Loan) (inner : LLBCVal) :
    (LLBCVal.borrowMut ℓ inner).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_loanShr (ℓ : Loan) (snap : LLBCVal) :
    (LLBCVal.loanShr ℓ snap).hasOuterLoan = true := rfl
@[simp] theorem hasOuterLoan_borrowShr (ℓ : Loan) : (LLBCVal.borrowShr ℓ).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_borrowRes (ℓ : Loan) : (LLBCVal.borrowRes ℓ).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_unsafeCell (cid : CellId) (bs : List ByteVal) :
    (LLBCVal.unsafeCell cid bs).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_unsafeCellShr (cid : CellId) (γ_sh : Iris.GName) :
    (LLBCVal.unsafeCellShr cid γ_sh).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_adt (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adt mv aux).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_adtShr (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adtShr mv aux).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_dynObj (vt : MrThinPtr) (inner : AbsVal) :
    (LLBCVal.dynObj vt inner).hasOuterLoan = false := rfl
@[simp] theorem hasOuterLoan_unit : LLBCVal.unit.hasOuterLoan = false := rfl

mutual
  /-- Whether `v` contains no `.loanShr` wrapper anywhere (including inside `borrowMut`). -/
  def hasNoLoanShr : LLBCVal → Bool
    | .loanShr _ _ => false
    | .borrowMut _ inner => inner.hasNoLoanShr
    | .box _ inner => inner.hasNoLoanShr
    | .tuple fs => hasNoLoanShrList fs
    | .variant _ fs => hasNoLoanShrList fs
    | .array es => hasNoLoanShrList es
    | .slice es => hasNoLoanShrList es
    | _ => true

  def hasNoLoanShrList : List LLBCVal → Bool
    | [] => true
    | v :: vs => v.hasNoLoanShr && hasNoLoanShrList vs
end

@[simp] theorem hasNoLoanShrList_eq_all (fs : List LLBCVal) :
    hasNoLoanShrList fs = fs.all hasNoLoanShr := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [hasNoLoanShrList, ih]

@[simp] theorem hasNoLoanShr_bool (b : Bool) : (LLBCVal.bool b).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_int (n : Int) : (LLBCVal.int n).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_char (c : UInt32) : (LLBCVal.char c).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_rawByte (b : ByteVal) : (LLBCVal.rawByte b).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_tuple (fs : List LLBCVal) :
    (LLBCVal.tuple fs).hasNoLoanShr = fs.all LLBCVal.hasNoLoanShr := hasNoLoanShrList_eq_all fs
@[simp] theorem hasNoLoanShr_variant (d : Int) (fs : List LLBCVal) :
    (LLBCVal.variant d fs).hasNoLoanShr = fs.all LLBCVal.hasNoLoanShr := hasNoLoanShrList_eq_all fs
@[simp] theorem hasNoLoanShr_array (es : List LLBCVal) :
    (LLBCVal.array es).hasNoLoanShr = es.all LLBCVal.hasNoLoanShr := hasNoLoanShrList_eq_all es
@[simp] theorem hasNoLoanShr_slice (es : List LLBCVal) :
    (LLBCVal.slice es).hasNoLoanShr = es.all LLBCVal.hasNoLoanShr := hasNoLoanShrList_eq_all es
@[simp] theorem hasNoLoanShr_union (cs : List (List ByteVal)) : (LLBCVal.union cs).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_fnDef : LLBCVal.fnDef.hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_fnPtr (p : MrThinPtr) : (LLBCVal.fnPtr p).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_rawPtr (p : MrPtr) : (LLBCVal.rawPtr p).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_bot : LLBCVal.bot.hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_loanMut (ℓ : Loan) : (LLBCVal.loanMut ℓ).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_borrowMut (ℓ : Loan) (inner : LLBCVal) :
    (LLBCVal.borrowMut ℓ inner).hasNoLoanShr = inner.hasNoLoanShr := rfl
@[simp] theorem hasNoLoanShr_loanShr (ℓ : Loan) (snap : LLBCVal) :
    (LLBCVal.loanShr ℓ snap).hasNoLoanShr = false := rfl
@[simp] theorem hasNoLoanShr_borrowShr (ℓ : Loan) : (LLBCVal.borrowShr ℓ).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_borrowRes (ℓ : Loan) : (LLBCVal.borrowRes ℓ).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).hasNoLoanShr = inner.hasNoLoanShr := rfl
@[simp] theorem hasNoLoanShr_unsafeCell (cid : CellId) (bs : List ByteVal) :
    (LLBCVal.unsafeCell cid bs).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_unsafeCellShr (cid : CellId) (γ_sh : Iris.GName) :
    (LLBCVal.unsafeCellShr cid γ_sh).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_adt (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adt mv aux).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_adtShr (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adtShr mv aux).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_dynObj (vt : MrThinPtr) (inner : AbsVal) :
    (LLBCVal.dynObj vt inner).hasNoLoanShr = true := rfl
@[simp] theorem hasNoLoanShr_unit : LLBCVal.unit.hasNoLoanShr = true := rfl

mutual
  /-- Whether `v` contains no `.loanMut` or `.loanShr` anywhere (including inside `borrowMut`). -/
  def hasNoLoans : LLBCVal → Bool
    | .loanMut _ => false
    | .loanShr _ _ => false
    | .borrowMut _ inner => inner.hasNoLoans
    | .box _ inner => inner.hasNoLoans
    | .tuple fs => hasNoLoansList fs
    | .variant _ fs => hasNoLoansList fs
    | .array es => hasNoLoansList es
    | .slice es => hasNoLoansList es
    | _ => true

  def hasNoLoansList : List LLBCVal → Bool
    | [] => true
    | v :: vs => v.hasNoLoans && hasNoLoansList vs
end

@[simp] theorem hasNoLoansList_eq_all (fs : List LLBCVal) :
    hasNoLoansList fs = fs.all hasNoLoans := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [hasNoLoansList, ih]

@[simp] theorem hasNoLoans_bool (b : Bool) : (LLBCVal.bool b).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_int (n : Int) : (LLBCVal.int n).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_char (c : UInt32) : (LLBCVal.char c).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_rawByte (b : ByteVal) : (LLBCVal.rawByte b).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_tuple (fs : List LLBCVal) :
    (LLBCVal.tuple fs).hasNoLoans = fs.all LLBCVal.hasNoLoans := hasNoLoansList_eq_all fs
@[simp] theorem hasNoLoans_variant (d : Int) (fs : List LLBCVal) :
    (LLBCVal.variant d fs).hasNoLoans = fs.all LLBCVal.hasNoLoans := hasNoLoansList_eq_all fs
@[simp] theorem hasNoLoans_array (es : List LLBCVal) :
    (LLBCVal.array es).hasNoLoans = es.all LLBCVal.hasNoLoans := hasNoLoansList_eq_all es
@[simp] theorem hasNoLoans_slice (es : List LLBCVal) :
    (LLBCVal.slice es).hasNoLoans = es.all LLBCVal.hasNoLoans := hasNoLoansList_eq_all es
@[simp] theorem hasNoLoans_union (cs : List (List ByteVal)) : (LLBCVal.union cs).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_fnDef : LLBCVal.fnDef.hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_fnPtr (p : MrThinPtr) : (LLBCVal.fnPtr p).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_rawPtr (p : MrPtr) : (LLBCVal.rawPtr p).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_bot : LLBCVal.bot.hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_loanMut (ℓ : Loan) : (LLBCVal.loanMut ℓ).hasNoLoans = false := rfl
@[simp] theorem hasNoLoans_borrowMut (ℓ : Loan) (inner : LLBCVal) :
    (LLBCVal.borrowMut ℓ inner).hasNoLoans = inner.hasNoLoans := rfl
@[simp] theorem hasNoLoans_loanShr (ℓ : Loan) (snap : LLBCVal) :
    (LLBCVal.loanShr ℓ snap).hasNoLoans = false := rfl
@[simp] theorem hasNoLoans_borrowShr (ℓ : Loan) : (LLBCVal.borrowShr ℓ).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_borrowRes (ℓ : Loan) : (LLBCVal.borrowRes ℓ).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).hasNoLoans = inner.hasNoLoans := rfl
@[simp] theorem hasNoLoans_unsafeCell (cid : CellId) (bs : List ByteVal) :
    (LLBCVal.unsafeCell cid bs).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_unsafeCellShr (cid : CellId) (γ_sh : Iris.GName) :
    (LLBCVal.unsafeCellShr cid γ_sh).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_adt (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adt mv aux).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_adtShr (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adtShr mv aux).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_dynObj (vt : MrThinPtr) (inner : AbsVal) :
    (LLBCVal.dynObj vt inner).hasNoLoans = true := rfl
@[simp] theorem hasNoLoans_unit : LLBCVal.unit.hasNoLoans = true := rfl

mutual
  /-- Whether `v` contains no `.bot` anywhere. -/
  def hasNoBot : LLBCVal → Bool
    | .bot => false
    | .borrowMut _ inner => inner.hasNoBot
    | .loanShr _ inner => inner.hasNoBot
    | .box _ inner => inner.hasNoBot
    | .tuple fs => hasNoBotList fs
    | .variant _ fs => hasNoBotList fs
    | .array es => hasNoBotList es
    | .slice es => hasNoBotList es
    | _ => true

  def hasNoBotList : List LLBCVal → Bool
    | [] => true
    | v :: vs => v.hasNoBot && hasNoBotList vs
end

@[simp] theorem hasNoBotList_eq_all (fs : List LLBCVal) :
    hasNoBotList fs = fs.all hasNoBot := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [hasNoBotList, ih]

@[simp] theorem hasNoBot_bool (b : Bool) : (LLBCVal.bool b).hasNoBot = true := rfl
@[simp] theorem hasNoBot_int (n : Int) : (LLBCVal.int n).hasNoBot = true := rfl
@[simp] theorem hasNoBot_char (c : UInt32) : (LLBCVal.char c).hasNoBot = true := rfl
@[simp] theorem hasNoBot_rawByte (b : ByteVal) : (LLBCVal.rawByte b).hasNoBot = true := rfl
@[simp] theorem hasNoBot_tuple (fs : List LLBCVal) :
    (LLBCVal.tuple fs).hasNoBot = fs.all LLBCVal.hasNoBot := hasNoBotList_eq_all fs
@[simp] theorem hasNoBot_variant (d : Int) (fs : List LLBCVal) :
    (LLBCVal.variant d fs).hasNoBot = fs.all LLBCVal.hasNoBot := hasNoBotList_eq_all fs
@[simp] theorem hasNoBot_array (es : List LLBCVal) :
    (LLBCVal.array es).hasNoBot = es.all LLBCVal.hasNoBot := hasNoBotList_eq_all es
@[simp] theorem hasNoBot_slice (es : List LLBCVal) :
    (LLBCVal.slice es).hasNoBot = es.all LLBCVal.hasNoBot := hasNoBotList_eq_all es
@[simp] theorem hasNoBot_union (cs : List (List ByteVal)) : (LLBCVal.union cs).hasNoBot = true := rfl
@[simp] theorem hasNoBot_fnDef : LLBCVal.fnDef.hasNoBot = true := rfl
@[simp] theorem hasNoBot_fnPtr (p : MrThinPtr) : (LLBCVal.fnPtr p).hasNoBot = true := rfl
@[simp] theorem hasNoBot_rawPtr (p : MrPtr) : (LLBCVal.rawPtr p).hasNoBot = true := rfl
@[simp] theorem hasNoBot_bot : LLBCVal.bot.hasNoBot = false := rfl
@[simp] theorem hasNoBot_loanMut (ℓ : Loan) : (LLBCVal.loanMut ℓ).hasNoBot = true := rfl
@[simp] theorem hasNoBot_borrowMut (ℓ : Loan) (inner : LLBCVal) :
    (LLBCVal.borrowMut ℓ inner).hasNoBot = inner.hasNoBot := rfl
@[simp] theorem hasNoBot_loanShr (ℓ : Loan) (snap : LLBCVal) :
    (LLBCVal.loanShr ℓ snap).hasNoBot = snap.hasNoBot := rfl
@[simp] theorem hasNoBot_borrowShr (ℓ : Loan) : (LLBCVal.borrowShr ℓ).hasNoBot = true := rfl
@[simp] theorem hasNoBot_borrowRes (ℓ : Loan) : (LLBCVal.borrowRes ℓ).hasNoBot = true := rfl
@[simp] theorem hasNoBot_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).hasNoBot = inner.hasNoBot := rfl
@[simp] theorem hasNoBot_unsafeCell (cid : CellId) (bs : List ByteVal) :
    (LLBCVal.unsafeCell cid bs).hasNoBot = true := rfl
@[simp] theorem hasNoBot_unsafeCellShr (cid : CellId) (γ_sh : Iris.GName) :
    (LLBCVal.unsafeCellShr cid γ_sh).hasNoBot = true := rfl
@[simp] theorem hasNoBot_adt (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adt mv aux).hasNoBot = true := rfl
@[simp] theorem hasNoBot_adtShr (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adtShr mv aux).hasNoBot = true := rfl
@[simp] theorem hasNoBot_dynObj (vt : MrThinPtr) (inner : AbsVal) :
    (LLBCVal.dynObj vt inner).hasNoBot = true := rfl
@[simp] theorem hasNoBot_unit : LLBCVal.unit.hasNoBot = true := rfl

mutual
  /-- Whether `v` contains no shared-state wrappers (`.loanShr`, `.unsafeCellShr`, `.adtShr`). -/
  def isUnshared : LLBCVal → Bool
    | .loanShr _ _ => false
    | .unsafeCellShr _ _ => false
    | .adtShr _ _ => false
    | .borrowMut _ inner => inner.isUnshared
    | .box _ inner => inner.isUnshared
    | .tuple fs => isUnsharedList fs
    | .variant _ fs => isUnsharedList fs
    | .array es => isUnsharedList es
    | .slice es => isUnsharedList es
    | _ => true

  def isUnsharedList : List LLBCVal → Bool
    | [] => true
    | v :: vs => v.isUnshared && isUnsharedList vs
end

@[simp] theorem isUnsharedList_eq_all (fs : List LLBCVal) :
    isUnsharedList fs = fs.all isUnshared := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [isUnsharedList, ih]

@[simp] theorem isUnshared_bool (b : Bool) : (LLBCVal.bool b).isUnshared = true := rfl
@[simp] theorem isUnshared_int (n : Int) : (LLBCVal.int n).isUnshared = true := rfl
@[simp] theorem isUnshared_char (c : UInt32) : (LLBCVal.char c).isUnshared = true := rfl
@[simp] theorem isUnshared_rawByte (b : ByteVal) : (LLBCVal.rawByte b).isUnshared = true := rfl
@[simp] theorem isUnshared_tuple (fs : List LLBCVal) :
    (LLBCVal.tuple fs).isUnshared = fs.all LLBCVal.isUnshared := isUnsharedList_eq_all fs
@[simp] theorem isUnshared_variant (d : Int) (fs : List LLBCVal) :
    (LLBCVal.variant d fs).isUnshared = fs.all LLBCVal.isUnshared := isUnsharedList_eq_all fs
@[simp] theorem isUnshared_array (es : List LLBCVal) :
    (LLBCVal.array es).isUnshared = es.all LLBCVal.isUnshared := isUnsharedList_eq_all es
@[simp] theorem isUnshared_slice (es : List LLBCVal) :
    (LLBCVal.slice es).isUnshared = es.all LLBCVal.isUnshared := isUnsharedList_eq_all es
@[simp] theorem isUnshared_union (cs : List (List ByteVal)) : (LLBCVal.union cs).isUnshared = true := rfl
@[simp] theorem isUnshared_fnDef : LLBCVal.fnDef.isUnshared = true := rfl
@[simp] theorem isUnshared_fnPtr (p : MrThinPtr) : (LLBCVal.fnPtr p).isUnshared = true := rfl
@[simp] theorem isUnshared_rawPtr (p : MrPtr) : (LLBCVal.rawPtr p).isUnshared = true := rfl
@[simp] theorem isUnshared_bot : LLBCVal.bot.isUnshared = true := rfl
@[simp] theorem isUnshared_loanMut (ℓ : Loan) : (LLBCVal.loanMut ℓ).isUnshared = true := rfl
@[simp] theorem isUnshared_borrowMut (ℓ : Loan) (inner : LLBCVal) :
    (LLBCVal.borrowMut ℓ inner).isUnshared = inner.isUnshared := rfl
@[simp] theorem isUnshared_loanShr (ℓ : Loan) (snap : LLBCVal) :
    (LLBCVal.loanShr ℓ snap).isUnshared = false := rfl
@[simp] theorem isUnshared_borrowShr (ℓ : Loan) : (LLBCVal.borrowShr ℓ).isUnshared = true := rfl
@[simp] theorem isUnshared_borrowRes (ℓ : Loan) : (LLBCVal.borrowRes ℓ).isUnshared = true := rfl
@[simp] theorem isUnshared_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).isUnshared = inner.isUnshared := rfl
@[simp] theorem isUnshared_unsafeCell (cid : CellId) (bs : List ByteVal) :
    (LLBCVal.unsafeCell cid bs).isUnshared = true := rfl
@[simp] theorem isUnshared_unsafeCellShr (cid : CellId) (γ_sh : Iris.GName) :
    (LLBCVal.unsafeCellShr cid γ_sh).isUnshared = false := rfl
@[simp] theorem isUnshared_adt (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adt mv aux).isUnshared = true := rfl
@[simp] theorem isUnshared_adtShr (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adtShr mv aux).isUnshared = false := rfl
@[simp] theorem isUnshared_dynObj (vt : MrThinPtr) (inner : AbsVal) :
    (LLBCVal.dynObj vt inner).isUnshared = true := rfl
@[simp] theorem isUnshared_unit : LLBCVal.unit.isUnshared = true := rfl

mutual
  /-- Structural deep-freeze predicate on `LLBCVal`: `false` iff `v` contains an
      `.unsafeCell`, `.unsafeCellShr`, `.adt`, or `.adtShr` anywhere. -/
  def isDeepFreezeVal : LLBCVal → Bool
    | .unsafeCell _ _ => false
    | .unsafeCellShr _ _ => false
    | .adt _ _ => false
    | .adtShr _ _ => false
    | .borrowMut _ inner => inner.isDeepFreezeVal
    | .loanShr _ snap => snap.isDeepFreezeVal
    | .box _ inner => inner.isDeepFreezeVal
    | .tuple fs => isDeepFreezeValList fs
    | .variant _ fs => isDeepFreezeValList fs
    | .array es => isDeepFreezeValList es
    | .slice es => isDeepFreezeValList es
    | _ => true

  def isDeepFreezeValList : List LLBCVal → Bool
    | [] => true
    | v :: vs => v.isDeepFreezeVal && isDeepFreezeValList vs
end

@[simp] theorem isDeepFreezeValList_eq_all (fs : List LLBCVal) :
    isDeepFreezeValList fs = fs.all isDeepFreezeVal := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [isDeepFreezeValList, ih]

@[simp] theorem isDeepFreezeVal_bool (b : Bool) : (LLBCVal.bool b).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_int (n : Int) : (LLBCVal.int n).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_char (c : UInt32) : (LLBCVal.char c).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_rawByte (b : ByteVal) : (LLBCVal.rawByte b).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_tuple (fs : List LLBCVal) :
    (LLBCVal.tuple fs).isDeepFreezeVal = fs.all LLBCVal.isDeepFreezeVal := isDeepFreezeValList_eq_all fs
@[simp] theorem isDeepFreezeVal_variant (d : Int) (fs : List LLBCVal) :
    (LLBCVal.variant d fs).isDeepFreezeVal = fs.all LLBCVal.isDeepFreezeVal := isDeepFreezeValList_eq_all fs
@[simp] theorem isDeepFreezeVal_array (es : List LLBCVal) :
    (LLBCVal.array es).isDeepFreezeVal = es.all LLBCVal.isDeepFreezeVal := isDeepFreezeValList_eq_all es
@[simp] theorem isDeepFreezeVal_slice (es : List LLBCVal) :
    (LLBCVal.slice es).isDeepFreezeVal = es.all LLBCVal.isDeepFreezeVal := isDeepFreezeValList_eq_all es
@[simp] theorem isDeepFreezeVal_union (cs : List (List ByteVal)) : (LLBCVal.union cs).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_fnDef : LLBCVal.fnDef.isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_fnPtr (p : MrThinPtr) : (LLBCVal.fnPtr p).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_rawPtr (p : MrPtr) : (LLBCVal.rawPtr p).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_bot : LLBCVal.bot.isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_loanMut (ℓ : Loan) : (LLBCVal.loanMut ℓ).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_borrowMut (ℓ : Loan) (inner : LLBCVal) :
    (LLBCVal.borrowMut ℓ inner).isDeepFreezeVal = inner.isDeepFreezeVal := rfl
@[simp] theorem isDeepFreezeVal_loanShr (ℓ : Loan) (snap : LLBCVal) :
    (LLBCVal.loanShr ℓ snap).isDeepFreezeVal = snap.isDeepFreezeVal := rfl
@[simp] theorem isDeepFreezeVal_borrowShr (ℓ : Loan) : (LLBCVal.borrowShr ℓ).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_borrowRes (ℓ : Loan) : (LLBCVal.borrowRes ℓ).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).isDeepFreezeVal = inner.isDeepFreezeVal := rfl
@[simp] theorem isDeepFreezeVal_unsafeCell (cid : CellId) (bs : List ByteVal) :
    (LLBCVal.unsafeCell cid bs).isDeepFreezeVal = false := rfl
@[simp] theorem isDeepFreezeVal_unsafeCellShr (cid : CellId) (γ_sh : Iris.GName) :
    (LLBCVal.unsafeCellShr cid γ_sh).isDeepFreezeVal = false := rfl
@[simp] theorem isDeepFreezeVal_adt (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adt mv aux).isDeepFreezeVal = false := rfl
@[simp] theorem isDeepFreezeVal_adtShr (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adtShr mv aux).isDeepFreezeVal = false := rfl
@[simp] theorem isDeepFreezeVal_dynObj (vt : MrThinPtr) (inner : AbsVal) :
    (LLBCVal.dynObj vt inner).isDeepFreezeVal = true := rfl
@[simp] theorem isDeepFreezeVal_unit : LLBCVal.unit.isDeepFreezeVal = true := rfl

/-! ### Predicate Implications -/

theorem hasOuterLoan_eq_false_of_hasNoLoans {v : LLBCVal} (h : v.hasNoLoans = true) :
    v.hasOuterLoan = false := by
  induction v using LLBCVal.ind with
  | tuple fs ih | variant _ fs ih | array fs ih | slice fs ih =>
    simp only [hasNoLoans_tuple, hasNoLoans_variant, hasNoLoans_array, hasNoLoans_slice,
      List.all_eq_true] at h
    simp only [hasOuterLoan_tuple, hasOuterLoan_variant, hasOuterLoan_array, hasOuterLoan_slice,
      Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨f, hf, houter⟩
    exact absurd (ih f hf (h f hf)) (by simp [houter])
  | loanMut _ | loanShr _ _ => simp at h
  | _ => simp

theorem not_hasOuterLoan_of_hasNoLoans {v : LLBCVal} (h : v.hasNoLoans = true) :
    !v.hasOuterLoan = true := by
  simp [hasOuterLoan_eq_false_of_hasNoLoans h]

theorem hasNoLoanShr_of_hasNoLoans {v : LLBCVal} (h : v.hasNoLoans = true) :
    v.hasNoLoanShr = true := by
  induction v using LLBCVal.ind with
  | tuple fs ih | variant _ fs ih | array fs ih | slice fs ih =>
    simp only [hasNoLoans_tuple, hasNoLoans_variant, hasNoLoans_array, hasNoLoans_slice,
      List.all_eq_true] at h
    simp only [hasNoLoanShr_tuple, hasNoLoanShr_variant, hasNoLoanShr_array, hasNoLoanShr_slice,
      List.all_eq_true]
    intro f hf
    exact ih f hf (h f hf)
  | borrowMut _ inner ih | box _ inner ih =>
    simp at h ⊢
    exact ih h
  | loanMut _ | loanShr _ _ => simp at h
  | _ => simp

theorem hasNoLoanShr_of_isUnshared {v : LLBCVal} (h : v.isUnshared = true) :
    v.hasNoLoanShr = true := by
  induction v using LLBCVal.ind with
  | tuple fs ih | variant _ fs ih | array fs ih | slice fs ih =>
    simp only [isUnshared_tuple, isUnshared_variant, isUnshared_array, isUnshared_slice,
      List.all_eq_true] at h
    simp only [hasNoLoanShr_tuple, hasNoLoanShr_variant, hasNoLoanShr_array, hasNoLoanShr_slice,
      List.all_eq_true]
    intro f hf
    exact ih f hf (h f hf)
  | borrowMut _ inner ih | box _ inner ih =>
    simp at h ⊢
    exact ih h
  | loanShr _ _ => simp at h
  | _ => simp

end LLBCVal

/-! ## Canonical Sharing Relation (`ShareRel`) -/

/-- Canonical relation between an unshared `LLBCVal` and its shared counterpart:
    interior-mutable wrappers (`unsafeCell`, `adt`) transition to their shared variants
    (`unsafeCellShr`, `adtShr`), while structural containers (`tuple`, `variant`, `array`,
    `slice`, `borrowMut`, `box`) recurse. -/
inductive ShareRel : LLBCVal → LLBCVal → Prop where
  | bool (b : Bool) : ShareRel (.bool b) (.bool b)
  | int (n : Int) : ShareRel (.int n) (.int n)
  | char (c : UInt32) : ShareRel (.char c) (.char c)
  | rawByte (b : ByteVal) : ShareRel (.rawByte b) (.rawByte b)
  | tuple {vs us : List LLBCVal} : List.Forall₂ ShareRel vs us → ShareRel (.tuple vs) (.tuple us)
  | variant {d : Int} {vs us : List LLBCVal} : List.Forall₂ ShareRel vs us → ShareRel (.variant d vs) (.variant d us)
  | array {vs us : List LLBCVal} : List.Forall₂ ShareRel vs us → ShareRel (.array vs) (.array us)
  | slice {vs us : List LLBCVal} : List.Forall₂ ShareRel vs us → ShareRel (.slice vs) (.slice us)
  | union (cs : List (List ByteVal)) : ShareRel (.union cs) (.union cs)
  | fnDef : ShareRel .fnDef .fnDef
  | fnPtr (p : MrThinPtr) : ShareRel (.fnPtr p) (.fnPtr p)
  | rawPtr (p : MrPtr) : ShareRel (.rawPtr p) (.rawPtr p)
  | borrowMut {ℓ : Loan} {v u : LLBCVal} : ShareRel v u → ShareRel (.borrowMut ℓ v) (.borrowMut ℓ u)
  | borrowShr (ℓ : Loan) : ShareRel (.borrowShr ℓ) (.borrowShr ℓ)
  | borrowRes (ℓ : Loan) : ShareRel (.borrowRes ℓ) (.borrowRes ℓ)
  | box {p' : MrPlace} {v u : LLBCVal} : ShareRel v u → ShareRel (.box p' v) (.box p' u)
  | unsafeCell (cid : CellId) (bs : List ByteVal) (γ_sh : Iris.GName) :
      ShareRel (.unsafeCell cid bs) (.unsafeCellShr cid γ_sh)
  | adt (mv : AbsVal) (ownAux shrAux : AbsAux) :
      ShareRel (.adt mv ownAux) (.adtShr mv shrAux)
  | dynObj (vt : MrThinPtr) (inner : AbsVal) : ShareRel (.dynObj vt inner) (.dynObj vt inner)

namespace ShareRel

private theorem all_left_of_forall₂ {p : LLBCVal → Bool} {vs us : List LLBCVal}
    (hfa : List.Forall₂ ShareRel vs us)
    (ih : ∀ v ∈ vs, ∀ u, ShareRel v u → p v = true) :
    vs.all p = true := by
  induction hfa with
  | nil => rfl
  | cons hxy _ ihfa =>
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨ih _ List.mem_cons_self _ hxy,
      ihfa (fun x hx => ih x (List.mem_cons_of_mem _ hx))⟩

private theorem forall₂_refl_of {vs : List LLBCVal}
    (h : ∀ v ∈ vs, ShareRel v v) : List.Forall₂ ShareRel vs vs := by
  induction vs with
  | nil => exact .nil
  | cons _ _ ih =>
    exact .cons (h _ List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem forall₂_eq_left {vs us : List LLBCVal}
    (hfa : List.Forall₂ ShareRel vs us)
    (ih : ∀ v ∈ vs, ∀ u, ShareRel v u → v.isDeepFreezeVal = true → u = v)
    (hdf : vs.all LLBCVal.isDeepFreezeVal = true) : us = vs := by
  induction hfa with
  | nil => rfl
  | cons hxy _ ihfa =>
    simp only [List.all_cons, Bool.and_eq_true] at hdf
    congr 1
    · exact ih _ List.mem_cons_self _ hxy hdf.1
    · exact ihfa (fun x hx => ih x (List.mem_cons_of_mem _ hx)) hdf.2

private theorem forall₂_eq_right {vs us : List LLBCVal}
    (hfa : List.Forall₂ ShareRel vs us)
    (ih : ∀ v ∈ vs, ∀ u, ShareRel v u → u.isDeepFreezeVal = true → v = u)
    (hdf : us.all LLBCVal.isDeepFreezeVal = true) : vs = us := by
  induction hfa with
  | nil => rfl
  | cons hxy _ ihfa =>
    simp only [List.all_cons, Bool.and_eq_true] at hdf
    congr 1
    · exact ih _ List.mem_cons_self _ hxy hdf.1
    · exact ihfa (fun x hx => ih x (List.mem_cons_of_mem _ hx)) hdf.2

theorem hasNoLoans_left {v u : LLBCVal} (h : ShareRel v u) : v.hasNoLoans = true := by
  induction v using LLBCVal.ind generalizing u with
  | tuple fs ih =>
    cases h with | tuple hfa => simpa using all_left_of_forall₂ hfa ih
  | variant _ fs ih =>
    cases h with | variant hfa => simpa using all_left_of_forall₂ hfa ih
  | array es ih =>
    cases h with | array hfa => simpa using all_left_of_forall₂ hfa ih
  | slice es ih =>
    cases h with | slice hfa => simpa using all_left_of_forall₂ hfa ih
  | borrowMut _ _ ih =>
    cases h with | borrowMut h' => exact ih h'
  | box _ _ ih =>
    cases h with | box h' => exact ih h'
  | bot | loanMut _ | loanShr _ _ => cases h
  | _ => simp

theorem hasNoBot_left {v u : LLBCVal} (h : ShareRel v u) : v.hasNoBot = true := by
  induction v using LLBCVal.ind generalizing u with
  | tuple fs ih =>
    cases h with | tuple hfa => simpa using all_left_of_forall₂ hfa ih
  | variant _ fs ih =>
    cases h with | variant hfa => simpa using all_left_of_forall₂ hfa ih
  | array es ih =>
    cases h with | array hfa => simpa using all_left_of_forall₂ hfa ih
  | slice es ih =>
    cases h with | slice hfa => simpa using all_left_of_forall₂ hfa ih
  | borrowMut _ _ ih =>
    cases h with | borrowMut h' => exact ih h'
  | box _ _ ih =>
    cases h with | box h' => exact ih h'
  | bot | loanMut _ | loanShr _ _ => cases h
  | _ => simp

theorem hasOuterLoan_left {v u : LLBCVal} (h : ShareRel v u) : v.hasOuterLoan = false :=
  LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (hasNoLoans_left h)

theorem ne_bot_left {v u : LLBCVal} (h : ShareRel v u) : v ≠ .bot := by
  intro hbot
  subst hbot
  exact absurd (hasNoBot_left h) (by simp)

theorem isUnshared_left {v u : LLBCVal} (h : ShareRel v u) : v.isUnshared = true := by
  induction v using LLBCVal.ind generalizing u with
  | tuple fs ih =>
    cases h with | tuple hfa => simpa using all_left_of_forall₂ hfa ih
  | variant _ fs ih =>
    cases h with | variant hfa => simpa using all_left_of_forall₂ hfa ih
  | array es ih =>
    cases h with | array hfa => simpa using all_left_of_forall₂ hfa ih
  | slice es ih =>
    cases h with | slice hfa => simpa using all_left_of_forall₂ hfa ih
  | borrowMut _ _ ih =>
    cases h with | borrowMut h' => exact ih h'
  | box _ _ ih =>
    cases h with | box h' => exact ih h'
  | bot | loanMut _ | loanShr _ _ | unsafeCellShr _ _ | adtShr _ _ => cases h
  | _ => simp

theorem refl_of_isDeepFreezeVal {v : LLBCVal}
    (hloans : v.hasNoLoans = true) (hbot : v.hasNoBot = true)
    (hdf : v.isDeepFreezeVal = true) : ShareRel v v := by
  induction v using LLBCVal.ind with
  | bool b => exact .bool b
  | int n => exact .int n
  | char c => exact .char c
  | rawByte b => exact .rawByte b
  | tuple fs ih =>
    simp only [LLBCVal.hasNoLoans_tuple, List.all_eq_true] at hloans
    simp only [LLBCVal.hasNoBot_tuple, List.all_eq_true] at hbot
    simp only [LLBCVal.isDeepFreezeVal_tuple, List.all_eq_true] at hdf
    exact .tuple (forall₂_refl_of fun f hf => ih f hf (hloans f hf) (hbot f hf) (hdf f hf))
  | variant d fs ih =>
    simp only [LLBCVal.hasNoLoans_variant, List.all_eq_true] at hloans
    simp only [LLBCVal.hasNoBot_variant, List.all_eq_true] at hbot
    simp only [LLBCVal.isDeepFreezeVal_variant, List.all_eq_true] at hdf
    exact .variant (forall₂_refl_of fun f hf => ih f hf (hloans f hf) (hbot f hf) (hdf f hf))
  | array es ih =>
    simp only [LLBCVal.hasNoLoans_array, List.all_eq_true] at hloans
    simp only [LLBCVal.hasNoBot_array, List.all_eq_true] at hbot
    simp only [LLBCVal.isDeepFreezeVal_array, List.all_eq_true] at hdf
    exact .array (forall₂_refl_of fun e he => ih e he (hloans e he) (hbot e he) (hdf e he))
  | slice es ih =>
    simp only [LLBCVal.hasNoLoans_slice, List.all_eq_true] at hloans
    simp only [LLBCVal.hasNoBot_slice, List.all_eq_true] at hbot
    simp only [LLBCVal.isDeepFreezeVal_slice, List.all_eq_true] at hdf
    exact .slice (forall₂_refl_of fun e he => ih e he (hloans e he) (hbot e he) (hdf e he))
  | union cs => exact .union cs
  | fnDef => exact .fnDef
  | fnPtr p => exact .fnPtr p
  | rawPtr p => exact .rawPtr p
  | bot => simp at hbot
  | loanMut _ | loanShr _ _ => simp at hloans
  | borrowMut _ inner ih =>
    simp only [LLBCVal.hasNoLoans_borrowMut, LLBCVal.hasNoBot_borrowMut, LLBCVal.isDeepFreezeVal_borrowMut] at hloans hbot hdf
    exact .borrowMut (ih hloans hbot hdf)
  | borrowShr ℓ => exact .borrowShr ℓ
  | borrowRes ℓ => exact .borrowRes ℓ
  | box _ inner ih =>
    simp only [LLBCVal.hasNoLoans_box, LLBCVal.hasNoBot_box, LLBCVal.isDeepFreezeVal_box] at hloans hbot hdf
    exact .box (ih hloans hbot hdf)
  | unsafeCell _ _ | unsafeCellShr _ _ | adt _ _ | adtShr _ _ => simp at hdf
  | dynObj vt inner => exact .dynObj vt inner

theorem eq_of_isDeepFreezeVal_left {v u : LLBCVal}
    (h : ShareRel v u) (hdf : v.isDeepFreezeVal = true) : u = v := by
  induction v using LLBCVal.ind generalizing u with
  | tuple fs ih =>
    cases h with
    | tuple hfa =>
      simp only [LLBCVal.isDeepFreezeVal_tuple] at hdf
      exact congrArg LLBCVal.tuple (forall₂_eq_left hfa ih hdf)
  | variant d fs ih =>
    cases h with
    | variant hfa =>
      simp only [LLBCVal.isDeepFreezeVal_variant] at hdf
      exact congrArg (LLBCVal.variant d) (forall₂_eq_left hfa ih hdf)
  | array es ih =>
    cases h with
    | array hfa =>
      simp only [LLBCVal.isDeepFreezeVal_array] at hdf
      exact congrArg LLBCVal.array (forall₂_eq_left hfa ih hdf)
  | slice es ih =>
    cases h with
    | slice hfa =>
      simp only [LLBCVal.isDeepFreezeVal_slice] at hdf
      exact congrArg LLBCVal.slice (forall₂_eq_left hfa ih hdf)
  | borrowMut _ _ ih =>
    cases h with
    | borrowMut h' =>
      simp only [LLBCVal.isDeepFreezeVal_borrowMut] at hdf
      exact congrArg (LLBCVal.borrowMut _) (ih h' hdf)
  | box _ _ ih =>
    cases h with
    | box h' =>
      simp only [LLBCVal.isDeepFreezeVal_box] at hdf
      exact congrArg (LLBCVal.box _) (ih h' hdf)
  | unsafeCell _ _ | unsafeCellShr _ _ | adt _ _ | adtShr _ _ => simp at hdf
  | bot | loanMut _ | loanShr _ _ => cases h
  | _ => cases h; rfl

theorem eq_of_isDeepFreezeVal_right {v u : LLBCVal}
    (h : ShareRel v u) (hdf : u.isDeepFreezeVal = true) : v = u := by
  induction v using LLBCVal.ind generalizing u with
  | tuple fs ih =>
    cases h with
    | tuple hfa =>
      simp only [LLBCVal.isDeepFreezeVal_tuple] at hdf
      exact congrArg LLBCVal.tuple (forall₂_eq_right hfa ih hdf)
  | variant d fs ih =>
    cases h with
    | variant hfa =>
      simp only [LLBCVal.isDeepFreezeVal_variant] at hdf
      exact congrArg (LLBCVal.variant d) (forall₂_eq_right hfa ih hdf)
  | array es ih =>
    cases h with
    | array hfa =>
      simp only [LLBCVal.isDeepFreezeVal_array] at hdf
      exact congrArg LLBCVal.array (forall₂_eq_right hfa ih hdf)
  | slice es ih =>
    cases h with
    | slice hfa =>
      simp only [LLBCVal.isDeepFreezeVal_slice] at hdf
      exact congrArg LLBCVal.slice (forall₂_eq_right hfa ih hdf)
  | borrowMut _ _ ih =>
    cases h with
    | borrowMut h' =>
      simp only [LLBCVal.isDeepFreezeVal_borrowMut] at hdf
      exact congrArg (LLBCVal.borrowMut _) (ih h' hdf)
  | box _ _ ih =>
    cases h with
    | box h' =>
      simp only [LLBCVal.isDeepFreezeVal_box] at hdf
      exact congrArg (LLBCVal.box _) (ih h' hdf)
  | bot | loanMut _ | loanShr _ _ | unsafeCellShr _ _ | adtShr _ _ => cases h
  | unsafeCell _ _ | adt _ _ => cases h; simp at hdf
  | _ => cases h; rfl

end ShareRel

end LLBC
