import Proofs.Aeneas.Sym.Syntax

/-!
# 1-Hole Symbolic Contexts, Charon `0.1.340` Place Resolution, and Occurrence Algebra (`Aeneas.Sym.Holes`)

1. **1-Hole Symbolic Value & State Contexts (`SymValCtx`, `SymHole`)**:
   - Single-inductive zipper context `SymValCtx` (`.hole`, `.tuple`, `.variant`, `.array`,
     `.slice`, `.box`, `.borrowMut`, `.loanShr`) with `plug`, `comp`, `extract?`,
     substitutions, and algebraic laws (`plug_hole`, `plug_comp`, `plug_inj`).
   - State-level `SymHole` (`.localHole x C` | `.anonHole u C`) with `read?`, `write?`,
     and frame/read-after-write lemmas (`read?_write?_same`, `read?_write?_ne_local`,
     `read?_write?_ne_anon`).
2. **Charon `0.1.340` Place Resolution (`ResolvePlace`, `ResolvePlaceRead`, `PlaceDerefPrefixInit`)**:
   - Mutable/owned `ResolvePlace` & `resolvePlace?` handling `.loc x`, `.field` (struct/tuple/enum
     downcast), `.index`, `.deref` through `.borrowMut` & `.box`, and Charon `0.1.340`
     `SymVal.boxDerefPtr boxPlace innerTy` (`P1-3`), with `resolvePlace?_sound`.
   - Shared/read-only `ResolvePlaceRead` & `resolvePlaceRead?` traversing `.borrowShr ℓ` to
     matching `.loanShr ℓ snap` across `locals`, `anons`, `abs`, and `staticLoans` (plus
     `.global gid`), and `PlaceDerefPrefixInit` for `PlaceMention` & `Drop`.
3. **Loan / Borrow / `SymId` Occurrence Algebra**:
   - Occurrence lists (`loansInVal`, `mutLoansInVal`, `shrLoansInVal`, `mutBorrowsInVal`,
     `shrBorrowsInVal`, `resBorrowsInVal`, `symsInVal`, `symBsInVal`) and context counterparts
     with `*_plug` permutation, membership, and count decomposition lemmas for `Sym/State.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 1: `SymVal` Induction, List Zipper Helpers, & `SymState` Map Lemmas -/

section Helpers

/-- Structural induction principle for `SymVal` handling list-based constructors. -/
@[elab_as_elim]
theorem SymVal.ind {motive : SymVal → Prop}
    (bool : ∀ b, motive (.bool b)) (int : ∀ it n, motive (.int it n))
    (char : ∀ c, motive (.char c)) (fnDef : ∀ fp, motive (.fnDef fp))
    (tuple : ∀ fs, (∀ f ∈ fs, motive f) → motive (.tuple fs))
    (variant : ∀ tyId vid disc fs, (∀ f ∈ fs, motive f) → motive (.variant tyId vid disc fs))
    (array : ∀ elemTy es, (∀ e ∈ es, motive e) → motive (.array elemTy es))
    (slice : ∀ elemTy es, (∀ e ∈ es, motive e) → motive (.slice elemTy es))
    (box : ∀ inner, motive inner → motive (.box inner))
    (boxDerefPtr : ∀ boxPlace innerTy, motive (.boxDerefPtr boxPlace innerTy))
    (bot : ∀ ty, motive (.bot ty)) (loanMut : ∀ ℓ ty, motive (.loanMut ℓ ty))
    (borrowMut : ∀ ℓ inner, motive inner → motive (.borrowMut ℓ inner))
    (loanShr : ∀ ℓ snap, motive snap → motive (.loanShr ℓ snap))
    (borrowShr : ∀ ℓ ty, motive (.borrowShr ℓ ty)) (borrowRes : ∀ ℓ ty, motive (.borrowRes ℓ ty))
    (borrowFake : ∀ ty, motive (.borrowFake ty)) (sym : ∀ σ ty, motive (.sym σ ty))
    (symB : ∀ σ ty, motive (.symB σ ty)) (ignored : ∀ ty, motive (.ignored ty)) :
    ∀ v, motive v
  | .bool b => bool b | .int it n => int it n | .char c => char c | .fnDef fp => fnDef fp
  | .tuple fs => tuple fs (fun f hf =>
      have : sizeOf f < sizeOf (SymVal.tuple fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
      SymVal.ind bool int char fnDef tuple variant array slice box boxDerefPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes borrowFake sym symB ignored f)
  | .variant tyId vid disc fs => variant tyId vid disc fs (fun f hf =>
      have : sizeOf f < sizeOf (SymVal.variant tyId vid disc fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
      SymVal.ind bool int char fnDef tuple variant array slice box boxDerefPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes borrowFake sym symB ignored f)
  | .array elemTy es => array elemTy es (fun e he =>
      have : sizeOf e < sizeOf (SymVal.array elemTy es) := by have := list_mem_sizeOf_lt he; simp_wf; omega
      SymVal.ind bool int char fnDef tuple variant array slice box boxDerefPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes borrowFake sym symB ignored e)
  | .slice elemTy es => slice elemTy es (fun e he =>
      have : sizeOf e < sizeOf (SymVal.slice elemTy es) := by have := list_mem_sizeOf_lt he; simp_wf; omega
      SymVal.ind bool int char fnDef tuple variant array slice box boxDerefPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes borrowFake sym symB ignored e)
  | .box inner => box inner (SymVal.ind bool int char fnDef tuple variant array slice box boxDerefPtr
        bot loanMut borrowMut loanShr borrowShr borrowRes borrowFake sym symB ignored inner)
  | .boxDerefPtr boxPlace innerTy => boxDerefPtr boxPlace innerTy
  | .bot ty => bot ty | .loanMut ℓ ty => loanMut ℓ ty
  | .borrowMut ℓ inner => borrowMut ℓ inner (SymVal.ind bool int char fnDef tuple variant array slice
        box boxDerefPtr bot loanMut borrowMut loanShr borrowShr borrowRes borrowFake sym symB ignored inner)
  | .loanShr ℓ snap => loanShr ℓ snap (SymVal.ind bool int char fnDef tuple variant array slice
        box boxDerefPtr bot loanMut borrowMut loanShr borrowShr borrowRes borrowFake sym symB ignored snap)
  | .borrowShr ℓ ty => borrowShr ℓ ty | .borrowRes ℓ ty => borrowRes ℓ ty
  | .borrowFake ty => borrowFake ty | .sym σ ty => sym σ ty
  | .symB σ ty => symB σ ty | .ignored ty => ignored ty
termination_by v => sizeOf v

/-- Split `xs` at index `i` into `(pre, x, post)` such that `xs = pre ++ x :: post` and `pre.length = i`. -/
def splitListAt? {α : Type} : List α → Nat → Option (List α × α × List α)
  | [], _ => none
  | x :: xs, 0 => some ([], x, xs)
  | x :: xs, i + 1 => (splitListAt? xs i).map fun (pre, y, post) => (x :: pre, y, post)

theorem splitListAt?_eq_some_iff {α : Type} {xs : List α} {i : Nat}
    {pre : List α} {x : α} {post : List α} :
    splitListAt? xs i = some (pre, x, post) ↔ xs = pre ++ x :: post ∧ pre.length = i := by
  induction xs generalizing i pre with
  | nil => cases i <;> simp [splitListAt?]
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [splitListAt?, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨heq, hlen⟩
        cases pre with | nil => simp at heq; exact ⟨rfl, heq.1, heq.2⟩ | cons _ _ => simp at hlen
    | succ i' =>
      simp only [splitListAt?, Option.map_eq_some_iff, Prod.exists]
      constructor
      · rintro ⟨pre', y, post', hsp, hmk⟩
        cases hmk; obtain ⟨rfl, rfl⟩ := ih.mp hsp; exact ⟨rfl, rfl⟩
      · rintro ⟨heq, hlen⟩
        cases pre with
        | nil => simp at hlen
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htl⟩
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          exact ⟨ps, x, post, ih.mpr ⟨htl, hlen⟩, rfl⟩

@[simp] theorem splitListAt?_append_self {α : Type} (pre : List α) (x : α) (post : List α) :
    splitListAt? (pre ++ x :: post) pre.length = some (pre, x, post) :=
  splitListAt?_eq_some_iff.mpr ⟨rfl, rfl⟩

/-- Match `xs` against `pre ++ v :: post` and return `v` when `pre` and `post` agree. -/
def matchListAround? (pre xs post : List SymVal) : Option SymVal :=
  match pre, xs with
  | [], x :: rest => if rest == post then some x else none
  | p :: ps, x :: xs' => if p == x then matchListAround? ps xs' post else none
  | _, [] => none

@[simp] theorem matchListAround?_plug (pre : List SymVal) (v : SymVal) (post : List SymVal) :
    matchListAround? pre (pre ++ v :: post) post = some v := by
  induction pre with | nil => simp [matchListAround?] | cons p ps ih => simp [matchListAround?, ih]

theorem matchListAround?_eq_some_iff {pre xs post : List SymVal} {v : SymVal} :
    matchListAround? pre xs post = some v ↔ xs = pre ++ v :: post := by
  induction pre generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [matchListAround?]
    | cons x rest =>
      simp only [matchListAround?, List.nil_append]
      by_cases h : rest = post
      · subst h; simp [eq_comm]
      · have hb : (rest == post) = false := beq_false_of_ne h; simp [hb, h]
  | cons p ps ih =>
    cases xs with
    | nil => simp [matchListAround?]
    | cons x xs' =>
      simp only [matchListAround?, List.cons_append]
      by_cases hp : p = x
      · subst hp; simp only [beq_self_eq_true, ↓reduceIte, ih, List.cons.injEq, true_and]
      · have hb : (p == x) = false := beq_false_of_ne hp
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(fun h => by cases h), (fun h => by simp only [List.cons.injEq] at h; exact absurd h.1.symm hp)⟩

theorem append_cons_inj_of_length_eq {α : Type} {pre₁ pre₂ post₁ post₂ : List α} {x y : α}
    (hlen : pre₁.length = pre₂.length) (heq : pre₁ ++ x :: post₁ = pre₂ ++ y :: post₂) :
    pre₁ = pre₂ ∧ x = y ∧ post₁ = post₂ := by
  induction pre₁ generalizing pre₂ with
  | nil => cases pre₂ with | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq⟩ | cons _ _ => simp at hlen
  | cons a as ih =>
    cases pre₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq, List.cons_append, List.cons.injEq] at hlen heq
      obtain ⟨rfl, hrest⟩ := heq; obtain ⟨rfl, rfl, rfl⟩ := ih hlen hrest; exact ⟨rfl, rfl, rfl⟩

/-- Resolve an optional MIR array/slice index (`fromEnd = true` indexes from the back). -/
def resolveIndex? (idx? : Option Nat) (fromEnd : Bool) (len : Nat) : Option Nat :=
  match idx? with
  | none => none
  | some i => if fromEnd then (if 1 ≤ i ∧ i ≤ len then some (len - i) else none) else (if i < len then some i else none)

theorem SymPlace.push_inj {p₁ p₂ : SymPlace} {e₁ e₂ : SymProjElem}
    (h : p₁.push e₁ = p₂.push e₂) : p₁ = p₂ ∧ e₁ = e₂ := by
  rcases p₁ with ⟨r₁, pr₁⟩; rcases p₂ with ⟨r₂, pr₂⟩
  simp only [SymPlace.push, SymPlace.mk.injEq] at h; rcases h with ⟨rfl, hproj⟩
  have hrev := congrArg List.reverse hproj
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
  obtain ⟨rfl, hr⟩ := hrev
  exact ⟨congrArg (SymPlace.mk r₁) (List.reverse_inj.mp hr), rfl⟩

end Helpers

section MapHelpers

theorem SymState.getLocal?_setLocal_self (Ω : SymState) (x : LocalId) (s : LocalSlot) :
    (Ω.setLocal x s).getLocal? x = some s := by simp [SymState.getLocal?, SymState.setLocal]

theorem SymState.getLocal?_setLocal_ne (Ω : SymState) {x y : LocalId} (s : LocalSlot) (hne : x ≠ y) :
    (Ω.setLocal x s).getLocal? y = Ω.getLocal? y := by
  simp [SymState.getLocal?, SymState.setLocal, Std.ExtTreeMap.getElem?_insert, hne]

theorem SymState.getAnon?_setAnon_self (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) :
    (Ω.setAnon u v).getAnon? u = some v := by simp [SymState.getAnon?, SymState.setAnon]

theorem SymState.getAnon?_setAnon_ne (Ω : SymState) {u u' : LLBC.Unnamed} (v : SymVal) (hne : u ≠ u') :
    (Ω.setAnon u v).getAnon? u' = Ω.getAnon? u' := by
  simp [SymState.getAnon?, SymState.setAnon, Std.ExtTreeMap.getElem?_insert, hne]

theorem SymState.setLocal_eq_self {Ω : SymState} {x : LocalId} {s : LocalSlot}
    (h : Ω.getLocal? x = some s) : Ω.setLocal x s = Ω := by
  refine SymState.ext ?_ rfl rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  by_cases hkx : x = k
  · subst hkx; simpa [SymState.getLocal?, SymState.setLocal] using h.symm
  · simpa [SymState.getLocal?] using SymState.getLocal?_setLocal_ne Ω s hkx (y := k)

theorem SymState.setAnon_eq_self {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal}
    (h : Ω.getAnon? u = some v) : Ω.setAnon u v = Ω := by
  refine SymState.ext rfl ?_ rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  by_cases hku : u = k
  · subst hku; simpa [SymState.getAnon?, SymState.setAnon] using h.symm
  · simpa [SymState.getAnon?] using SymState.getAnon?_setAnon_ne Ω v hku (u' := k)

theorem SymState.setLocal_setLocal_self (Ω : SymState) (x : LocalId) (s₁ s₂ : LocalSlot) :
    (Ω.setLocal x s₁).setLocal x s₂ = Ω.setLocal x s₂ := by
  refine SymState.ext ?_ rfl rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  by_cases hxk : x = k
  · subst hxk; simp [SymState.setLocal]
  · have h1 := SymState.getLocal?_setLocal_ne (Ω.setLocal x s₁) s₂ hxk
    have h2 := SymState.getLocal?_setLocal_ne Ω s₁ hxk
    have h3 := SymState.getLocal?_setLocal_ne Ω s₂ hxk
    simpa [SymState.getLocal?] using h1.trans (h2.trans h3.symm)

theorem SymState.setAnon_setAnon_self (Ω : SymState) (u : LLBC.Unnamed) (v₁ v₂ : SymVal) :
    (Ω.setAnon u v₁).setAnon u v₂ = Ω.setAnon u v₂ := by
  refine SymState.ext rfl ?_ rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  by_cases huk : u = k
  · subst huk; simp [SymState.setAnon]
  · have h1 := SymState.getAnon?_setAnon_ne (Ω.setAnon u v₁) v₂ huk
    have h2 := SymState.getAnon?_setAnon_ne Ω v₁ huk
    have h3 := SymState.getAnon?_setAnon_ne Ω v₂ huk
    simpa [SymState.getAnon?] using h1.trans (h2.trans h3.symm)

end MapHelpers

/-! ## Section 2: 1-Hole Symbolic Value Contexts (`SymValCtx`) -/

/-- Single-inductive 1-hole zipper context over `SymVal`. -/
inductive SymValCtx where
  | hole
  | tuple     (pre : List SymVal) (inner : SymValCtx) (post : List SymVal)
  | variant   (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
              (pre : List SymVal) (inner : SymValCtx) (post : List SymVal)
  | array     (elemTy : SymTy) (pre : List SymVal) (inner : SymValCtx) (post : List SymVal)
  | slice     (elemTy : SymTy) (pre : List SymVal) (inner : SymValCtx) (post : List SymVal)
  | box       (inner : SymValCtx)
  | borrowMut (ℓ : LLBC.Loan) (inner : SymValCtx)
  | loanShr   (ℓ : LLBC.Loan) (inner : SymValCtx)
  deriving DecidableEq, Repr, Inhabited

instance : BEq SymValCtx := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq SymValCtx where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl

namespace SymValCtx

def plug : SymValCtx → SymVal → SymVal
  | .hole, v => v
  | .tuple pre C post, v => .tuple (pre ++ C.plug v :: post)
  | .variant tyId vid disc pre C post, v => .variant tyId vid disc (pre ++ C.plug v :: post)
  | .array elemTy pre C post, v => .array elemTy (pre ++ C.plug v :: post)
  | .slice elemTy pre C post, v => .slice elemTy (pre ++ C.plug v :: post)
  | .box C, v => .box (C.plug v)
  | .borrowMut ℓ C, v => .borrowMut ℓ (C.plug v)
  | .loanShr ℓ C, v => .loanShr ℓ (C.plug v)

def comp : SymValCtx → SymValCtx → SymValCtx
  | .hole, C₂ => C₂
  | .tuple pre C₁ post, C₂ => .tuple pre (C₁.comp C₂) post
  | .variant tyId vid disc pre C₁ post, C₂ => .variant tyId vid disc pre (C₁.comp C₂) post
  | .array elemTy pre C₁ post, C₂ => .array elemTy pre (C₁.comp C₂) post
  | .slice elemTy pre C₁ post, C₂ => .slice elemTy pre (C₁.comp C₂) post
  | .box C₁, C₂ => .box (C₁.comp C₂)
  | .borrowMut ℓ C₁, C₂ => .borrowMut ℓ (C₁.comp C₂)
  | .loanShr ℓ C₁, C₂ => .loanShr ℓ (C₁.comp C₂)

def extract? : SymValCtx → SymVal → Option SymVal
  | .hole, v => some v
  | .tuple pre C post, .tuple fs => (matchListAround? pre fs post).bind C.extract?
  | .variant tyId vid disc pre C post, .variant tyId' vid' disc' fs =>
    if tyId == tyId' && vid == vid' && disc == disc' then (matchListAround? pre fs post).bind C.extract? else none
  | .array elemTy pre C post, .array elemTy' es =>
    if elemTy == elemTy' then (matchListAround? pre es post).bind C.extract? else none
  | .slice elemTy pre C post, .slice elemTy' es =>
    if elemTy == elemTy' then (matchListAround? pre es post).bind C.extract? else none
  | .box C, .box inner => C.extract? inner
  | .borrowMut ℓ C, .borrowMut ℓ' inner => if ℓ == ℓ' then C.extract? inner else none
  | .loanShr ℓ C, .loanShr ℓ' snap => if ℓ == ℓ' then C.extract? snap else none
  | _, _ => none

def depth : SymValCtx → Nat
  | .hole => 0
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ | .box C | .borrowMut _ C | .loanShr _ C => C.depth + 1

def insideBorrowMut : SymValCtx → Bool
  | .hole => false | .borrowMut _ _ => true
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ | .box C | .loanShr _ C => C.insideBorrowMut

def insideLoanShr : SymValCtx → Bool
  | .hole => false | .loanShr _ _ => true
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ | .box C | .borrowMut _ C => C.insideLoanShr

def insideBox : SymValCtx → Bool
  | .hole => false | .box _ => true
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ | .borrowMut _ C | .loanShr _ C => C.insideBox

def isPureProj : SymValCtx → Bool
  | .hole => true
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ => C.isPureProj
  | .box _ | .borrowMut _ _ | .loanShr _ _ => false

def substLoan (ℓ_new ℓ_old : LLBC.Loan) : SymValCtx → SymValCtx
  | .hole => .hole
  | .tuple pre C post => .tuple (pre.map (SymVal.substLoan ℓ_new ℓ_old)) (C.substLoan ℓ_new ℓ_old) (post.map (SymVal.substLoan ℓ_new ℓ_old))
  | .variant t v d pre C post => .variant t v d (pre.map (SymVal.substLoan ℓ_new ℓ_old)) (C.substLoan ℓ_new ℓ_old) (post.map (SymVal.substLoan ℓ_new ℓ_old))
  | .array t pre C post => .array t (pre.map (SymVal.substLoan ℓ_new ℓ_old)) (C.substLoan ℓ_new ℓ_old) (post.map (SymVal.substLoan ℓ_new ℓ_old))
  | .slice t pre C post => .slice t (pre.map (SymVal.substLoan ℓ_new ℓ_old)) (C.substLoan ℓ_new ℓ_old) (post.map (SymVal.substLoan ℓ_new ℓ_old))
  | .box C => .box (C.substLoan ℓ_new ℓ_old)
  | .borrowMut ℓ C => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (C.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ C => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (C.substLoan ℓ_new ℓ_old)

def substSym (σ : SymId) (w : SymVal) : SymValCtx → SymValCtx
  | .hole => .hole
  | .tuple pre C post => .tuple (pre.map (SymVal.substSym σ w)) (C.substSym σ w) (post.map (SymVal.substSym σ w))
  | .variant t v d pre C post => .variant t v d (pre.map (SymVal.substSym σ w)) (C.substSym σ w) (post.map (SymVal.substSym σ w))
  | .array t pre C post => .array t (pre.map (SymVal.substSym σ w)) (C.substSym σ w) (post.map (SymVal.substSym σ w))
  | .slice t pre C post => .slice t (pre.map (SymVal.substSym σ w)) (C.substSym σ w) (post.map (SymVal.substSym σ w))
  | .box C => .box (C.substSym σ w)
  | .borrowMut ℓ C => .borrowMut ℓ (C.substSym σ w)
  | .loanShr ℓ C => .loanShr ℓ (C.substSym σ w)

def substSymB (σ_new σ_old : SymId) : SymValCtx → SymValCtx
  | .hole => .hole
  | .tuple pre C post => .tuple (pre.map (SymVal.substSymB σ_new σ_old)) (C.substSymB σ_new σ_old) (post.map (SymVal.substSymB σ_new σ_old))
  | .variant t v d pre C post => .variant t v d (pre.map (SymVal.substSymB σ_new σ_old)) (C.substSymB σ_new σ_old) (post.map (SymVal.substSymB σ_new σ_old))
  | .array t pre C post => .array t (pre.map (SymVal.substSymB σ_new σ_old)) (C.substSymB σ_new σ_old) (post.map (SymVal.substSymB σ_new σ_old))
  | .slice t pre C post => .slice t (pre.map (SymVal.substSymB σ_new σ_old)) (C.substSymB σ_new σ_old) (post.map (SymVal.substSymB σ_new σ_old))
  | .box C => .box (C.substSymB σ_new σ_old)
  | .borrowMut ℓ C => .borrowMut ℓ (C.substSymB σ_new σ_old)
  | .loanShr ℓ C => .loanShr ℓ (C.substSymB σ_new σ_old)

@[simp] theorem plug_hole (v : SymVal) : SymValCtx.hole.plug v = v := rfl
@[simp] theorem comp_hole_left (C : SymValCtx) : SymValCtx.hole.comp C = C := rfl
@[simp] theorem comp_hole_right (C : SymValCtx) : C.comp .hole = C := by induction C <;> simp [comp, *]
theorem comp_assoc (C₁ C₂ C₃ : SymValCtx) : (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ <;> simp [comp, *]
@[simp] theorem plug_comp (C₁ C₂ : SymValCtx) (v : SymVal) :
    (C₁.comp C₂).plug v = C₁.plug (C₂.plug v) := by induction C₁ <;> simp [comp, plug, *]

theorem plug_inj (C : SymValCtx) {v₁ v₂ : SymVal} (h : C.plug v₁ = C.plug v₂) : v₁ = v₂ := by
  induction C with
  | hole => exact h
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp only [plug, SymVal.tuple.injEq, SymVal.variant.injEq, SymVal.array.injEq, SymVal.slice.injEq, true_and] at h
    exact ih (append_cons_inj_of_length_eq rfl h).2.1
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [plug, SymVal.box.injEq, SymVal.borrowMut.injEq, SymVal.loanShr.injEq, true_and] at h; exact ih h

@[simp] theorem extract?_hole (v : SymVal) : SymValCtx.hole.extract? v = some v := rfl
@[simp] theorem extract?_plug (C : SymValCtx) (v : SymVal) : C.extract? (C.plug v) = some v := by
  induction C <;> simp [plug, extract?, *]

theorem extract?_eq_some_iff {C : SymValCtx} {root v : SymVal} :
    C.extract? root = some v ↔ root = C.plug v := by
  constructor
  · intro h
    induction C generalizing root with
    | hole => simp only [extract?_hole, Option.some.injEq] at h; subst h; rfl
    | tuple pre C post ih =>
      cases root <;> simp only [extract?] at h <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid, hm, hex⟩
      rw [matchListAround?_eq_some_iff] at hm; subst hm; rw [ih hex]; rfl
    | variant tyId vid disc pre C post ih =>
      cases root <;> simp only [extract?] at h <;> try contradiction
      split at h <;> try contradiction
      rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
      simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid, hm, hex⟩
      rw [matchListAround?_eq_some_iff] at hm; subst hm; rw [ih hex]; rfl
    | array elemTy pre C post ih =>
      cases root <;> simp only [extract?] at h <;> try contradiction
      split at h <;> try contradiction
      rename_i hcond; simp only [beq_iff_eq] at hcond; subst hcond
      simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid, hm, hex⟩
      rw [matchListAround?_eq_some_iff] at hm; subst hm; rw [ih hex]; rfl
    | slice elemTy pre C post ih =>
      cases root <;> simp only [extract?] at h <;> try contradiction
      split at h <;> try contradiction
      rename_i hcond; simp only [beq_iff_eq] at hcond; subst hcond
      simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid, hm, hex⟩
      rw [matchListAround?_eq_some_iff] at hm; subst hm; rw [ih hex]; rfl
    | box C ih => cases root with | box inner => simp only [extract?] at h; rw [ih h]; rfl | _ => simp [extract?] at h
    | borrowMut ℓ C ih =>
      cases root <;> simp only [extract?] at h <;> try contradiction
      split at h <;> try contradiction
      rename_i hcond; simp only [beq_iff_eq] at hcond; subst hcond; rw [ih h]; rfl
    | loanShr ℓ C ih =>
      cases root <;> simp only [extract?] at h <;> try contradiction
      split at h <;> try contradiction
      rename_i hcond; simp only [beq_iff_eq] at hcond; subst hcond; rw [ih h]; rfl
  · rintro rfl; exact extract?_plug C v

theorem extract?_comp (C₁ C₂ : SymValCtx) (root : SymVal) :
    (C₁.comp C₂).extract? root = (C₁.extract? root).bind C₂.extract? := by
  cases h : (C₁.comp C₂).extract? root with
  | some v => rw [extract?_eq_some_iff, plug_comp] at h; subst h; simp
  | none =>
    cases h₁ : C₁.extract? root with
    | none => rfl
    | some mid =>
      rw [extract?_eq_some_iff] at h₁; subst h₁
      cases h₂ : C₂.extract? mid with
      | none => exact h₂.symm
      | some v => rw [extract?_eq_some_iff] at h₂; subst h₂; rw [← plug_comp, extract?_plug] at h; cases h

@[simp] theorem insideBorrowMut_comp (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).insideBorrowMut = (C₁.insideBorrowMut || C₂.insideBorrowMut) := by induction C₁ <;> simp [comp, insideBorrowMut, *]
@[simp] theorem insideLoanShr_comp (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).insideLoanShr = (C₁.insideLoanShr || C₂.insideLoanShr) := by induction C₁ <;> simp [comp, insideLoanShr, *]
@[simp] theorem insideBox_comp (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).insideBox = (C₁.insideBox || C₂.insideBox) := by induction C₁ <;> simp [comp, insideBox, *]
@[simp] theorem isPureProj_comp (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).isPureProj = (C₁.isPureProj && C₂.isPureProj) := by induction C₁ <;> simp [comp, isPureProj, *]

theorem substLoan_plug (ℓ_new ℓ_old : LLBC.Loan) (C : SymValCtx) (v : SymVal) :
    (C.plug v).substLoan ℓ_new ℓ_old = (C.substLoan ℓ_new ℓ_old).plug (v.substLoan ℓ_new ℓ_old) := by
  induction C with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp [plug, substLoan, SymVal.substLoan, List.map_append, List.map_cons, ih]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [plug, substLoan, SymVal.substLoan, ih]

theorem substSym_plug (σ : SymId) (w : SymVal) (C : SymValCtx) (v : SymVal) :
    SymVal.substSym σ w (C.plug v) = (C.substSym σ w).plug (SymVal.substSym σ w v) := by
  induction C with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp [plug, substSym, SymVal.substSym, List.map_append, List.map_cons, ih]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [plug, substSym, SymVal.substSym, ih]

theorem substSymB_plug (σ_new σ_old : SymId) (C : SymValCtx) (v : SymVal) :
    (C.plug v).substSymB σ_new σ_old = (C.substSymB σ_new σ_old).plug (v.substSymB σ_new σ_old) := by
  induction C with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp [plug, substSymB, SymVal.substSymB, List.map_append, List.map_cons, ih]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [plug, substSymB, SymVal.substSymB, ih]

theorem hasOuterLoan_of_plug_pure {C : SymValCtx} {v : SymVal}
    (hp : C.isPureProj = true) (hv : v.hasOuterLoan = true) : (C.plug v).hasOuterLoan = true := by
  induction C with
  | hole => exact hv
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    simp only [isPureProj] at hp; simp only [plug, SymVal.hasOuterLoan, List.any_eq_true, List.mem_attach]
    exact ⟨⟨C.plug v, by simp⟩, trivial, ih hp⟩
  | box _ | borrowMut _ _ | loanShr _ _ => simp [isPureProj] at hp

end SymValCtx

/-! ## Section 3: State-Level Symbolic Holes (`SymHole`) & Read/Write Frame Algebra -/

/-- State-level 1-hole context pointing into either a live local (`Ω.locals`) or an anon (`Ω.anons`). -/
inductive SymHole where
  | localHole (x : LocalId) (C : SymValCtx)
  | anonHole  (u : LLBC.Unnamed) (C : SymValCtx)
  deriving DecidableEq, Repr, Inhabited

instance : BEq SymHole := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq SymHole where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl

namespace SymHole

def ctx : SymHole → SymValCtx | .localHole _ C | .anonHole _ C => C
def comp : SymHole → SymValCtx → SymHole
  | .localHole x C₁, C₂ => .localHole x (C₁.comp C₂) | .anonHole u C₁, C₂ => .anonHole u (C₁.comp C₂)
def isLocal : SymHole → Bool | .localHole _ _ => true | .anonHole _ _ => false
def isAnon : SymHole → Bool | .anonHole _ _ => true | .localHole _ _ => false
def localId? : SymHole → Option LocalId | .localHole x _ => some x | .anonHole _ _ => none
def anonId? : SymHole → Option LLBC.Unnamed | .anonHole u _ => some u | .localHole _ _ => none
def insideBorrowMut (h : SymHole) : Bool := h.ctx.insideBorrowMut
def insideLoanShr (h : SymHole) : Bool := h.ctx.insideLoanShr
def insideBox (h : SymHole) : Bool := h.ctx.insideBox
def isPureProj (h : SymHole) : Bool := h.ctx.isPureProj

def read? (Ω : SymState) : SymHole → Option SymVal
  | .localHole x C => match Ω.getLocal? x with | some (.live v) => C.extract? v | _ => none
  | .anonHole u C => match Ω.getAnon? u with | some v => C.extract? v | none => none

def write? (Ω : SymState) (h : SymHole) (w : SymVal) : Option SymState :=
  match h with
  | .localHole x C =>
    match Ω.getLocal? x with
    | some (.live v) => if (C.extract? v).isSome then some (Ω.setLocal x (.live (C.plug w))) else none
    | _ => none
  | .anonHole u C =>
    match Ω.getAnon? u with
    | some v => if (C.extract? v).isSome then some (Ω.setAnon u (C.plug w)) else none
    | none => none

@[simp] theorem ctx_comp (h : SymHole) (C : SymValCtx) : (h.comp C).ctx = h.ctx.comp C := by cases h <;> rfl
@[simp] theorem comp_hole (h : SymHole) : h.comp .hole = h := by cases h <;> simp [comp]
@[simp] theorem isLocal_comp (h : SymHole) (C : SymValCtx) : (h.comp C).isLocal = h.isLocal := by cases h <;> rfl
theorem comp_assoc (h : SymHole) (C₁ C₂ : SymValCtx) :
    (h.comp C₁).comp C₂ = h.comp (C₁.comp C₂) := by cases h <;> simp [comp, SymValCtx.comp_assoc]

theorem read?_comp (Ω : SymState) (h : SymHole) (C₂ : SymValCtx) :
    (h.comp C₂).read? Ω = (h.read? Ω).bind C₂.extract? := by
  cases h with
  | localHole x C₁ =>
    simp only [comp, read?]
    cases Ω.getLocal? x with | none => rfl | some s => cases s with | dead _ => rfl | live v => exact SymValCtx.extract?_comp C₁ C₂ v
  | anonHole u C₁ =>
    simp only [comp, read?]; cases Ω.getAnon? u with | none => rfl | some v => exact SymValCtx.extract?_comp C₁ C₂ v

theorem write?_comp {Ω Ω' : SymState} {h : SymHole} {C₂ : SymValCtx} {mid w : SymVal}
    (hread : h.read? Ω = some mid) (hex : (C₂.extract? mid).isSome = true)
    (hwrite : h.write? Ω (C₂.plug w) = some Ω') : (h.comp C₂).write? Ω w = some Ω' := by
  cases h with
  | localHole x C₁ =>
    simp only [read?] at hread
    cases hg : Ω.getLocal? x <;> simp only [hg] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    rename_i v; simp only [write?, hg] at hwrite
    have hex1 : (C₁.extract? v).isSome = true := by simp [hread]
    simp only [hex1, ↓reduceIte, Option.some.injEq] at hwrite
    simp only [comp, write?, hg, SymValCtx.extract?_comp, hread, Option.bind_some, hex, ↓reduceIte, SymValCtx.plug_comp, hwrite]
  | anonHole u C₁ =>
    simp only [read?] at hread
    cases hg : Ω.getAnon? u <;> simp only [hg] at hread <;> try contradiction
    rename_i v; simp only [write?, hg] at hwrite
    have hex1 : (C₁.extract? v).isSome = true := by simp [hread]
    simp only [hex1, ↓reduceIte, Option.some.injEq] at hwrite
    simp only [comp, write?, hg, SymValCtx.extract?_comp, hread, Option.bind_some, hex, ↓reduceIte, SymValCtx.plug_comp, hwrite]

theorem write?_isSome_of_read? {Ω : SymState} {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) (w : SymVal) : ∃ Ω', h.write? Ω w = some Ω' := by
  cases h with
  | localHole x C =>
    simp only [read?] at hread
    cases hg : Ω.getLocal? x <;> simp only [hg] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    exact ⟨Ω.setLocal x (.live (C.plug w)), by simp_all [write?]⟩
  | anonHole u C =>
    simp only [read?] at hread
    cases hg : Ω.getAnon? u <;> simp only [hg] at hread <;> try contradiction
    exact ⟨Ω.setAnon u (C.plug w), by simp_all [write?]⟩

theorem read?_isSome_of_write? {Ω Ω' : SymState} {h : SymHole} {w : SymVal}
    (hwrite : h.write? Ω w = some Ω') : ∃ v, h.read? Ω = some v := by
  cases h with
  | localHole x C =>
    simp only [write?] at hwrite
    cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
    rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
    split at hwrite <;> try contradiction
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ‹_›; exact ⟨v, by simp [read?, hg, hv]⟩
  | anonHole u C =>
    simp only [write?] at hwrite
    cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
    split at hwrite <;> try contradiction
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ‹_›; exact ⟨v, by simp [read?, hg, hv]⟩

theorem read?_write?_same {Ω Ω' : SymState} {h : SymHole} {w : SymVal}
    (hwrite : h.write? Ω w = some Ω') : h.read? Ω' = some w := by
  cases h with
  | localHole x C =>
    simp only [write?] at hwrite
    cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
    rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
    split at hwrite <;> try contradiction
    injection hwrite with h'; subst h'; simp [read?, SymState.getLocal?_setLocal_self]
  | anonHole u C =>
    simp only [write?] at hwrite
    cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
    split at hwrite <;> try contradiction
    injection hwrite with h'; subst h'; simp [read?, SymState.getAnon?_setAnon_self]

theorem read?_write?_ne_local {Ω Ω' : SymState} {x y : LocalId} {C₁ C₂ : SymValCtx} {w : SymVal}
    (hne : x ≠ y) (hwrite : (SymHole.localHole x C₁).write? Ω w = some Ω') :
    (SymHole.localHole y C₂).read? Ω' = (SymHole.localHole y C₂).read? Ω := by
  simp only [write?] at hwrite
  cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
  rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
  split at hwrite <;> try contradiction
  injection hwrite with h'; subst h'; simp [read?, SymState.getLocal?_setLocal_ne Ω _ hne]

theorem read?_write?_anon_of_local {Ω Ω' : SymState} {x : LocalId} {u : LLBC.Unnamed}
    {C₁ C₂ : SymValCtx} {w : SymVal} (hwrite : (SymHole.localHole x C₁).write? Ω w = some Ω') :
    (SymHole.anonHole u C₂).read? Ω' = (SymHole.anonHole u C₂).read? Ω := by
  simp only [write?] at hwrite
  cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
  rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
  split at hwrite
  · injection hwrite with h'; subst h'; rfl
  · cases hwrite

theorem read?_write?_ne_anon {Ω Ω' : SymState} {u u' : LLBC.Unnamed} {C₁ C₂ : SymValCtx} {w : SymVal}
    (hne : u ≠ u') (hwrite : (SymHole.anonHole u C₁).write? Ω w = some Ω') :
    (SymHole.anonHole u' C₂).read? Ω' = (SymHole.anonHole u' C₂).read? Ω := by
  simp only [write?] at hwrite
  cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
  split at hwrite <;> try contradiction
  injection hwrite with h'; subst h'; simp [read?, SymState.getAnon?_setAnon_ne Ω _ hne]

theorem read?_write?_local_of_anon {Ω Ω' : SymState} {u : LLBC.Unnamed} {x : LocalId}
    {C₁ C₂ : SymValCtx} {w : SymVal} (hwrite : (SymHole.anonHole u C₁).write? Ω w = some Ω') :
    (SymHole.localHole x C₂).read? Ω' = (SymHole.localHole x C₂).read? Ω := by
  simp only [write?] at hwrite
  cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
  split at hwrite
  · injection hwrite with h'; subst h'; rfl
  · cases hwrite

theorem write?_read?_self {Ω : SymState} {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) : h.write? Ω v = some Ω := by
  cases h with
  | localHole x C =>
    simp only [read?] at hread
    cases hg : Ω.getLocal? x <;> simp only [hg] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [write?, hg, SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq]
    exact SymState.setLocal_eq_self hg
  | anonHole u C =>
    simp only [read?] at hread
    cases hg : Ω.getAnon? u <;> simp only [hg] at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [write?, hg, SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq]
    exact SymState.setAnon_eq_self hg

theorem write?_write?_same {Ω Ω₁ : SymState} {h : SymHole} {w₁ w₂ : SymVal}
    (hwrite : h.write? Ω w₁ = some Ω₁) : h.write? Ω₁ w₂ = h.write? Ω w₂ := by
  cases h with
  | localHole x C =>
    simp only [write?] at hwrite ⊢
    cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
    rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
    split at hwrite
    · injection hwrite with h'; subst h'
      simp [SymState.getLocal?_setLocal_self, SymState.setLocal_setLocal_self, ‹_›]
    · cases hwrite
  | anonHole u C =>
    simp only [write?] at hwrite ⊢
    cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
    split at hwrite
    · injection hwrite with h'; subst h'
      simp [SymState.getAnon?_setAnon_self, SymState.setAnon_setAnon_self, ‹_›]
    · cases hwrite

theorem write?_abs_eq {Ω Ω' : SymState} {h : SymHole} {w : SymVal} (hwrite : h.write? Ω w = some Ω') : Ω'.abs = Ω.abs := by
  cases h with
  | localHole x C =>
    simp only [write?] at hwrite
    cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
    rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
    split at hwrite
    · injection hwrite with h'; subst h'; rfl
    · cases hwrite
  | anonHole u C =>
    simp only [write?] at hwrite
    cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
    split at hwrite
    · injection hwrite with h'; subst h'; rfl
    · cases hwrite

theorem write?_staticLoans_eq {Ω Ω' : SymState} {h : SymHole} {w : SymVal} (hwrite : h.write? Ω w = some Ω') : Ω'.staticLoans = Ω.staticLoans := by
  cases h with
  | localHole x C =>
    simp only [write?] at hwrite
    cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
    rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
    split at hwrite
    · injection hwrite with h'; subst h'; rfl
    · cases hwrite
  | anonHole u C =>
    simp only [write?] at hwrite
    cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
    split at hwrite
    · injection hwrite with h'; subst h'; rfl
    · cases hwrite

end SymHole

/-! ## Section 4: Charon `0.1.340` Place Resolution (`ResolvePlace`, `ResolvePlaceRead`, `PlaceDerefPrefixInit`) -/

section PlaceResolution

/-- Pure in-place projection step (`.field`, `.index`) over a `SymVal`. -/
def stepProjPure? (v : SymVal) (elem : SymProjElem) : Option SymValCtx :=
  match elem, v with
  | .field none fid, .tuple fs => (splitListAt? fs fid).map fun (pre, _, post) => .tuple pre .hole post
  | .field (some vid) fid, .variant tyId vid' disc fs =>
    if vid == vid' then (splitListAt? fs fid).map fun (pre, _, post) => .variant tyId vid' disc pre .hole post else none
  | .index idx? fromEnd, .array elemTy es =>
    (resolveIndex? idx? fromEnd es.length).bind fun i =>
      (splitListAt? es i).map fun (pre, _, post) => .array elemTy pre .hole post
  | .index idx? fromEnd, .slice elemTy es =>
    (resolveIndex? idx? fromEnd es.length).bind fun i =>
      (splitListAt? es i).map fun (pre, _, post) => .slice elemTy pre .hole post
  | _, _ => none

/-! ### 4.1 Mutable / Owned Place Resolution (`ResolvePlace` / `resolvePlace?`) -/

/-- Mutable/owned place-to-hole resolution over `SymState` and `SymPlace` (Charon `0.1.340`). -/
inductive ResolvePlace (Ω : SymState) : SymPlace → SymHole → Prop where
  | loc {x : LocalId} {v : SymVal} (hlook : Ω.getLocal? x = some (.live v)) :
      ResolvePlace Ω (.ofLocal x) (.localHole x .hole)
  | fieldTuple {p : SymPlace} {h : SymHole} {fid : FieldId} {pre post : List SymVal} {f : SymVal}
      (hp : ResolvePlace Ω p h) (hread : h.read? Ω = some (.tuple (pre ++ f :: post))) (hfid : pre.length = fid) :
      ResolvePlace Ω (p.push (.field none fid)) (h.comp (.tuple pre .hole post))
  | fieldVariant {p : SymPlace} {h : SymHole} {tyId : TypeDeclId} {vid : VariantId}
      {disc : Int} {fid : FieldId} {pre post : List SymVal} {f : SymVal}
      (hp : ResolvePlace Ω p h) (hread : h.read? Ω = some (.variant tyId vid disc (pre ++ f :: post)))
      (hfid : pre.length = fid) :
      ResolvePlace Ω (p.push (.field (some vid) fid)) (h.comp (.variant tyId vid disc pre .hole post))
  | indexArray {p : SymPlace} {h : SymHole} {elemTy : SymTy} {idx : Nat} {fromEnd : Bool}
      {pre post : List SymVal} {e : SymVal}
      (hp : ResolvePlace Ω p h) (hread : h.read? Ω = some (.array elemTy (pre ++ e :: post)))
      (hidx : resolveIndex? (some idx) fromEnd (pre.length + 1 + post.length) = some pre.length) :
      ResolvePlace Ω (p.push (.index (some idx) fromEnd)) (h.comp (.array elemTy pre .hole post))
  | indexSlice {p : SymPlace} {h : SymHole} {elemTy : SymTy} {idx : Nat} {fromEnd : Bool}
      {pre post : List SymVal} {e : SymVal}
      (hp : ResolvePlace Ω p h) (hread : h.read? Ω = some (.slice elemTy (pre ++ e :: post)))
      (hidx : resolveIndex? (some idx) fromEnd (pre.length + 1 + post.length) = some pre.length) :
      ResolvePlace Ω (p.push (.index (some idx) fromEnd)) (h.comp (.slice elemTy pre .hole post))
  | derefMut {p : SymPlace} {h : SymHole} {ℓ : LLBC.Loan} {inner : SymVal}
      (hp : ResolvePlace Ω p h) (hread : h.read? Ω = some (.borrowMut ℓ inner)) :
      ResolvePlace Ω (p.push .deref) (h.comp (.borrowMut ℓ .hole))
  | derefBox {p : SymPlace} {h : SymHole} {inner : SymVal}
      (hp : ResolvePlace Ω p h) (hread : h.read? Ω = some (.box inner)) :
      ResolvePlace Ω (p.push .deref) (h.comp (.box .hole))
  | derefBoxPtr {p boxPlace : SymPlace} {h h_box : SymHole} {innerTy : SymTy} {inner : SymVal}
      (hp : ResolvePlace Ω p h) (hread : h.read? Ω = some (.boxDerefPtr boxPlace innerTy))
      (hbox : ResolvePlace Ω boxPlace h_box) (hreadBox : h_box.read? Ω = some (.box inner)) :
      ResolvePlace Ω (p.push .deref) (h_box.comp (.box .hole))

theorem ResolvePlace.read?_isSome {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : ∃ v, h.read? Ω = some v := by
  cases hres with
  | @loc _ v hlook => exact ⟨v, by simp [SymHole.read?, hlook]⟩
  | @fieldTuple _ _ _ _ _ f _ hread _ =>
    exact ⟨f, by rw [SymHole.read?_comp, hread]; simp [SymValCtx.extract?]⟩
  | @fieldVariant _ _ _ _ _ _ _ _ f _ hread _ =>
    exact ⟨f, by rw [SymHole.read?_comp, hread]; simp [SymValCtx.extract?]⟩
  | @indexArray _ _ _ _ _ _ _ e _ hread _ =>
    exact ⟨e, by rw [SymHole.read?_comp, hread]; simp [SymValCtx.extract?]⟩
  | @indexSlice _ _ _ _ _ _ _ e _ hread _ =>
    exact ⟨e, by rw [SymHole.read?_comp, hread]; simp [SymValCtx.extract?]⟩
  | @derefMut _ _ _ inner _ hread =>
    exact ⟨inner, by rw [SymHole.read?_comp, hread]; simp [SymValCtx.extract?]⟩
  | @derefBox _ _ inner _ hread =>
    exact ⟨inner, by rw [SymHole.read?_comp, hread]; simp [SymValCtx.extract?]⟩
  | @derefBoxPtr _ _ _ _ _ inner _ _ _ hreadBox =>
    exact ⟨inner, by rw [SymHole.read?_comp, hreadBox]; simp [SymValCtx.extract?]⟩

theorem ResolvePlace.isLocal {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : h.isLocal = true := by
  induction hres with
  | loc _ => rfl
  | fieldTuple _ _ _ ih | fieldVariant _ _ _ ih | indexArray _ _ _ ih
  | indexSlice _ _ _ ih | derefMut _ _ ih | derefBox _ _ ih => simp [ih]
  | derefBoxPtr _ _ _ _ _ ihBox => simp [ihBox]

private theorem stepProjPure?_sound_place {Ω : SymState} {p : SymPlace} {h : SymHole}
    {v : SymVal} {elem : SymProjElem} {C : SymValCtx}
    (hp : ResolvePlace Ω p h) (hr : h.read? Ω = some v) (hs : stepProjPure? v elem = some C) :
    ResolvePlace Ω (p.push elem) (h.comp C) := by
  cases elem <;> cases v <;> simp only [stepProjPure?] at hs <;> try contradiction
  · rename_i variant? fid fs; cases variant? <;> simp only at hs
    · simp only [Option.map_eq_some_iff, Prod.exists] at hs; rcases hs with ⟨pre, f, post, hsp, rfl⟩
      obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp; exact ResolvePlace.fieldTuple hp hr rfl
    · contradiction
  · rename_i variant? fid tyId vid' disc fs; cases variant? <;> simp only at hs
    · contradiction
    · rename_i vid; by_cases hvid : vid = vid'
      · subst hvid; simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.exists] at hs
        rcases hs with ⟨pre, f, post, hsp, rfl⟩
        obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp; exact ResolvePlace.fieldVariant hp hr rfl
      · have hb : (vid == vid') = false := beq_false_of_ne hvid; simp [hb] at hs
  · rename_i idx? fromEnd elemTy es
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at hs
    rcases hs with ⟨i, hix, pre, e, post, hsp, rfl⟩
    obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp
    cases idx? with
    | none => simp [resolveIndex?] at hix
    | some idx =>
      simp only [List.length_append, List.length_cons] at hix
      exact ResolvePlace.indexArray hp hr (by simpa [Nat.add_assoc, Nat.add_comm 1 post.length] using hix)
  · rename_i idx? fromEnd elemTy es
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at hs
    rcases hs with ⟨i, hix, pre, e, post, hsp, rfl⟩
    obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp
    cases idx? with
    | none => simp [resolveIndex?] at hix
    | some idx =>
      simp only [List.length_append, List.length_cons] at hix
      exact ResolvePlace.indexSlice hp hr (by simpa [Nat.add_assoc, Nat.add_comm 1 post.length] using hix)

/-- Computable mutable/owned place resolution, using `fuel` to bound chained `boxDerefPtr` hops. -/
def resolvePlace? (Ω : SymState) (p : SymPlace) (fuel : Nat := 16) : Option SymHole :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let rec goProj (h : SymHole) : List SymProjElem → Option SymHole
      | [] => some h
      | elem :: rest =>
        match h.read? Ω with
        | none => none
        | some v =>
          match elem, v with
          | .deref, .borrowMut ℓ _ => goProj (h.comp (.borrowMut ℓ .hole)) rest
          | .deref, .box _ => goProj (h.comp (.box .hole)) rest
          | .deref, .boxDerefPtr boxPlace _ =>
            match resolvePlace? Ω boxPlace fuel' with
            | some h_box => match h_box.read? Ω with | some (.box _) => goProj (h_box.comp (.box .hole)) rest | _ => none
            | none => none
          | _, _ => match stepProjPure? v elem with | some C => goProj (h.comp C) rest | none => none
    match p.root with
    | .loc x => match Ω.getLocal? x with | some (.live _) => goProj (.localHole x .hole) p.proj | _ => none
    | .global _ => none

private theorem resolvePlace?_goProj_sound (Ω : SymState) (fuel' : Nat)
    (ihFuel : ∀ (bp : SymPlace) (hb : SymHole), resolvePlace? Ω bp fuel' = some hb → ResolvePlace Ω bp hb) :
    ∀ (elems : List SymProjElem) (pPrefix : SymPlace) (h h' : SymHole),
      ResolvePlace Ω pPrefix h → resolvePlace?.goProj Ω fuel' h elems = some h' →
      ResolvePlace Ω { pPrefix with proj := pPrefix.proj ++ elems } h' := by
  intro elems
  induction elems with
  | nil => intro pPrefix h h' hp hgo; simp only [resolvePlace?.goProj, Option.some.injEq] at hgo; subst hgo; simpa using hp
  | cons elem rest ih =>
    intro pPrefix h h' hp hgo
    have hpush : { pPrefix with proj := pPrefix.proj ++ elem :: rest } =
        { pPrefix.push elem with proj := (pPrefix.push elem).proj ++ rest } := by simp [SymPlace.push]
    rw [hpush]; simp only [resolvePlace?.goProj] at hgo
    cases hr : h.read? Ω with
    | none => simp [hr] at hgo
    | some v =>
      simp only [hr] at hgo
      cases elem with
      | deref =>
        cases v with
        | borrowMut ℓ inner => exact ih _ _ h' (ResolvePlace.derefMut hp hr) hgo
        | box inner => exact ih _ _ h' (ResolvePlace.derefBox hp hr) hgo
        | boxDerefPtr boxPlace innerTy =>
          simp only at hgo
          cases hbox : resolvePlace? Ω boxPlace fuel' with
          | none => simp [hbox] at hgo
          | some h_box =>
            simp only [hbox] at hgo
            cases hrb : h_box.read? Ω with
            | none => simp [hrb] at hgo
            | some vb =>
              cases vb <;> simp only [hrb] at hgo <;> try contradiction
              exact ih _ _ h' (ResolvePlace.derefBoxPtr hp hr (ihFuel boxPlace h_box hbox) hrb) hgo
        | _ => cases hgo
      | field variant? fid =>
        simp only at hgo
        cases hst : stepProjPure? v (.field variant? fid) <;> simp only [hst] at hgo <;> try contradiction
        exact ih _ _ h' (stepProjPure?_sound_place hp hr hst) hgo
      | index idx? fromEnd =>
        simp only at hgo
        cases hst : stepProjPure? v (.index idx? fromEnd) <;> simp only [hst] at hgo <;> try contradiction
        exact ih _ _ h' (stepProjPure?_sound_place hp hr hst) hgo
      | subslice _ _ _ | ptrMetadata => simp only [stepProjPure?] at hgo; cases hgo

theorem resolvePlace?_sound {Ω : SymState} {p : SymPlace} {fuel : Nat} {h : SymHole}
    (hres : resolvePlace? Ω p fuel = some h) : ResolvePlace Ω p h := by
  induction fuel generalizing p h with
  | zero => simp [resolvePlace?] at hres
  | succ fuel' ih =>
    rcases p with ⟨root, proj⟩
    cases root with
    | global _ => simp [resolvePlace?] at hres
    | loc x =>
      simp only [resolvePlace?] at hres
      cases hg : Ω.getLocal? x <;> simp only [hg] at hres <;> try contradiction
      rename_i slot; cases slot <;> simp only at hres <;> try contradiction
      have hgo := resolvePlace?_goProj_sound Ω fuel' (fun bp hb => ih) proj (.ofLocal x)
        (.localHole x .hole) h (ResolvePlace.loc hg) hres
      simpa [SymPlace.ofLocal] using hgo

/-! ### 4.2 Shared / Read-Only Place Resolution (`SymReadTarget`, `ResolvePlaceRead`, `resolvePlaceRead?`) -/

def AbsProjEntry.val? : AbsProjEntry → Option SymVal
  | .borrowMut ℓ v => some (.borrowMut ℓ v)
  | .loanShr ℓ snap => some (.loanShr ℓ snap)
  | _ => none

/-- Target of shared/read-only place resolution (`ResolvePlaceRead`). -/
inductive SymReadTarget where
  | symHole    (h : SymHole)
  | absHole    (aid : AbsId) (entryIdx : Nat) (C : SymValCtx)
  | staticLoan (ℓ : LLBC.Loan) (ty : SymTy) (proj : List SymProjElem)
  | global     (gid : GlobalDeclId) (proj : List SymProjElem)
  deriving DecidableEq, Repr

namespace SymReadTarget

def isHoleTarget : SymReadTarget → Bool
  | .symHole _ | .absHole _ _ _ => true | .staticLoan _ _ _ | .global _ _ => false

def read? (Ω : SymState) : SymReadTarget → Option SymVal
  | .symHole h => h.read? Ω
  | .absHole aid entryIdx C =>
    match Ω.findAbs? aid with
    | some A => match A.entries[entryIdx]? with | some e => (e.val?).bind C.extract? | none => none
    | none => none
  | .staticLoan _ _ _ | .global _ _ => none

def compCtx : SymReadTarget → SymValCtx → SymReadTarget
  | .symHole h, C => .symHole (h.comp C)
  | .absHole aid idx C₀, C => .absHole aid idx (C₀.comp C)
  | t@(.staticLoan _ _ _), _ | t@(.global _ _), _ => t

theorem read?_compCtx {Ω : SymState} {t : SymReadTarget} {C : SymValCtx} (ht : t.isHoleTarget = true) :
    (t.compCtx C).read? Ω = (t.read? Ω).bind C.extract? := by
  cases t with
  | symHole h => exact SymHole.read?_comp Ω h C
  | absHole aid idx C₀ =>
    simp only [compCtx, read?]
    cases hfa : Ω.findAbs? aid with
    | none => simp
    | some A =>
      simp only; cases he : A.entries[idx]? with
      | none => simp
      | some e => simp only; cases hv : e.val? with | none => simp | some v => exact SymValCtx.extract?_comp C₀ C v
  | staticLoan _ _ _ | global _ _ => simp [isHoleTarget] at ht

end SymReadTarget

/-- Locating a matching `.loanShr ℓ snap` (or `'static` loan) in `Ω`. -/
def FindLoanShr (Ω : SymState) (ℓ : LLBC.Loan) (t : SymReadTarget) : Prop :=
  (t.isHoleTarget = true ∧ ∃ snap, t.read? Ω = some (.loanShr ℓ snap)) ∨
  (∃ staticTy, Ω.getStaticLoan? ℓ = some staticTy ∧ t = .staticLoan ℓ staticTy [])

mutual
  def findLoanShrInVal? (ℓ : LLBC.Loan) : SymVal → Option SymValCtx
    | .loanShr ℓ' snap => if ℓ' == ℓ then some .hole else (findLoanShrInVal? ℓ snap).map (.loanShr ℓ')
    | .borrowMut ℓ' inner => (findLoanShrInVal? ℓ inner).map (.borrowMut ℓ')
    | .box inner => (findLoanShrInVal? ℓ inner).map .box
    | .tuple fs => (findLoanShrInList? ℓ fs).map fun (pre, C, post) => .tuple pre C post
    | .variant tyId vid disc fs => (findLoanShrInList? ℓ fs).map fun (pre, C, post) => .variant tyId vid disc pre C post
    | .array elemTy es => (findLoanShrInList? ℓ es).map fun (pre, C, post) => .array elemTy pre C post
    | .slice elemTy es => (findLoanShrInList? ℓ es).map fun (pre, C, post) => .slice elemTy pre C post
    | _ => none
  termination_by v => sizeOf v

  def findLoanShrInList? (ℓ : LLBC.Loan) : List SymVal → Option (List SymVal × SymValCtx × List SymVal)
    | [] => none
    | x :: xs =>
      match findLoanShrInVal? ℓ x with
      | some C => some ([], C, xs)
      | none => (findLoanShrInList? ℓ xs).map fun (pre, C, post) => (x :: pre, C, post)
  termination_by xs => sizeOf xs
end

mutual
  theorem findLoanShrInVal?_sound (ℓ : LLBC.Loan) (v : SymVal) (C : SymValCtx)
      (h : findLoanShrInVal? ℓ v = some C) : ∃ snap, C.extract? v = some (.loanShr ℓ snap) := by
    cases v with
    | loanShr ℓ' snap =>
      simp only [findLoanShrInVal?] at h
      by_cases heq : ℓ' = ℓ
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨snap, rfl⟩
      · have hb : (ℓ' == ℓ) = false := beq_false_of_ne heq
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨C', h', rfl⟩; obtain ⟨s, hs⟩ := findLoanShrInVal?_sound ℓ snap C' h'
        exact ⟨s, by simp [SymValCtx.extract?, hs]⟩
    | borrowMut ℓ' inner | box inner =>
      simp only [findLoanShrInVal?, Option.map_eq_some_iff] at h; rcases h with ⟨C', h', rfl⟩
      obtain ⟨s, hs⟩ := findLoanShrInVal?_sound ℓ inner C' h'; exact ⟨s, by simp [SymValCtx.extract?, hs]⟩
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      simp only [findLoanShrInVal?, Option.map_eq_some_iff] at h; rcases h with ⟨⟨pre, C', post⟩, h', rfl⟩
      obtain ⟨mid, snap, rfl, hmid⟩ := findLoanShrInList?_sound ℓ fs pre C' post h'
      exact ⟨snap, by simp [SymValCtx.extract?, hmid]⟩
    | _ => simp [findLoanShrInVal?] at h
  termination_by sizeOf v

  theorem findLoanShrInList?_sound (ℓ : LLBC.Loan) (xs : List SymVal)
      (pre : List SymVal) (C : SymValCtx) (post : List SymVal)
      (h : findLoanShrInList? ℓ xs = some (pre, C, post)) :
      ∃ mid snap, xs = pre ++ mid :: post ∧ C.extract? mid = some (.loanShr ℓ snap) := by
    cases xs with
    | nil => simp [findLoanShrInList?] at h
    | cons x rest =>
      simp only [findLoanShrInList?] at h
      cases hx : findLoanShrInVal? ℓ x with
      | some Cx =>
        simp only [hx, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨snap, hs⟩ := findLoanShrInVal?_sound ℓ x Cx hx; exact ⟨x, snap, rfl, hs⟩
      | none =>
        simp only [hx, Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨pre', C', post', hrest, hmk⟩; cases hmk
        obtain ⟨mid, snap, heq, hmid⟩ := findLoanShrInList?_sound ℓ rest pre' C post hrest
        subst heq; exact ⟨mid, snap, rfl, hmid⟩
  termination_by sizeOf xs
end

private def findLoanShrEntries? (ℓ : LLBC.Loan) (idx : Nat) : List AbsProjEntry → Option (Nat × SymValCtx)
  | [] => none
  | e :: rest => match e.val?.bind (findLoanShrInVal? ℓ) with | some C => some (idx, C) | none => findLoanShrEntries? ℓ (idx + 1) rest

private theorem findLoanShrEntries?_sound {ℓ : LLBC.Loan} {idx : Nat} {es : List AbsProjEntry}
    {resIdx : Nat} {C : SymValCtx} (h : findLoanShrEntries? ℓ idx es = some (resIdx, C)) :
    idx ≤ resIdx ∧ ∃ e v snap, es[resIdx - idx]? = some e ∧ e.val? = some v ∧ C.extract? v = some (.loanShr ℓ snap) := by
  induction es generalizing idx with
  | nil => simp [findLoanShrEntries?] at h
  | cons e rest ih =>
    simp only [findLoanShrEntries?] at h
    cases hv : e.val? with
    | none =>
      simp only [hv, Option.bind_none] at h; obtain ⟨hle, e', v', snap, hget, hv', hex⟩ := ih h
      have hsub : resIdx - idx = (resIdx - (idx + 1)) + 1 := by omega
      exact ⟨by omega, e', v', snap, by rw [hsub]; simpa using hget, hv', hex⟩
    | some v =>
      simp only [hv, Option.bind_some] at h
      cases hc : findLoanShrInVal? ℓ v with
      | some C₀ =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ v C₀ hc
        exact ⟨Nat.le_refl _, e, v, snap, by simp, hv, hex⟩
      | none =>
        simp only [hc] at h; obtain ⟨hle, e', v', snap, hget, hv', hex⟩ := ih h
        have hsub : resIdx - idx = (resIdx - (idx + 1)) + 1 := by omega
        exact ⟨by omega, e', v', snap, by rw [hsub]; simpa using hget, hv', hex⟩

/-- Locate a matching `.loanShr ℓ snap` across `locals`, `anons`, `abs`, or `staticLoans`. -/
def findLoanShr? (Ω : SymState) (ℓ : LLBC.Loan) : Option SymReadTarget :=
  match Ω.locals.toList.findSome? fun (x, _) =>
    match Ω.getLocal? x with
    | some (.live v') => (findLoanShrInVal? ℓ v').map fun C => SymReadTarget.symHole (.localHole x C)
    | _ => none with
  | some t => some t
  | none =>
    match Ω.anons.toList.findSome? fun (u, _) =>
      match Ω.getAnon? u with
      | some v' => (findLoanShrInVal? ℓ v').map fun C => SymReadTarget.symHole (.anonHole u C)
      | none => none with
    | some t => some t
    | none =>
      match Ω.abs.findSome? fun A =>
        match Ω.findAbs? A.id with
        | some A' => (findLoanShrEntries? ℓ 0 A'.entries).map fun (idx, C) => .absHole A.id idx C
        | none => none with
      | some t => some t
      | none => (Ω.getStaticLoan? ℓ).map fun staticTy => .staticLoan ℓ staticTy []

private theorem findSome?_eq_some_mem {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => simp only [fx, Option.some.injEq] at h; subst h; exact ⟨x, .head _, fx⟩
    | none => simp only [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

theorem findLoanShr?_sound {Ω : SymState} {ℓ : LLBC.Loan} {t : SymReadTarget}
    (h : findLoanShr? Ω ℓ = some t) : FindLoanShr Ω ℓ t := by
  unfold findLoanShr? at h
  split at h
  · rename_i t₁ hloc; injection h with h'; subst h'
    obtain ⟨⟨x, _⟩, _, hfx⟩ := findSome?_eq_some_mem hloc
    cases hg : Ω.getLocal? x <;> simp only [hg] at hfx <;> try contradiction
    rename_i slot; cases slot <;> simp only at hfx <;> try contradiction
    simp only [Option.map_eq_some_iff] at hfx; rcases hfx with ⟨C, hC, rfl⟩
    obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ _ C hC
    exact Or.inl ⟨rfl, snap, by simp [SymReadTarget.read?, SymHole.read?, hg, hex]⟩
  · split at h
    · rename_i t₂ han; injection h with h'; subst h'
      obtain ⟨⟨u, _⟩, _, hfu⟩ := findSome?_eq_some_mem han
      cases hg : Ω.getAnon? u <;> simp only [hg] at hfu <;> try contradiction
      simp only [Option.map_eq_some_iff] at hfu; rcases hfu with ⟨C, hC, rfl⟩
      obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ _ C hC
      exact Or.inl ⟨rfl, snap, by simp [SymReadTarget.read?, SymHole.read?, hg, hex]⟩
    · split at h
      · rename_i t₃ hab; injection h with h'; subst h'
        obtain ⟨A, _, hfA⟩ := findSome?_eq_some_mem hab
        cases hfa : Ω.findAbs? A.id <;> simp only [hfa] at hfA <;> try contradiction
        simp only [Option.map_eq_some_iff] at hfA; rcases hfA with ⟨⟨idx, C⟩, hent, rfl⟩
        obtain ⟨_, e, v, snap, hget, hval, hex⟩ := findLoanShrEntries?_sound hent
        simp only [Nat.sub_zero] at hget
        exact Or.inl ⟨rfl, snap, by simp [SymReadTarget.read?, hfa, hget, hval, hex]⟩
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨staticTy, hstat, rfl⟩
        exact Or.inr ⟨staticTy, hstat, rfl⟩

mutual
  /-- Shared/read-only place resolution (`Ω ⊢_r p ⇒ t`). -/
  inductive ResolvePlaceRead (Ω : SymState) : SymPlace → SymReadTarget → Prop where
    | loc {x : LocalId} {v : SymVal} (hlook : Ω.getLocal? x = some (.live v)) :
        ResolvePlaceRead Ω (.ofLocal x) (.symHole (.localHole x .hole))
    | global (gid : GlobalDeclId) : ResolvePlaceRead Ω (.ofGlobal gid) (.global gid [])
    | fieldTuple {p : SymPlace} {t : SymReadTarget} {fid : FieldId} {pre post : List SymVal} {f : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.tuple (pre ++ f :: post))) (hfid : pre.length = fid) :
        ResolvePlaceRead Ω (p.push (.field none fid)) (t.compCtx (.tuple pre .hole post))
    | fieldVariant {p : SymPlace} {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId}
        {disc : Int} {fid : FieldId} {pre post : List SymVal} {f : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.variant tyId vid disc (pre ++ f :: post))) (hfid : pre.length = fid) :
        ResolvePlaceRead Ω (p.push (.field (some vid) fid)) (t.compCtx (.variant tyId vid disc pre .hole post))
    | indexArray {p : SymPlace} {t : SymReadTarget} {elemTy : SymTy} {idx : Nat} {fromEnd : Bool}
        {pre post : List SymVal} {e : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.array elemTy (pre ++ e :: post)))
        (hidx : resolveIndex? (some idx) fromEnd (pre.length + 1 + post.length) = some pre.length) :
        ResolvePlaceRead Ω (p.push (.index (some idx) fromEnd)) (t.compCtx (.array elemTy pre .hole post))
    | indexSlice {p : SymPlace} {t : SymReadTarget} {elemTy : SymTy} {idx : Nat} {fromEnd : Bool}
        {pre post : List SymVal} {e : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.slice elemTy (pre ++ e :: post)))
        (hidx : resolveIndex? (some idx) fromEnd (pre.length + 1 + post.length) = some pre.length) :
        ResolvePlaceRead Ω (p.push (.index (some idx) fromEnd)) (t.compCtx (.slice elemTy pre .hole post))
    | derefMut {p : SymPlace} {t : SymReadTarget} {ℓ : LLBC.Loan} {inner : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.borrowMut ℓ inner)) :
        ResolvePlaceRead Ω (p.push .deref) (t.compCtx (.borrowMut ℓ .hole))
    | derefBox {p : SymPlace} {t : SymReadTarget} {inner : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.box inner)) :
        ResolvePlaceRead Ω (p.push .deref) (t.compCtx (.box .hole))
    | derefBoxPtr {p boxPlace : SymPlace} {t t_box : SymReadTarget} {innerTy : SymTy} {inner : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.boxDerefPtr boxPlace innerTy))
        (hbox : ResolvePlaceReadIn Ω boxPlace t_box) (htb : t_box.isHoleTarget = true)
        (hreadBox : t_box.read? Ω = some (.box inner)) :
        ResolvePlaceRead Ω (p.push .deref) (t_box.compCtx (.box .hole))
    | derefShr {p : SymPlace} {t t_loan : SymReadTarget} {ℓ : LLBC.Loan} {ty : SymTy}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.borrowShr ℓ ty)) (hloan : FindLoanShr Ω ℓ t_loan) :
        ResolvePlaceRead Ω (p.push .deref) t_loan
    | projStaticLoan {p : SymPlace} {ℓ : LLBC.Loan} {ty : SymTy} {proj : List SymProjElem}
        (elem : SymProjElem) (hp : ResolvePlaceRead Ω p (.staticLoan ℓ ty proj)) :
        ResolvePlaceRead Ω (p.push elem) (.staticLoan ℓ ty (proj ++ [elem]))
    | projGlobal {p : SymPlace} {gid : GlobalDeclId} {proj : List SymProjElem}
        (elem : SymProjElem) (hp : ResolvePlaceRead Ω p (.global gid proj)) :
        ResolvePlaceRead Ω (p.push elem) (.global gid (proj ++ [elem]))

  /-- Inner read resolution (`Ω ⊢_r p → t`) peeling outer `.loanShr` wrappers before projections. -/
  inductive ResolvePlaceReadIn (Ω : SymState) : SymPlace → SymReadTarget → Prop where
    | sub {p : SymPlace} {t : SymReadTarget} (hp : ResolvePlaceRead Ω p t) : ResolvePlaceReadIn Ω p t
    | sharedLoan {p : SymPlace} {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
        (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
        (hread : t.read? Ω = some (.loanShr ℓ snap)) :
        ResolvePlaceReadIn Ω p (t.compCtx (.loanShr ℓ .hole))
end

theorem ResolvePlace.to_read {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : ResolvePlaceRead Ω p (.symHole h) := by
  induction hres with
  | loc hlook => exact ResolvePlaceRead.loc hlook
  | fieldTuple _ hread hfid ih => exact ResolvePlaceRead.fieldTuple (.sub ih) rfl hread hfid
  | fieldVariant _ hread hfid ih => exact ResolvePlaceRead.fieldVariant (.sub ih) rfl hread hfid
  | indexArray _ hread hidx ih => exact ResolvePlaceRead.indexArray (.sub ih) rfl hread hidx
  | indexSlice _ hread hidx ih => exact ResolvePlaceRead.indexSlice (.sub ih) rfl hread hidx
  | derefMut _ hread ih => exact ResolvePlaceRead.derefMut (.sub ih) rfl hread
  | derefBox _ hread ih => exact ResolvePlaceRead.derefBox (.sub ih) rfl hread
  | derefBoxPtr _ hread _ hreadBox ih ihBox =>
    exact ResolvePlaceRead.derefBoxPtr (.sub ih) rfl hread (.sub ihBox) rfl hreadBox

private theorem stepProjPure?_sound_read {Ω : SymState} {p : SymPlace} {t : SymReadTarget}
    {v : SymVal} {elem : SymProjElem} {C : SymValCtx}
    (hp : ResolvePlaceReadIn Ω p t) (ht : t.isHoleTarget = true)
    (hr : t.read? Ω = some v) (hs : stepProjPure? v elem = some C) :
    ResolvePlaceRead Ω (p.push elem) (t.compCtx C) := by
  cases elem <;> cases v <;> simp only [stepProjPure?] at hs <;> try contradiction
  · rename_i variant? fid fs; cases variant? <;> simp only at hs
    · simp only [Option.map_eq_some_iff, Prod.exists] at hs; rcases hs with ⟨pre, f, post, hsp, rfl⟩
      obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp; exact ResolvePlaceRead.fieldTuple hp ht hr rfl
    · contradiction
  · rename_i variant? fid tyId vid' disc fs; cases variant? <;> simp only at hs
    · contradiction
    · rename_i vid; by_cases hvid : vid = vid'
      · subst hvid; simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.exists] at hs
        rcases hs with ⟨pre, f, post, hsp, rfl⟩
        obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp; exact ResolvePlaceRead.fieldVariant hp ht hr rfl
      · have hb : (vid == vid') = false := beq_false_of_ne hvid; simp [hb] at hs
  · rename_i idx? fromEnd elemTy es
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at hs
    rcases hs with ⟨i, hix, pre, e, post, hsp, rfl⟩
    obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp
    cases idx? with
    | none => simp [resolveIndex?] at hix
    | some idx =>
      simp only [List.length_append, List.length_cons] at hix
      exact ResolvePlaceRead.indexArray hp ht hr (by simpa [Nat.add_assoc, Nat.add_comm 1 post.length] using hix)
  · rename_i idx? fromEnd elemTy es
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at hs
    rcases hs with ⟨i, hix, pre, e, post, hsp, rfl⟩
    obtain ⟨rfl, rfl⟩ := splitListAt?_eq_some_iff.mp hsp
    cases idx? with
    | none => simp [resolveIndex?] at hix
    | some idx =>
      simp only [List.length_append, List.length_cons] at hix
      exact ResolvePlaceRead.indexSlice hp ht hr (by simpa [Nat.add_assoc, Nat.add_comm 1 post.length] using hix)

/-- Strip outermost `.loanShr` wrappers from a hole target (up to `loanFuel`). -/
def peelLoanShrs? (Ω : SymState) (t : SymReadTarget) (loanFuel : Nat := 16) : Option SymReadTarget :=
  match loanFuel with
  | 0 => none
  | fuel' + 1 =>
    if !t.isHoleTarget then some t
    else match t.read? Ω with
      | some (.loanShr ℓ _) => peelLoanShrs? Ω (t.compCtx (.loanShr ℓ .hole)) fuel'
      | some _ => some t
      | none => none

private theorem peelLoanShrs?_sound {Ω : SymState} {p : SymPlace} {t t' : SymReadTarget}
    {loanFuel : Nat} (hp : ResolvePlaceReadIn Ω p t) (hpeel : peelLoanShrs? Ω t loanFuel = some t') :
    ResolvePlaceReadIn Ω p t' := by
  induction loanFuel generalizing t with
  | zero => simp [peelLoanShrs?] at hpeel
  | succ fuel' ih =>
    simp only [peelLoanShrs?] at hpeel
    by_cases hhole : t.isHoleTarget = true
    · simp only [hhole, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpeel
      cases hr : t.read? Ω with
      | none => simp [hr] at hpeel
      | some v =>
        cases v with
        | loanShr ℓ snap => simp only [hr] at hpeel; exact ih (.sharedLoan hp hhole hr) hpeel
        | _ => simp only [hr, Option.some.injEq] at hpeel; subst hpeel; exact hp
    · have hbf : t.isHoleTarget = false := Bool.eq_false_iff.mpr hhole
      simp only [hbf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hpeel; subst hpeel; exact hp

/-- Computable shared/read-only place resolution over `SymState`. -/
def resolvePlaceRead? (Ω : SymState) (p : SymPlace) (fuel : Nat := 16) : Option SymReadTarget :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let rec goProj (t : SymReadTarget) : List SymProjElem → Option SymReadTarget
      | [] => some t
      | elem :: rest =>
        match t with
        | .staticLoan ℓ ty proj => goProj (.staticLoan ℓ ty (proj ++ [elem])) rest
        | .global gid proj => goProj (.global gid (proj ++ [elem])) rest
        | _ =>
          match peelLoanShrs? Ω t with
          | none => none
          | some t₀ =>
            if !t₀.isHoleTarget then none
            else match t₀.read? Ω with
              | none => none
              | some v =>
                match elem, v with
                | .deref, .borrowMut ℓ _ => goProj (t₀.compCtx (.borrowMut ℓ .hole)) rest
                | .deref, .box _ => goProj (t₀.compCtx (.box .hole)) rest
                | .deref, .boxDerefPtr boxPlace _ =>
                  match (resolvePlaceRead? Ω boxPlace fuel').bind (peelLoanShrs? Ω ·) with
                  | some t_box =>
                    if !t_box.isHoleTarget then none
                    else match t_box.read? Ω with
                      | some (.box _) => goProj (t_box.compCtx (.box .hole)) rest
                      | _ => none
                  | none => none
                | .deref, .borrowShr ℓ _ =>
                  match findLoanShr? Ω ℓ with | some t_loan => goProj t_loan rest | none => none
                | _, _ =>
                  match stepProjPure? v elem with | some C => goProj (t₀.compCtx C) rest | none => none
    match p.root with
    | .loc x => match Ω.getLocal? x with | some (.live _) => goProj (.symHole (.localHole x .hole)) p.proj | _ => none
    | .global gid => goProj (.global gid []) p.proj

private theorem resolvePlaceRead?_goProj_hole_sound (Ω : SymState) (fuel' : Nat)
    (ihFuel : ∀ (bp : SymPlace) (tb : SymReadTarget),
      resolvePlaceRead? Ω bp fuel' = some tb → ResolvePlaceRead Ω bp tb)
    {pPrefix : SymPlace} {elem : SymProjElem} {rest : List SymProjElem} {t t₀ t' : SymReadTarget}
    (ihRest : ∀ (pPrefix' : SymPlace) (t₁ t₁' : SymReadTarget),
      ResolvePlaceRead Ω pPrefix' t₁ → resolvePlaceRead?.goProj Ω fuel' t₁ rest = some t₁' →
      ResolvePlaceRead Ω { pPrefix' with proj := pPrefix'.proj ++ rest } t₁')
    (hp : ResolvePlaceRead Ω pPrefix t)
    (hpeel : peelLoanShrs? Ω t = some t₀) (ht₀ : t₀.isHoleTarget = true)
    (hstep : (match t₀.read? Ω with
      | none => none
      | some v =>
        match elem, v with
        | .deref, .borrowMut ℓ _ => resolvePlaceRead?.goProj Ω fuel' (t₀.compCtx (.borrowMut ℓ .hole)) rest
        | .deref, .box _ => resolvePlaceRead?.goProj Ω fuel' (t₀.compCtx (.box .hole)) rest
        | .deref, .boxDerefPtr boxPlace _ =>
          match (resolvePlaceRead? Ω boxPlace fuel').bind (peelLoanShrs? Ω ·) with
          | some t_box =>
            if !t_box.isHoleTarget then none
            else match t_box.read? Ω with | some (.box _) => resolvePlaceRead?.goProj Ω fuel' (t_box.compCtx (.box .hole)) rest | _ => none
          | none => none
        | .deref, .borrowShr ℓ _ =>
          match findLoanShr? Ω ℓ with | some t_loan => resolvePlaceRead?.goProj Ω fuel' t_loan rest | none => none
        | _, _ => match stepProjPure? v elem with | some C => resolvePlaceRead?.goProj Ω fuel' (t₀.compCtx C) rest | none => none) = some t') :
    ResolvePlaceRead Ω { pPrefix.push elem with proj := (pPrefix.push elem).proj ++ rest } t' := by
  have hp₀ : ResolvePlaceReadIn Ω pPrefix t₀ := peelLoanShrs?_sound (.sub hp) hpeel
  cases hr : t₀.read? Ω with
  | none => simp [hr] at hstep
  | some v =>
    simp only [hr] at hstep
    cases elem with
    | deref =>
      cases v with
      | borrowMut ℓ inner => exact ihRest _ _ t' (ResolvePlaceRead.derefMut hp₀ ht₀ hr) hstep
      | box inner => exact ihRest _ _ t' (ResolvePlaceRead.derefBox hp₀ ht₀ hr) hstep
      | boxDerefPtr boxPlace innerTy =>
        simp only at hstep
        cases hbx : resolvePlaceRead? Ω boxPlace fuel' <;> simp only [hbx, Option.bind_some, Option.bind_none] at hstep <;> try contradiction
        rename_i t_box0; cases hpb : peelLoanShrs? Ω t_box0 <;> simp only [hpb] at hstep <;> try contradiction
        rename_i t_box
        by_cases htb : t_box.isHoleTarget = true
        · simp only [htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hrb : t_box.read? Ω <;> simp only [hrb] at hstep <;> try contradiction
          rename_i vb; cases vb <;> simp only at hstep <;> try contradiction
          have hboxIn : ResolvePlaceReadIn Ω boxPlace t_box := peelLoanShrs?_sound (.sub (ihFuel boxPlace t_box0 hbx)) hpb
          exact ihRest _ _ t' (ResolvePlaceRead.derefBoxPtr hp₀ ht₀ hr hboxIn htb hrb) hstep
        · have hbf : t_box.isHoleTarget = false := Bool.eq_false_iff.mpr htb; simp [hbf] at hstep
      | borrowShr ℓ ty =>
        simp only at hstep
        cases hfl : findLoanShr? Ω ℓ <;> simp only [hfl] at hstep <;> try contradiction
        exact ihRest _ _ t' (ResolvePlaceRead.derefShr hp₀ ht₀ hr (findLoanShr?_sound hfl)) hstep
      | _ => cases hstep
    | field variant? fid =>
      simp only at hstep
      cases hst : stepProjPure? v (.field variant? fid) <;> simp only [hst] at hstep <;> try contradiction
      exact ihRest _ _ t' (stepProjPure?_sound_read hp₀ ht₀ hr hst) hstep
    | index idx? fromEnd =>
      simp only at hstep
      cases hst : stepProjPure? v (.index idx? fromEnd) <;> simp only [hst] at hstep <;> try contradiction
      exact ihRest _ _ t' (stepProjPure?_sound_read hp₀ ht₀ hr hst) hstep
    | subslice _ _ _ | ptrMetadata => simp only [stepProjPure?] at hstep; cases hstep

private theorem resolvePlaceRead?_goProj_sound (Ω : SymState) (fuel' : Nat)
    (ihFuel : ∀ (bp : SymPlace) (tb : SymReadTarget),
      resolvePlaceRead? Ω bp fuel' = some tb → ResolvePlaceRead Ω bp tb) :
    ∀ (elems : List SymProjElem) (pPrefix : SymPlace) (t t' : SymReadTarget),
      ResolvePlaceRead Ω pPrefix t → resolvePlaceRead?.goProj Ω fuel' t elems = some t' →
      ResolvePlaceRead Ω { pPrefix with proj := pPrefix.proj ++ elems } t' := by
  intro elems
  induction elems with
  | nil => intro pPrefix t t' hp hgo; simp only [resolvePlaceRead?.goProj, Option.some.injEq] at hgo; subst hgo; simpa using hp
  | cons elem rest ih =>
    intro pPrefix t t' hp hgo
    have hpush : { pPrefix with proj := pPrefix.proj ++ elem :: rest } =
        { pPrefix.push elem with proj := (pPrefix.push elem).proj ++ rest } := by simp [SymPlace.push]
    rw [hpush]
    cases t with
    | staticLoan ℓ ty proj => simp only [resolvePlaceRead?.goProj] at hgo; exact ih _ _ t' (ResolvePlaceRead.projStaticLoan elem hp) hgo
    | global gid proj => simp only [resolvePlaceRead?.goProj] at hgo; exact ih _ _ t' (ResolvePlaceRead.projGlobal elem hp) hgo
    | symHole h =>
      simp only [resolvePlaceRead?.goProj] at hgo
      cases hpeel : peelLoanShrs? Ω (.symHole h) with
      | none => simp [hpeel] at hgo
      | some t₀ =>
        simp only [hpeel] at hgo; by_cases ht₀ : t₀.isHoleTarget = true
        · simp only [ht₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
          exact resolvePlaceRead?_goProj_hole_sound Ω fuel' ihFuel ih hp hpeel ht₀ hgo
        · have hbf : t₀.isHoleTarget = false := Bool.eq_false_iff.mpr ht₀; simp [hbf] at hgo
    | absHole aid idx C =>
      simp only [resolvePlaceRead?.goProj] at hgo
      cases hpeel : peelLoanShrs? Ω (.absHole aid idx C) with
      | none => simp [hpeel] at hgo
      | some t₀ =>
        simp only [hpeel] at hgo; by_cases ht₀ : t₀.isHoleTarget = true
        · simp only [ht₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
          exact resolvePlaceRead?_goProj_hole_sound Ω fuel' ihFuel ih hp hpeel ht₀ hgo
        · have hbf : t₀.isHoleTarget = false := Bool.eq_false_iff.mpr ht₀; simp [hbf] at hgo

theorem resolvePlaceRead?_sound {Ω : SymState} {p : SymPlace} {fuel : Nat} {t : SymReadTarget}
    (hres : resolvePlaceRead? Ω p fuel = some t) : ResolvePlaceRead Ω p t := by
  induction fuel generalizing p t with
  | zero => simp [resolvePlaceRead?] at hres
  | succ fuel' ih =>
    rcases p with ⟨root, proj⟩
    cases root with
    | global gid =>
      simp only [resolvePlaceRead?] at hres
      have hgo := resolvePlaceRead?_goProj_sound Ω fuel' (fun bp tb => ih) proj
        (.ofGlobal gid) (.global gid []) t (ResolvePlaceRead.global gid) hres
      simpa [SymPlace.ofGlobal] using hgo
    | loc x =>
      simp only [resolvePlaceRead?] at hres
      cases hg : Ω.getLocal? x <;> simp only [hg] at hres <;> try contradiction
      rename_i slot; cases slot <;> simp only at hres <;> try contradiction
      have hgo := resolvePlaceRead?_goProj_sound Ω fuel' (fun bp tb => ih) proj
        (.ofLocal x) (.symHole (.localHole x .hole)) t (ResolvePlaceRead.loc hg) hres
      simpa [SymPlace.ofLocal] using hgo

/-! ### 4.3 Deref-Prefix Initialization Check (`PlaceDerefPrefixInit` for `PlaceMention` & `Drop`) -/

def SymPlace.lastDerefPrefix? (p : SymPlace) : Option SymPlace :=
  let rec go (revPref : List SymProjElem) (best? : Option (List SymProjElem)) :
      List SymProjElem → Option (List SymProjElem)
    | [] => best?
    | .deref :: rest => let cur := .deref :: revPref; go cur (some cur.reverse) rest
    | elem :: rest => go (elem :: revPref) best? rest
  (go [] none p.proj).map fun pref => { p with proj := pref }

def PlaceDerefPrefixInit (Ω : SymState) (p : SymPlace) : Prop :=
  match p.lastDerefPrefix? with
  | some pPre => ∃ t, ResolvePlaceRead Ω pPre t
  | none => match p.root with | .loc x => ∃ v, Ω.getLocal? x = some (.live v) | .global _ => True

def checkPlaceDerefPrefixInit (Ω : SymState) (p : SymPlace) (fuel : Nat := 16) : Bool :=
  match p.lastDerefPrefix? with
  | some pPre => (resolvePlaceRead? Ω pPre fuel).isSome
  | none =>
    match p.root with
    | .loc x => (match Ω.getLocal? x with | some (.live _) => true | _ => false)
    | .global _ => true

theorem checkPlaceDerefPrefixInit_sound {Ω : SymState} {p : SymPlace} {fuel : Nat}
    (h : checkPlaceDerefPrefixInit Ω p fuel = true) : PlaceDerefPrefixInit Ω p := by
  simp only [checkPlaceDerefPrefixInit, PlaceDerefPrefixInit] at h ⊢
  cases hp : p.lastDerefPrefix? with
  | some pPre => rw [hp] at h; obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h; exact ⟨t, resolvePlaceRead?_sound ht⟩
  | none =>
    rw [hp] at h
    cases hr : p.root with
    | global _ => trivial
    | loc x =>
      rw [hr] at h
      cases hg : Ω.getLocal? x with
      | none => simp [hg] at h
      | some slot => cases slot with | dead _ => simp [hg] at h | live v => exact ⟨v, hg⟩

private theorem lastDerefPrefix?_go_mem {revPref : List SymProjElem}
    {best? : Option (List SymProjElem)} {rest pref : List SymProjElem}
    (h : SymPlace.lastDerefPrefix?.go revPref best? rest = some pref) :
    (best? = some pref) ∨ (∃ a b, rest = a ++ .deref :: b ∧ pref = revPref.reverse ++ a ++ [.deref]) := by
  induction rest generalizing revPref best? with
  | nil => simp only [SymPlace.lastDerefPrefix?.go] at h; exact Or.inl h
  | cons e es ih =>
    cases e with
    | deref =>
      simp only [SymPlace.lastDerefPrefix?.go] at h
      rcases ih h with hbest | ⟨a, b, rfl, rfl⟩
      · injection hbest with hbest'; exact Or.inr ⟨[], es, rfl, by simp [← hbest']⟩
      · exact Or.inr ⟨.deref :: a, b, rfl, by simp [List.append_assoc]⟩
    | field _ _ | index _ _ | subslice _ _ _ | ptrMetadata =>
      simp only [SymPlace.lastDerefPrefix?.go] at h
      rcases ih h with hbest | ⟨a, b, rfl, rfl⟩
      · exact Or.inl hbest
      · exact Or.inr ⟨_ :: a, b, rfl, by simp [List.append_assoc]⟩

private theorem resolvePlaceReadIn_exists_read {Ω : SymState} {p : SymPlace} {t : SymReadTarget}
    (hp : ResolvePlaceReadIn Ω p t) : ∃ t₀, ResolvePlaceRead Ω p t₀ :=
  @ResolvePlaceReadIn.rec Ω (fun p _ _ => ∃ t₀, ResolvePlaceRead Ω p t₀) (fun p _ _ => ∃ t₀, ResolvePlaceRead Ω p t₀)
    (fun h => ⟨_, .loc h⟩) (fun gid => ⟨_, .global gid⟩)
    (fun _ _ _ _ _ => ⟨_, .fieldTuple ‹_› ‹_› ‹_› ‹_›⟩) (fun _ _ _ _ _ => ⟨_, .fieldVariant ‹_› ‹_› ‹_› ‹_›⟩)
    (fun _ _ _ _ _ => ⟨_, .indexArray ‹_› ‹_› ‹_› ‹_›⟩) (fun _ _ _ _ _ => ⟨_, .indexSlice ‹_› ‹_› ‹_› ‹_›⟩)
    (fun _ _ _ _ => ⟨_, .derefMut ‹_› ‹_› ‹_›⟩) (fun _ _ _ _ => ⟨_, .derefBox ‹_› ‹_› ‹_›⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_, .derefBoxPtr ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩) (fun _ _ _ _ _ => ⟨_, .derefShr ‹_› ‹_› ‹_› ‹_›⟩)
    (fun elem h _ => ⟨_, .projStaticLoan elem h⟩) (fun elem h _ => ⟨_, .projGlobal elem h⟩)
    (fun h _ => ⟨_, h⟩) (fun _ _ _ ih => ih) p t hp

private theorem resolvePlaceRead_pop_one {Ω : SymState} {p : SymPlace} {elem : SymProjElem} {t : SymReadTarget}
    (h : ResolvePlaceRead Ω (p.push elem) t) : ∃ t₀, ResolvePlaceRead Ω p t₀ := by
  have hgen : ∀ p0, p0 = p.push elem → ResolvePlaceRead Ω p0 t → ∃ t₀, ResolvePlaceRead Ω p t₀ := by
    intro p0 heq hres
    cases hres with
    | loc => cases p.proj <;> simp [SymPlace.push, SymPlace.ofLocal] at heq
    | global => cases p.proj <;> simp [SymPlace.push, SymPlace.ofGlobal] at heq
    | fieldTuple hp _ _ _ | fieldVariant hp _ _ _ | indexArray hp _ _ _ | indexSlice hp _ _ _
    | derefMut hp _ _ | derefBox hp _ _ | derefBoxPtr hp _ _ _ _ _ | derefShr hp _ _ _ =>
      obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm; exact resolvePlaceReadIn_exists_read hp
    | projStaticLoan _ hp | projGlobal _ hp => obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm; exact ⟨_, hp⟩
  exact hgen _ rfl h

private theorem resolvePlaceRead_prefix_aux {Ω : SymState} {root : SymPlaceRoot}
    (pref revSuff : List SymProjElem) {t : SymReadTarget}
    (h : ResolvePlaceRead Ω { root := root, proj := pref ++ revSuff.reverse } t) :
    ∃ t₀, ResolvePlaceRead Ω { root := root, proj := pref } t₀ := by
  induction revSuff generalizing t with
  | nil => exact ⟨t, by simpa using h⟩
  | cons x xs ih =>
    simp only [List.reverse_cons, ← List.append_assoc] at h
    have hpush : { root := root, proj := pref ++ xs.reverse ++ [x] } = SymPlace.push { root := root, proj := pref ++ xs.reverse } x := rfl
    rw [hpush] at h; obtain ⟨t₁, ht₁⟩ := resolvePlaceRead_pop_one h; exact ih ht₁

theorem PlaceDerefPrefixInit.of_resolvePlaceRead {Ω : SymState} {p : SymPlace} {t : SymReadTarget}
    (h : ResolvePlaceRead Ω p t) : PlaceDerefPrefixInit Ω p := by
  simp only [PlaceDerefPrefixInit]
  cases hpre : p.lastDerefPrefix? with
  | some pPre =>
    simp only [SymPlace.lastDerefPrefix?, Option.map_eq_some_iff] at hpre; rcases hpre with ⟨pref, hgo, rfl⟩
    rcases lastDerefPrefix?_go_mem hgo with hbest | ⟨a, b, hproj, rfl⟩
    · cases hbest
    · rcases p with ⟨root, proj⟩; simp only at hproj; subst hproj
      exact resolvePlaceRead_prefix_aux (a ++ [.deref]) b.reverse (by simpa using h)
  | none =>
    rcases p with ⟨root, proj⟩
    cases root with
    | global _ => trivial
    | loc x =>
      obtain ⟨t₀, ht₀⟩ := resolvePlaceRead_prefix_aux [] proj.reverse (by simpa using h)
      have hloc : ∀ p0, p0 = SymPlace.ofLocal x → ResolvePlaceRead Ω p0 t₀ → ∃ v, Ω.getLocal? x = some (.live v) := by
        intro p0 heq ht
        cases ht with
        | loc hlook => simp only [SymPlace.ofLocal, SymPlace.mk.injEq] at heq; cases heq.1; exact ⟨_, hlook⟩
        | global _ => simp [SymPlace.ofLocal, SymPlace.ofGlobal] at heq
        | fieldTuple _ _ _ _ | fieldVariant _ _ _ _ | indexArray _ _ _ _ | indexSlice _ _ _ _
        | derefMut _ _ _ | derefBox _ _ _ | derefBoxPtr _ _ _ _ _ _ | derefShr _ _ _ _
        | projStaticLoan _ _ | projGlobal _ _ => simp [SymPlace.push, SymPlace.ofLocal] at heq
      simpa using hloc _ rfl ht₀

theorem PlaceDerefPrefixInit.of_resolvePlace {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : PlaceDerefPrefixInit Ω p :=
  PlaceDerefPrefixInit.of_resolvePlaceRead hres.to_read

end PlaceResolution

/-! ## Section 5: Loan / Borrow / `SymId` Occurrence Algebra -/

section OccurrenceAlgebra

/-- Generic structural occurrence collector over `SymVal`. -/
def collectInVal (onLeaf : SymVal → List Nat) (onBorrowMut onLoanShr : LLBC.Loan → List Nat) :
    SymVal → List Nat
  | .borrowMut ℓ inner => onBorrowMut ℓ ++ collectInVal onLeaf onBorrowMut onLoanShr inner
  | .loanShr ℓ inner => onLoanShr ℓ ++ collectInVal onLeaf onBorrowMut onLoanShr inner
  | .box inner => collectInVal onLeaf onBorrowMut onLoanShr inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.flatMap fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      collectInVal onLeaf onBorrowMut onLoanShr f
  | v => onLeaf v
termination_by v => sizeOf v

/-- Generic structural occurrence collector over `SymValCtx`. -/
def collectInCtx (onLeaf : SymVal → List Nat) (onBorrowMut onLoanShr : LLBC.Loan → List Nat) :
    SymValCtx → List Nat
  | .hole => []
  | .tuple pre C post | .variant _ _ _ pre C post | .array _ pre C post | .slice _ pre C post =>
    pre.flatMap (collectInVal onLeaf onBorrowMut onLoanShr) ++
    collectInCtx onLeaf onBorrowMut onLoanShr C ++
    post.flatMap (collectInVal onLeaf onBorrowMut onLoanShr)
  | .box C => collectInCtx onLeaf onBorrowMut onLoanShr C
  | .borrowMut ℓ C => onBorrowMut ℓ ++ collectInCtx onLeaf onBorrowMut onLoanShr C
  | .loanShr ℓ C => onLoanShr ℓ ++ collectInCtx onLeaf onBorrowMut onLoanShr C

private theorem flatMap_attach_eq {α β : Type} (xs : List α) (g : α → List β) :
    xs.attach.flatMap (fun x => g x.val) = xs.flatMap g := by
  induction xs with | nil => rfl | cons x xs ih => rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (g x ++ ·) ih

private theorem list_flatMap_eq_of_mem {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.flatMap_cons]; rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem perm_plug_step {α : Type} {xs mid₀ mid₁ ys zs : List α}
    (h : mid₀.Perm (mid₁ ++ zs)) : (xs ++ (mid₀ ++ ys)).Perm ((xs ++ mid₁ ++ ys) ++ zs) := by
  have h1 : (xs ++ (mid₀ ++ ys)).Perm (xs ++ ((mid₁ ++ zs) ++ ys)) := List.Perm.append_left xs (h.append_right ys)
  refine h1.trans ?_; simp only [List.append_assoc]
  exact List.Perm.append_left xs (List.Perm.append_left mid₁ List.perm_append_comm)

private theorem perm_comp_step {α : Type} {xs mid₀ mid₁ ys zs : List α}
    (h : mid₀.Perm (mid₁ ++ zs)) : (xs ++ mid₀ ++ ys).Perm ((xs ++ mid₁ ++ ys) ++ zs) := by
  simpa only [List.append_assoc] using perm_plug_step (xs := xs) (ys := ys) h

@[simp] theorem collectInVal_tuple (f : SymVal → List Nat) (bm ls : LLBC.Loan → List Nat) (fs : List SymVal) :
    collectInVal f bm ls (.tuple fs) = fs.flatMap (collectInVal f bm ls) := by
  simp only [collectInVal]; exact flatMap_attach_eq fs _
@[simp] theorem collectInVal_variant (f : SymVal → List Nat) (bm ls : LLBC.Loan → List Nat)
    (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) :
    collectInVal f bm ls (.variant tyId vid disc fs) = fs.flatMap (collectInVal f bm ls) := by
  simp only [collectInVal]; exact flatMap_attach_eq fs _
@[simp] theorem collectInVal_array (f : SymVal → List Nat) (bm ls : LLBC.Loan → List Nat) (elemTy : SymTy) (es : List SymVal) :
    collectInVal f bm ls (.array elemTy es) = es.flatMap (collectInVal f bm ls) := by
  simp only [collectInVal]; exact flatMap_attach_eq es _
@[simp] theorem collectInVal_slice (f : SymVal → List Nat) (bm ls : LLBC.Loan → List Nat) (elemTy : SymTy) (es : List SymVal) :
    collectInVal f bm ls (.slice elemTy es) = es.flatMap (collectInVal f bm ls) := by
  simp only [collectInVal]; exact flatMap_attach_eq es _
@[simp] theorem collectInVal_box (f : SymVal → List Nat) (bm ls : LLBC.Loan → List Nat) (inner : SymVal) :
    collectInVal f bm ls (.box inner) = collectInVal f bm ls inner := by simp [collectInVal]
@[simp] theorem collectInVal_borrowMut (f : SymVal → List Nat) (bm ls : LLBC.Loan → List Nat) (ℓ : LLBC.Loan) (inner : SymVal) :
    collectInVal f bm ls (.borrowMut ℓ inner) = bm ℓ ++ collectInVal f bm ls inner := by simp [collectInVal]
@[simp] theorem collectInVal_loanShr (f : SymVal → List Nat) (bm ls : LLBC.Loan → List Nat) (ℓ : LLBC.Loan) (snap : SymVal) :
    collectInVal f bm ls (.loanShr ℓ snap) = ls ℓ ++ collectInVal f bm ls snap := by simp [collectInVal]

theorem collectInVal_plug_perm (onLeaf : SymVal → List Nat) (onBorrowMut onLoanShr : LLBC.Loan → List Nat)
    (C : SymValCtx) (v : SymVal) :
    (collectInVal onLeaf onBorrowMut onLoanShr (C.plug v)).Perm
      (collectInCtx onLeaf onBorrowMut onLoanShr C ++ collectInVal onLeaf onBorrowMut onLoanShr v) := by
  induction C with
  | hole => simp [collectInCtx]
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp only [SymValCtx.plug, collectInCtx, collectInVal_tuple, collectInVal_variant,
      collectInVal_array, collectInVal_slice, List.flatMap_append, List.flatMap_cons]
    exact perm_plug_step ih
  | box _ ih => simpa [SymValCtx.plug, collectInCtx] using ih
  | borrowMut ℓ _ ih => simp only [SymValCtx.plug, collectInCtx, collectInVal_borrowMut, List.append_assoc]; exact List.Perm.append_left (onBorrowMut ℓ) ih
  | loanShr ℓ _ ih => simp only [SymValCtx.plug, collectInCtx, collectInVal_loanShr, List.append_assoc]; exact List.Perm.append_left (onLoanShr ℓ) ih

theorem collectInCtx_comp_perm (onLeaf : SymVal → List Nat) (onBorrowMut onLoanShr : LLBC.Loan → List Nat)
    (C₁ C₂ : SymValCtx) :
    (collectInCtx onLeaf onBorrowMut onLoanShr (C₁.comp C₂)).Perm
      (collectInCtx onLeaf onBorrowMut onLoanShr C₁ ++ collectInCtx onLeaf onBorrowMut onLoanShr C₂) := by
  induction C₁ with
  | hole => simp [collectInCtx]
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp only [SymValCtx.comp, collectInCtx]; exact perm_comp_step ih
  | box _ ih => simpa [SymValCtx.comp, collectInCtx] using ih
  | borrowMut ℓ _ ih => simp only [SymValCtx.comp, collectInCtx, List.append_assoc]; exact List.Perm.append_left (onBorrowMut ℓ) ih
  | loanShr ℓ _ ih => simp only [SymValCtx.comp, collectInCtx, List.append_assoc]; exact List.Perm.append_left (onLoanShr ℓ) ih

@[reducible] private def leafLoans : SymVal → List LLBC.Loan | .loanMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => [ℓ] | _ => []
@[reducible] private def leafMutLoans : SymVal → List LLBC.Loan | .loanMut ℓ _ => [ℓ] | _ => []
@[reducible] private def leafShrBorrows : SymVal → List LLBC.Loan | .borrowShr ℓ _ => [ℓ] | _ => []
@[reducible] private def leafResBorrows : SymVal → List LLBC.Loan | .borrowRes ℓ _ => [ℓ] | _ => []
@[reducible] private def leafSyms : SymVal → List SymId | .sym σ _ | .symB σ _ => [σ] | _ => []
@[reducible] private def leafSymBs : SymVal → List SymId | .symB σ _ => [σ] | _ => []
@[reducible] private def singLoan (ℓ : LLBC.Loan) : List LLBC.Loan := [ℓ]
@[reducible] private def noLoan (_ : LLBC.Loan) : List LLBC.Loan := []

abbrev loansInVal := collectInVal leafLoans singLoan singLoan
abbrev mutLoansInVal := collectInVal leafMutLoans noLoan noLoan
abbrev shrLoansInVal := collectInVal (fun _ => []) noLoan singLoan
abbrev mutBorrowsInVal := collectInVal (fun _ => []) singLoan noLoan
abbrev shrBorrowsInVal := collectInVal leafShrBorrows noLoan noLoan
abbrev resBorrowsInVal := collectInVal leafResBorrows noLoan noLoan
abbrev symsInVal := collectInVal leafSyms noLoan noLoan
abbrev symBsInVal := collectInVal leafSymBs noLoan noLoan

abbrev loansInCtx := collectInCtx leafLoans singLoan singLoan
abbrev mutLoansInCtx := collectInCtx leafMutLoans noLoan noLoan
abbrev shrLoansInCtx := collectInCtx (fun _ => []) noLoan singLoan
abbrev mutBorrowsInCtx := collectInCtx (fun _ => []) singLoan noLoan
abbrev shrBorrowsInCtx := collectInCtx leafShrBorrows noLoan noLoan
abbrev resBorrowsInCtx := collectInCtx leafResBorrows noLoan noLoan
abbrev symsInCtx := collectInCtx leafSyms noLoan noLoan
abbrev symBsInCtx := collectInCtx leafSymBs noLoan noLoan

theorem symsInVal_eq_allSyms (v : SymVal) : symsInVal v = v.allSyms := by
  induction v using SymVal.ind with
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [symsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.allSyms, flatMap_attach_eq]; exact list_flatMap_eq_of_mem ih
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [symsInVal, SymVal.allSyms, ih]
  | _ => simp [symsInVal, collectInVal, SymVal.allSyms]

theorem shrLoansInVal_eq_allLoansShr (v : SymVal) : shrLoansInVal v = v.allLoansShr := by
  induction v using SymVal.ind with
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [shrLoansInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.allLoansShr, flatMap_attach_eq]; exact list_flatMap_eq_of_mem ih
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [shrLoansInVal, SymVal.allLoansShr, ih]
  | _ => simp [shrLoansInVal, collectInVal, SymVal.allLoansShr]

theorem mem_loansInVal_iff (ℓ : LLBC.Loan) (v : SymVal) : ℓ ∈ loansInVal v ↔ v.containsLoan ℓ = true := by
  induction v using SymVal.ind with
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp only [loansInVal, collectInVal, leafLoans, SymVal.containsLoan, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [loansInVal, collectInVal_borrowMut, collectInVal_loanShr, singLoan, SymVal.containsLoan,
      List.singleton_append, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
  | box _ ih => simp [loansInVal, SymVal.containsLoan, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [loansInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsLoan, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩, fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | _ => simp [loansInVal, collectInVal, SymVal.containsLoan]

theorem mem_mutLoansInVal_iff (ℓ : LLBC.Loan) (v : SymVal) : ℓ ∈ mutLoansInVal v ↔ v.containsLoanMut ℓ = true := by
  induction v using SymVal.ind with
  | loanMut _ _ => simp only [mutLoansInVal, collectInVal, leafMutLoans, SymVal.containsLoanMut, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [mutLoansInVal, SymVal.containsLoanMut, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [mutLoansInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsLoanMut, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩, fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | _ => simp [mutLoansInVal, collectInVal, SymVal.containsLoanMut]

theorem mem_shrLoansInVal_iff (ℓ : LLBC.Loan) (v : SymVal) : ℓ ∈ shrLoansInVal v ↔ v.containsLoanShr ℓ = true := by
  induction v using SymVal.ind with
  | loanShr _ _ ih =>
    simp only [shrLoansInVal, collectInVal_loanShr, singLoan, SymVal.containsLoanShr,
      List.singleton_append, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
  | borrowMut _ _ ih | box _ ih => simp [shrLoansInVal, SymVal.containsLoanShr, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [shrLoansInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsLoanShr, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩, fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | _ => simp [shrLoansInVal, collectInVal, SymVal.containsLoanShr]

theorem mem_mutBorrowsInVal_iff (ℓ : LLBC.Loan) (v : SymVal) : ℓ ∈ mutBorrowsInVal v ↔ v.containsBorrowMut ℓ = true := by
  induction v using SymVal.ind with
  | borrowMut _ _ ih =>
    simp only [mutBorrowsInVal, collectInVal_borrowMut, singLoan, SymVal.containsBorrowMut,
      List.singleton_append, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
  | loanShr _ _ ih | box _ ih => simp [mutBorrowsInVal, SymVal.containsBorrowMut, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [mutBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsBorrowMut, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩, fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | _ => simp [mutBorrowsInVal, collectInVal, SymVal.containsBorrowMut]

theorem mem_resBorrowsInVal_iff (ℓ : LLBC.Loan) (v : SymVal) : ℓ ∈ resBorrowsInVal v ↔ v.containsBorrowRes ℓ = true := by
  induction v using SymVal.ind with
  | borrowRes _ _ => simp only [resBorrowsInVal, collectInVal, leafResBorrows, SymVal.containsBorrowRes, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [resBorrowsInVal, SymVal.containsBorrowRes, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [resBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsBorrowRes, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩, fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | _ => simp [resBorrowsInVal, collectInVal, SymVal.containsBorrowRes]

theorem mem_shrOrResBorrowsInVal_iff (ℓ : LLBC.Loan) (v : SymVal) :
    (ℓ ∈ shrBorrowsInVal v ∨ ℓ ∈ resBorrowsInVal v) ↔ v.containsBorrowShrRes ℓ = true := by
  induction v using SymVal.ind with
  | borrowShr _ _ | borrowRes _ _ =>
    simp only [shrBorrowsInVal, resBorrowsInVal, collectInVal, leafShrBorrows, leafResBorrows,
      SymVal.containsBorrowShrRes, List.mem_singleton, List.not_mem_nil, or_false, false_or, beq_iff_eq]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [shrBorrowsInVal, resBorrowsInVal, SymVal.containsBorrowShrRes, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [shrBorrowsInVal, resBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array,
      collectInVal_slice, SymVal.containsBorrowShrRes, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (⟨f, hf, hm⟩ | ⟨f, hf, hm⟩)
      · exact ⟨f, hf, (ih f hf).mp (Or.inl hm)⟩
      · exact ⟨f, hf, (ih f hf).mp (Or.inr hm)⟩
    · rintro ⟨f, hf, hc⟩; rcases (ih f hf).mpr hc with h | h
      · exact Or.inl ⟨f, hf, h⟩
      · exact Or.inr ⟨f, hf, h⟩
  | _ => simp [shrBorrowsInVal, resBorrowsInVal, collectInVal, SymVal.containsBorrowShrRes]

theorem mem_symsInVal_iff (σ : SymId) (v : SymVal) : σ ∈ symsInVal v ↔ v.containsSym σ = true := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ => simp only [symsInVal, collectInVal, leafSyms, SymVal.containsSym, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [symsInVal, SymVal.containsSym, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [symsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsSym, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩, fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | _ => simp [symsInVal, collectInVal, SymVal.containsSym]

theorem loansInVal_plug_perm (C : SymValCtx) (v : SymVal) : (loansInVal (C.plug v)).Perm (loansInCtx C ++ loansInVal v) :=
  collectInVal_plug_perm leafLoans singLoan singLoan C v
theorem mutLoansInVal_plug_perm (C : SymValCtx) (v : SymVal) : (mutLoansInVal (C.plug v)).Perm (mutLoansInCtx C ++ mutLoansInVal v) :=
  collectInVal_plug_perm leafMutLoans noLoan noLoan C v
theorem shrLoansInVal_plug_perm (C : SymValCtx) (v : SymVal) : (shrLoansInVal (C.plug v)).Perm (shrLoansInCtx C ++ shrLoansInVal v) :=
  collectInVal_plug_perm (fun _ => []) noLoan singLoan C v
theorem mutBorrowsInVal_plug_perm (C : SymValCtx) (v : SymVal) : (mutBorrowsInVal (C.plug v)).Perm (mutBorrowsInCtx C ++ mutBorrowsInVal v) :=
  collectInVal_plug_perm (fun _ => []) singLoan noLoan C v
theorem shrBorrowsInVal_plug_perm (C : SymValCtx) (v : SymVal) : (shrBorrowsInVal (C.plug v)).Perm (shrBorrowsInCtx C ++ shrBorrowsInVal v) :=
  collectInVal_plug_perm leafShrBorrows noLoan noLoan C v
theorem resBorrowsInVal_plug_perm (C : SymValCtx) (v : SymVal) : (resBorrowsInVal (C.plug v)).Perm (resBorrowsInCtx C ++ resBorrowsInVal v) :=
  collectInVal_plug_perm leafResBorrows noLoan noLoan C v
theorem symsInVal_plug_perm (C : SymValCtx) (v : SymVal) : (symsInVal (C.plug v)).Perm (symsInCtx C ++ symsInVal v) :=
  collectInVal_plug_perm leafSyms noLoan noLoan C v
theorem symBsInVal_plug_perm (C : SymValCtx) (v : SymVal) : (symBsInVal (C.plug v)).Perm (symBsInCtx C ++ symBsInVal v) :=
  collectInVal_plug_perm leafSymBs noLoan noLoan C v

theorem mem_loansInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    ℓ ∈ loansInVal (C.plug v) ↔ ℓ ∈ loansInCtx C ∨ ℓ ∈ loansInVal v := by rw [(loansInVal_plug_perm C v).mem_iff, List.mem_append]
theorem mem_mutLoansInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    ℓ ∈ mutLoansInVal (C.plug v) ↔ ℓ ∈ mutLoansInCtx C ∨ ℓ ∈ mutLoansInVal v := by rw [(mutLoansInVal_plug_perm C v).mem_iff, List.mem_append]
theorem mem_shrLoansInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    ℓ ∈ shrLoansInVal (C.plug v) ↔ ℓ ∈ shrLoansInCtx C ∨ ℓ ∈ shrLoansInVal v := by rw [(shrLoansInVal_plug_perm C v).mem_iff, List.mem_append]
theorem mem_mutBorrowsInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    ℓ ∈ mutBorrowsInVal (C.plug v) ↔ ℓ ∈ mutBorrowsInCtx C ∨ ℓ ∈ mutBorrowsInVal v := by rw [(mutBorrowsInVal_plug_perm C v).mem_iff, List.mem_append]
theorem mem_shrBorrowsInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    ℓ ∈ shrBorrowsInVal (C.plug v) ↔ ℓ ∈ shrBorrowsInCtx C ∨ ℓ ∈ shrBorrowsInVal v := by rw [(shrBorrowsInVal_plug_perm C v).mem_iff, List.mem_append]
theorem mem_resBorrowsInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    ℓ ∈ resBorrowsInVal (C.plug v) ↔ ℓ ∈ resBorrowsInCtx C ∨ ℓ ∈ resBorrowsInVal v := by rw [(resBorrowsInVal_plug_perm C v).mem_iff, List.mem_append]
theorem mem_symsInVal_plug (C : SymValCtx) (v : SymVal) (σ : SymId) :
    σ ∈ symsInVal (C.plug v) ↔ σ ∈ symsInCtx C ∨ σ ∈ symsInVal v := by rw [(symsInVal_plug_perm C v).mem_iff, List.mem_append]
theorem mem_symBsInVal_plug (C : SymValCtx) (v : SymVal) (σ : SymId) :
    σ ∈ symBsInVal (C.plug v) ↔ σ ∈ symBsInCtx C ∨ σ ∈ symBsInVal v := by rw [(symBsInVal_plug_perm C v).mem_iff, List.mem_append]

theorem count_loansInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (loansInVal (C.plug v)).count ℓ = (loansInCtx C).count ℓ + (loansInVal v).count ℓ := by rw [(loansInVal_plug_perm C v).count_eq, List.count_append]
theorem count_mutBorrowsInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (mutBorrowsInVal (C.plug v)).count ℓ = (mutBorrowsInCtx C).count ℓ + (mutBorrowsInVal v).count ℓ := by rw [(mutBorrowsInVal_plug_perm C v).count_eq, List.count_append]
theorem count_shrBorrowsInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (shrBorrowsInVal (C.plug v)).count ℓ = (shrBorrowsInCtx C).count ℓ + (shrBorrowsInVal v).count ℓ := by rw [(shrBorrowsInVal_plug_perm C v).count_eq, List.count_append]
theorem count_symsInVal_plug (C : SymValCtx) (v : SymVal) (σ : SymId) :
    (symsInVal (C.plug v)).count σ = (symsInCtx C).count σ + (symsInVal v).count σ := by rw [(symsInVal_plug_perm C v).count_eq, List.count_append]

theorem loansInCtx_comp_perm (C₁ C₂ : SymValCtx) :
    (loansInCtx (C₁.comp C₂)).Perm (loansInCtx C₁ ++ loansInCtx C₂) := collectInCtx_comp_perm leafLoans singLoan singLoan C₁ C₂
theorem symsInCtx_comp_perm (C₁ C₂ : SymValCtx) :
    (symsInCtx (C₁.comp C₂)).Perm (symsInCtx C₁ ++ symsInCtx C₂) := collectInCtx_comp_perm leafSyms noLoan noLoan C₁ C₂

theorem containsLoan_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (C.plug v).containsLoan ℓ = (decide (ℓ ∈ loansInCtx C) || v.containsLoan ℓ) := by
  apply Bool.eq_iff_iff.mpr; simp only [← mem_loansInVal_iff, mem_loansInVal_plug, Bool.or_eq_true, decide_eq_true_eq]

theorem containsSym_plug (C : SymValCtx) (v : SymVal) (σ : SymId) :
    (C.plug v).containsSym σ = (decide (σ ∈ symsInCtx C) || v.containsSym σ) := by
  apply Bool.eq_iff_iff.mpr; simp only [← mem_symsInVal_iff, mem_symsInVal_plug, Bool.or_eq_true, decide_eq_true_eq]

/-! ### Occurrence Lists on `AbsProjEntry` & `RegionAbs` -/

def loansInAbsEntry : AbsProjEntry → List LLBC.Loan
  | .loanMut ℓ _ | .borrowShr ℓ _ => [ℓ]
  | .borrowMut ℓ v | .loanShr ℓ v => ℓ :: loansInVal v
  | _ => []

def symsInAbsEntry : AbsProjEntry → List SymId
  | .projLoans σ _ _ | .projBorrows σ _ _ | .symProj σ _ _ _ => [σ]
  | .borrowMut _ v | .loanShr _ v => symsInVal v
  | _ => []

def loansInAbs (A : RegionAbs) : List LLBC.Loan := A.entries.flatMap loansInAbsEntry
def symsInAbs (A : RegionAbs) : List SymId := A.entries.flatMap symsInAbsEntry

theorem mem_loansInAbsEntry_iff (ℓ : LLBC.Loan) (e : AbsProjEntry) :
    ℓ ∈ loansInAbsEntry e ↔ e.containsLoan ℓ = true := by
  cases e with
  | loanMut _ _ | borrowShr _ _ => simp only [loansInAbsEntry, AbsProjEntry.containsLoan, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ | loanShr _ _ =>
    simp only [loansInAbsEntry, AbsProjEntry.containsLoan, List.mem_cons, Bool.or_eq_true, beq_iff_eq, mem_loansInVal_iff]
  | _ => simp [loansInAbsEntry, AbsProjEntry.containsLoan]

theorem mem_symsInAbsEntry_iff (σ : SymId) (e : AbsProjEntry) :
    σ ∈ symsInAbsEntry e ↔ e.containsSym σ = true := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [symsInAbsEntry, AbsProjEntry.containsSym, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ | loanShr _ _ => simp [symsInAbsEntry, AbsProjEntry.containsSym, mem_symsInVal_iff]
  | _ => simp [symsInAbsEntry, AbsProjEntry.containsSym]

theorem mem_loansInAbs_iff (ℓ : LLBC.Loan) (A : RegionAbs) : ℓ ∈ loansInAbs A ↔ A.containsLoan ℓ = true := by
  simp only [loansInAbs, RegionAbs.containsLoan, List.mem_flatMap, List.any_eq_true, mem_loansInAbsEntry_iff]

theorem mem_symsInAbs_iff (σ : SymId) (A : RegionAbs) : σ ∈ symsInAbs A ↔ A.containsSym σ = true := by
  simp only [symsInAbs, RegionAbs.containsSym, List.mem_flatMap, List.any_eq_true, mem_symsInAbsEntry_iff]

end OccurrenceAlgebra

end Aeneas.Sym
