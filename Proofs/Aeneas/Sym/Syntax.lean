import LLBC.Syntax
import Tools.LlbcRegSyntax
import Proofs.LLBC.Holes
import Std.Data.ExtTreeMap

/-!
# Symbolic `LLBC#` AST Over Lifetime-Preserving `MiniRust.LLBC.Crate` (`Aeneas.Sym`)

Core symbolic borrow-checking AST (`Aeneas.Sym`) over `MiniRust.LLBC.Crate`:

1. **Core Identifiers**: `RegionVar` (signature free vars, bound vars, body-local vars,
   and `erased`), `SymId`, `AbsId` with `DecidableEq`, `Repr`, `Ord`, `Std.TransOrd`,
   and `Std.LawfulEqOrd`.
2. **Total `DecidableEq` & Substitution on `MiniRust.LLBC` Types**: Kernel-total
   structural equality and generic substitution for `MiniRust.LLBC.Ty`, `FnPtr`,
   `TypePattern`, `TraitRef`, `Region`, and `ConstExpr`.
3. **Symbolic Types & Trait References (`SymTraitRef`, `SymTy`)**: Mutual region-annotated
   types and trait references with `sizeOf` helpers, `DecidableEq`/`BEq`,
   region-occurrence helpers (`allRegions`, `hasNoRegions`, `hasMutBorrow`,
   `containsRegion`), and region/type/generic substitutions + preservation lemmas.
4. **Charon-to-`SymTy` Translator (`SymTy.ofLLBCTy?`)**: Total fuel-bounded translation
   unfolding `TypeDeclKind.Alias` and mapping `BuiltinTy.Box`, `Tuple`, `Str`, `Array`,
   `Slice`, `Ref`, `RawPtr`, `Adt`, `TypeVar`, `TraitType`, `Pattern`, `FnDef`, `FnPtr`,
   and `Never`.
5. **Symbolic Places & Values (`SymProjElem`, `SymPlace`, `SymVal`)**: Local/global
   places and symbolic values (`boxDerefPtr`, `bot`, `loanMut`, `borrowMut`, `loanShr`,
   `borrowShr`, `borrowRes`, `borrowFake`, `sym`, `symB`, `ignored`) with `ty?`,
   `isPlainOrBot`, `hasLoans`, `hasBorrows`, and substitutions.
6. **Region Abstractions, Local Slots, & Symbolic State**: `AbsProjKind`, `AbsProjEntry`
   (including `symProj` 0-`HiTy` links), `RegionAbs` (DAG `parents`, `entries`, `canEnd` —
   with `'static` globals on `SymState.staticLoans`), `LocalSlot`, and `SymState`.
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

/-- Erased TCB function pointer and type pattern stored in `SymTy`/`SymVal`, keeping `SymTy`,
    `SymVal`, and `SymState` 100% `tcb/LLBC/Syntax.lean`-typed (`OwnVal*`/`OwnState*`/`HiRel/*` need zero `Reg`). -/
abbrev TcbFnPtr := _root_.MiniRust.LLBC.FnPtr
abbrev TcbTypePattern := _root_.MiniRust.LLBC.TypePattern

/-! ## Section 1: Core Identifiers (`RegionVar`, `SymId`, `AbsId`) -/

/-- Symbolic value identifier (`σ ∈ SymId`). -/
abbrev SymId := Nat

/-- Region abstraction identifier (`A_id ∈ AbsId`). -/
abbrev AbsId := Nat

/-- Symbolic region (lifetime) identifier:
    - `free id`: signature free region variable
    - `bound depth id`: bound region variable at De Bruijn `depth`
    - `body id`: local borrow region variable inside a `StructuredBody`
    - `erased`: erased region (and `'static` references tracked via `SymState.staticLoans`) -/
inductive RegionVar where
  | free   (id : Nat)
  | bound  (depth : Nat) (id : Nat)
  | body   (id : Nat)
  | erased
  deriving DecidableEq, Repr, Inhabited

namespace RegionVar

def ctorTag : RegionVar → Nat
  | .free _ => 0 | .bound _ _ => 1 | .body _ => 2 | .erased => 3

def cmp : RegionVar → RegionVar → Ordering
  | .free a, .free b => compare a b
  | .bound d1 a, .bound d2 b =>
    match compare d1 d2 with | .eq => compare a b | ord => ord
  | .body a, .body b => compare a b
  | .erased, .erased => .eq
  | r1, r2 => compare r1.ctorTag r2.ctorTag

instance : Ord RegionVar := ⟨cmp⟩

private theorem nat_cmp_swap (a b : Nat) : compare a b = (compare b a).swap :=
  Std.OrientedCmp.eq_swap

private theorem nat_cmp_trans {a b c : Nat}
    (hab : (compare a b).isLE) (hbc : (compare b c).isLE) : (compare a c).isLE :=
  Std.TransCmp.isLE_trans hab hbc

private theorem nat_cmp_eq {a b : Nat} (h : compare a b = .eq) : a = b :=
  Std.LawfulEqCmp.eq_of_compare h

instance : Std.TransOrd RegionVar where
  eq_swap {a b} := by
    change cmp a b = (cmp b a).swap
    cases a <;> cases b <;> dsimp only [cmp, ctorTag]
    all_goals try exact nat_cmp_swap _ _
    all_goals try rfl
    rename_i d1 a1 d2 a2
    cases hd : compare d1 d2 with
    | lt => have hswap : compare d2 d1 = .gt := by rw [nat_cmp_swap d2 d1, hd]; rfl
            rw [hswap]; rfl
    | eq => have hswap : compare d2 d1 = .eq := by rw [nat_cmp_swap d2 d1, hd]; rfl
            rw [hswap]; exact nat_cmp_swap a1 a2
    | gt => have hswap : compare d2 d1 = .lt := by rw [nat_cmp_swap d2 d1, hd]; rfl
            rw [hswap]; rfl
  isLE_trans {a b c} hab hbc := by
    change (cmp a b).isLE = true at hab
    change (cmp b c).isLE = true at hbc
    change (cmp a c).isLE = true
    cases a <;> cases b <;> cases c <;> dsimp only [cmp, ctorTag] at hab hbc ⊢
    all_goals try exact nat_cmp_trans hab hbc
    all_goals try exact Bool.noConfusion hab
    all_goals try exact Bool.noConfusion hbc
    all_goals try rfl
    rename_i d1 a1 d2 a2 d3 a3
    cases h12 : compare d1 d2 <;> cases h23 : compare d2 d3 <;> simp only [h12, h23] at hab hbc
    · have h13 : compare d1 d3 = .lt :=
        Nat.compare_eq_lt.mpr (Nat.lt_trans (Nat.compare_eq_lt.mp h12) (Nat.compare_eq_lt.mp h23))
      rw [h13]; rfl
    · have heq := nat_cmp_eq h23; subst heq; rw [h12]; exact hab
    · exact Bool.noConfusion hbc
    · have heq := nat_cmp_eq h12; subst heq; rw [h23]; exact hbc
    · have heq1 := nat_cmp_eq h12; have heq2 := nat_cmp_eq h23; subst heq1; subst heq2
      rw [Nat.compare_eq_eq.mpr rfl]
      exact nat_cmp_trans hab hbc
    · exact Bool.noConfusion hbc
    · exact Bool.noConfusion hab
    · exact Bool.noConfusion hab
    · exact Bool.noConfusion hab

instance : Std.LawfulEqOrd RegionVar where
  eq_of_compare {a b} h := by
    change cmp a b = .eq at h
    cases a <;> cases b <;> dsimp only [cmp, ctorTag] at h
    all_goals try exact congrArg RegionVar.free (nat_cmp_eq h)
    all_goals try exact congrArg RegionVar.body (nat_cmp_eq h)
    all_goals try cases h
    all_goals try rfl
    rename_i d1 a1 d2 a2
    cases hd : compare d1 d2 with
    | lt | gt => rw [hd] at h; cases h
    | eq => rw [hd] at h; rw [nat_cmp_eq hd, nat_cmp_eq h]

def isErased : RegionVar → Bool | .erased => true | _ => false
def isFree : RegionVar → Bool | .free _ => true | _ => false
def isBound : RegionVar → Bool | .bound _ _ => true | _ => false
def isBody : RegionVar → Bool | .body _ => true | _ => false

/-- Convert a Charon `MiniRust.LLBC.Region` to `RegionVar` at De Bruijn binder depth `regDepth`,
    mapping inner bound regions (`v.depth < regDepth`) to `.erased` and unshifting outer bound
    regions by `regDepth`. `'static`, `.Erased`, and non-syntactic region combinators map to
    `.erased` (with `'static` globals tracked separately via `SymState.staticLoans`). -/
def ofLLBCRegionAt (regDepth : Nat) : MiniRust.LLBC.Reg.Region → RegionVar
  | .Var v =>
    if v.isFree then .free v.id
    else if v.depth < regDepth then .erased
    else .bound (v.depth - regDepth) v.id
  | .Body id => .body id
  | .Static | .Erased | .Lub _ | .Llo _ | .Intersection _ _ => .erased

/-- Convert a Charon `MiniRust.LLBC.Reg.Region` to `RegionVar` at top-level depth `0`. -/
def ofLLBCRegion (r : MiniRust.LLBC.Reg.Region) : RegionVar := ofLLBCRegionAt 0 r

@[simp] theorem ofLLBCRegion_static : ofLLBCRegion .Static = .erased := rfl
@[simp] theorem ofLLBCRegion_erased : ofLLBCRegion .Erased = .erased := rfl
@[simp] theorem ofLLBCRegion_body (id : Nat) : ofLLBCRegion (.Body id) = .body id := rfl

end RegionVar

/-! ## Section 2: Total `DecidableEq` & Substitution on `MiniRust.LLBC` Types -/

section LLBCHelpers

theorem list_mem_sizeOf_lt {α : Type} [SizeOf α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → sizeOf x < sizeOf xs
  | _ :: _, .head _ => by simp_wf; omega
  | _ :: xs, .tail _ h => by have ih := list_mem_sizeOf_lt h; simp_wf; omega

private def beqListMem {α : Type} : (xs ys : List α) → (∀ x ∈ xs, α → Bool) → Bool
  | [], [], _ => true
  | x :: xs, y :: ys, f => f x (.head _) y && beqListMem xs ys (fun z hz => f z (.tail _ hz))
  | _, _, _ => false

private theorem beqListMem_sound {α : Type} :
    ∀ (xs ys : List α) (f : ∀ x ∈ xs, α → Bool),
      (∀ x hx y, f x hx y = true → x = y) → beqListMem xs ys f = true → xs = ys
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h | [], _ :: _, _, _, h => by cases h
  | x :: xs, y :: ys, f, hf, h => by
    simp only [beqListMem, Bool.and_eq_true] at h
    rw [hf x (.head _) y h.1, beqListMem_sound xs ys _ (fun z hz w hw => hf z (.tail _ hz) w hw) h.2]

private theorem beqListMem_refl {α : Type} :
    ∀ (xs : List α) (f : ∀ x ∈ xs, α → Bool),
      (∀ x hx, f x hx x = true) → beqListMem xs xs f = true
  | [], _, _ => rfl
  | x :: xs, f, hf => by
    simp only [beqListMem, Bool.and_eq_true]
    exact ⟨hf x (.head _), beqListMem_refl xs _ (fun z hz => hf z (.tail _ hz))⟩

private def beqOptMem {α : Type} : (a b : Option α) → (∀ x, a = some x → α → Bool) → Bool
  | none, none, _ => true
  | some x, some y, f => f x rfl y
  | _, _, _ => false

private theorem beqOptMem_sound {α : Type} :
    ∀ (a b : Option α) (f : ∀ x, a = some x → α → Bool),
      (∀ x hx y, f x hx y = true → x = y) → beqOptMem a b f = true → a = b
  | none, none, _, _, _ => rfl
  | none, some _, _, _, h | some _, none, _, _, h => by cases h
  | some x, some y, f, hf, h => by rw [hf x rfl y h]

private theorem beqOptMem_refl {α : Type} :
    ∀ (a : Option α) (f : ∀ x, a = some x → α → Bool),
      (∀ x hx, f x hx x = true) → beqOptMem a a f = true
  | none, _, _ => rfl
  | some x, _, hf => hf x rfl

private def decEq_of_beq_lawful {α : Type} (eqB : α → α → Bool)
    (hsound : ∀ a b, eqB a b = true → a = b) (hrefl : ∀ a, eqB a a = true) :
    DecidableEq α := fun a b =>
  if h : eqB a b = true then isTrue (hsound a b h)
  else isFalse (fun heq => h (heq ▸ hrefl a))

instance : DecidableEq MiniRust.LLBC.GlobalReloc := fun a b => by
  cases a; cases b
  rename_i o1 g1 t1 o2 g2 t2
  match decEq o1 o2, decEq g1 g2, decEq t1 t2 with
  | isTrue h1, isTrue h2, isTrue h3 => exact isTrue (by rw [h1, h2, h3])
  | isFalse h1, _, _ => exact isFalse (fun heq => by cases heq; exact h1 rfl)
  | _, isFalse h2, _ => exact isFalse (fun heq => by cases heq; exact h2 rfl)
  | _, _, isFalse h3 => exact isFalse (fun heq => by cases heq; exact h3 rfl)

mutual
  private def llbcRegionEqB : Region → Region → Bool
    | .Static, .Static => true
    | .Var v1, .Var v2 => decide (v1 = v2)
    | .Body i1, .Body i2 => decide (i1 = i2)
    | .Lub t1, .Lub t2 => llbcTyEqB t1 t2
    | .Llo t1, .Llo t2 => llbcTyEqB t1 t2
    | .Intersection x1 y1, .Intersection x2 y2 => llbcRegionEqB x1 x2 && llbcRegionEqB y1 y2
    | .Erased, .Erased => true
    | _, _ => false
  termination_by a => sizeOf a

  private def llbcGenericArgsEqB : GenericArgs → GenericArgs → Bool
    | ⟨ts1, cs1, trs1, rs1⟩, ⟨ts2, cs2, trs2, rs2⟩ =>
      beqListMem ts1 ts2 (fun x hx y =>
        have : sizeOf x < sizeOf (GenericArgs.mk ts1 cs1 trs1 rs1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
        llbcTyEqB x y) &&
      beqListMem cs1 cs2 (fun x hx y =>
        have : sizeOf x < sizeOf (GenericArgs.mk ts1 cs1 trs1 rs1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
        llbcConstEqB x y) &&
      beqListMem trs1 trs2 (fun x hx y =>
        have : sizeOf x < sizeOf (GenericArgs.mk ts1 cs1 trs1 rs1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
        llbcTraitRefEqB x y) &&
      beqListMem rs1 rs2 (fun x hx y =>
        have : sizeOf x < sizeOf (GenericArgs.mk ts1 cs1 trs1 rs1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
        llbcRegionEqB x y)
  termination_by a => sizeOf a

  private def llbcTypeDeclRefEqB : TypeDeclRef → TypeDeclRef → Bool
    | ⟨i1, g1, b1⟩, ⟨i2, g2, b2⟩ => decide (i1 = i2) && llbcGenericArgsEqB g1 g2 && decide (b1 = b2)
  termination_by a => sizeOf a

  private def llbcTraitImplRefEqB : TraitImplRef → TraitImplRef → Bool
    | ⟨i1, g1⟩, ⟨i2, g2⟩ => decide (i1 = i2) && llbcGenericArgsEqB g1 g2
  termination_by a => sizeOf a

  private def llbcTypePatternEqB : TypePattern → TypePattern → Bool
    | .NotNull, .NotNull => true
    | .Range l1 h1, .Range l2 h2 =>
      beqOptMem l1 l2 (fun x hx y =>
        have : sizeOf x < sizeOf (TypePattern.Range l1 h1) := by subst hx; simp_wf; omega
        llbcConstEqB x y) &&
      beqOptMem h1 h2 (fun x hx y =>
        have : sizeOf x < sizeOf (TypePattern.Range l1 h1) := by subst hx; simp_wf; omega
        llbcConstEqB x y)
    | .OrPattern ps1, .OrPattern ps2 =>
      beqListMem ps1 ps2 (fun x hx y =>
        have : sizeOf x < sizeOf (TypePattern.OrPattern ps1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
        llbcTypePatternEqB x y)
    | .Other t1, .Other t2 => decide (t1 = t2)
    | _, _ => false
  termination_by a => sizeOf a

  private def llbcTyEqB : Ty → Ty → Bool
    | .Scalar s1, .Scalar s2 => decide (s1 = s2)
    | .Array e1 l1, .Array e2 l2 => llbcTyEqB e1 e2 && llbcConstEqB l1 l2
    | .Slice e1, .Slice e2 => llbcTyEqB e1 e2
    | .Adt r1, .Adt r2 => llbcTypeDeclRefEqB r1 r2
    | .Ref p1 k1 r1, .Ref p2 k2 r2 => llbcTyEqB p1 p2 && decide (k1 = k2) && llbcRegionEqB r1 r2
    | .RawPtr p1 k1, .RawPtr p2 k2 => llbcTyEqB p1 p2 && decide (k1 = k2)
    | .FnDef f1, .FnDef f2 => llbcFnPtrEqB f1 f2
    | .FnPtr a1 r1 v1 in1 out1 br1 ols1, .FnPtr a2 r2 v2 in2 out2 br2 ols2 =>
      decide (a1 = a2) &&
      beqOptMem r1 r2 (fun x hx y =>
        have : sizeOf x < sizeOf r1 := by subst hx; simp_wf
        llbcTyEqB x y) && decide (v1 = v2) &&
      beqListMem in1 in2 (fun x hx y =>
        have : sizeOf x < sizeOf in1 := list_mem_sizeOf_lt hx
        llbcTyEqB x y) &&
      beqOptMem out1 out2 (fun x hx y =>
        have : sizeOf x < sizeOf out1 := by subst hx; simp_wf
        llbcTyEqB x y) && decide (br1 = br2) &&
      beqListMem ols1 ols2 (fun ⟨x1, x2⟩ hx ⟨y1, y2⟩ =>
        have h1 : sizeOf x1 < sizeOf (x1, x2) := by simp_wf; omega
        have h2 : sizeOf x2 < sizeOf (x1, x2) := by simp_wf; omega
        have h3 : sizeOf (x1, x2) < sizeOf ols1 := list_mem_sizeOf_lt hx
        have : sizeOf x1 < sizeOf ols1 := Nat.lt_trans h1 h3
        have : sizeOf x2 < sizeOf ols1 := Nat.lt_trans h2 h3
        llbcRegionEqB x1 y1 && llbcRegionEqB x2 y2)
    | .DynTrait vt1 as1 cs1 aas1, .DynTrait vt2 as2 cs2 aas2 =>
      decide (vt1 = vt2) &&
      beqListMem as1 as2 (fun ⟨a, b, c, o?⟩ hx y =>
        have h1 : sizeOf o? < sizeOf (a, b, c, o?) := by simp_wf; omega
        have h2 : sizeOf (a, b, c, o?) < sizeOf as1 := list_mem_sizeOf_lt hx
        have hlt : sizeOf o? < sizeOf as1 := Nat.lt_trans h1 h2
        decide (a = y.1) && decide (b = y.2.1) && decide (c = y.2.2.1) &&
        beqOptMem o? y.2.2.2 (fun t ht t' =>
          have h3 : sizeOf t < sizeOf o? := by rw [ht]; simp_wf
          have : sizeOf t < sizeOf as1 := Nat.lt_trans h3 hlt
          llbcTyEqB t t')) &&
      decide (cs1 = cs2) &&
      beqListMem aas1 aas2 (fun x hx y =>
        have hlt : sizeOf x < sizeOf aas1 := list_mem_sizeOf_lt hx
        beqOptMem x y (fun ⟨p1, p2⟩ hp q =>
          have hltp0 : sizeOf (p1, p2) < sizeOf x := by rw [hp]; simp_wf
          have hltp : sizeOf (p1, p2) < sizeOf aas1 := Nat.lt_trans hltp0 hlt
          have hlt1 : sizeOf p1 < sizeOf (p1, p2) := by simp_wf; omega
          have hlt2 : sizeOf p2 < sizeOf (p1, p2) := by simp_wf; omega
          beqListMem p1 q.1 (fun t ht t' =>
            have : sizeOf t < sizeOf aas1 :=
              Nat.lt_trans (list_mem_sizeOf_lt ht) (Nat.lt_trans hlt1 hltp)
            llbcTyEqB t t') &&
          beqListMem p2 q.2 (fun c hc c' =>
            have : sizeOf c < sizeOf aas1 :=
              Nat.lt_trans (list_mem_sizeOf_lt hc) (Nat.lt_trans hlt2 hltp)
            llbcConstEqB c c')))
    | .Pattern b1 p1, .Pattern b2 p2 => llbcTyEqB b1 b2 && llbcTypePatternEqB p1 p2
    | .Never, .Never => true
    | .TypeVar v1, .TypeVar v2 => decide (v1 = v2)
    | .TraitType tr1 id1 g1, .TraitType tr2 id2 g2 =>
      llbcTraitRefEqB tr1 tr2 && decide (id1 = id2) && llbcGenericArgsEqB g1 g2
    | .PtrMetadata p1, .PtrMetadata p2 => llbcTyEqB p1 p2
    | .Error m1, .Error m2 => decide (m1 = m2)
    | _, _ => false
  termination_by a => sizeOf a
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  private def llbcTraitRefKindEqB : TraitRefKind → TraitRefKind → Bool
    | .TraitImpl r1, .TraitImpl r2 => llbcTraitImplRefEqB r1 r2
    | .Clause v1, .Clause v2 => decide (v1 = v2)
    | .ParentClause b1 c1, .ParentClause b2 c2 => llbcTraitRefEqB b1 b2 && decide (c1 = c2)
    | .ItemClause b1 id1 cid1 g1, .ItemClause b2 id2 cid2 g2 =>
      llbcTraitRefEqB b1 b2 && decide (id1 = id2) && decide (cid1 = cid2) && llbcGenericArgsEqB g1 g2
    | .SelfId, .SelfId => true
    | .BuiltinOrAuto n1 ps1 ts1 c1, .BuiltinOrAuto n2 ps2 ts2 c2 =>
      decide (n1 = n2) &&
      beqListMem ps1 ps2 (fun x hx y =>
        have : sizeOf x < sizeOf ps1 := list_mem_sizeOf_lt hx
        llbcTraitRefEqB x y) &&
      beqListMem ts1 ts2 (fun ⟨a1, t1⟩ hx y =>
        have h1 : sizeOf (a1, t1) < sizeOf ts1 := list_mem_sizeOf_lt hx
        have h2 : sizeOf t1 < sizeOf (a1, t1) := by simp_wf; omega
        have : sizeOf t1 < sizeOf ts1 := Nat.lt_trans h2 h1
        decide (a1 = y.1) && llbcTyEqB t1 y.2) && decide (c1 = c2)
    | .Dyn, .Dyn => true
    | .Unknown m1, .Unknown m2 => decide (m1 = m2)
    | _, _ => false
  termination_by a => sizeOf a
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  private def llbcTraitRefEqB : TraitRef → TraitRef → Bool
    | ⟨k1, id1, g1⟩, ⟨k2, id2, g2⟩ => llbcTraitRefKindEqB k1 k2 && decide (id1 = id2) && llbcGenericArgsEqB g1 g2
  termination_by a => sizeOf a

  private def llbcFnIdEqB : FnId → FnId → Bool
    | .Fun i1, .Fun i2 => decide (i1 = i2)
    | .Trait tr1 m1, .Trait tr2 m2 => llbcTraitRefEqB tr1 tr2 && decide (m1 = m2)
    | .Builtin b1, .Builtin b2 => decide (b1 = b2)
    | _, _ => false
  termination_by a => sizeOf a

  private def llbcFnPtrEqB : FnPtr → FnPtr → Bool
    | ⟨k1, g1⟩, ⟨k2, g2⟩ => llbcFnIdEqB k1 k2 && llbcGenericArgsEqB g1 g2
  termination_by a => sizeOf a

  private def llbcConstKindEqB : ConstExprKind → ConstExprKind → Bool
    | .Bool x1, .Bool x2 => decide (x1 = x2)
    | .Integer x1, .Integer x2 => decide (x1 = x2)
    | .Char x1, .Char x2 => decide (x1 = x2)
    | .Float x1, .Float x2 => decide (x1 = x2)
    | .Str x1, .Str x2 => decide (x1 = x2)
    | .ByteStr x1, .ByteStr x2 => decide (x1 = x2)
    | .FnDef x1, .FnDef x2 => llbcFnPtrEqB x1 x2
    | .FnPtr x1, .FnPtr x2 => llbcFnPtrEqB x1 x2
    | .PtrNoProvenance x1, .PtrNoProvenance x2 => decide (x1 = x2)
    | .Var x1, .Var x2 => decide (x1 = x2)
    | .Global i1 g1, .Global i2 g2 => decide (i1 = i2) && llbcGenericArgsEqB g1 g2
    | .SizeOf t1, .SizeOf t2 => llbcTyEqB t1 t2
    | .AlignOf t1, .AlignOf t2 => llbcTyEqB t1 t2
    | .OffsetOf r1 v1 f1, .OffsetOf r2 v2 f2 => llbcTypeDeclRefEqB r1 r2 && decide (v1 = v2) && decide (f1 = f2)
    | .Discriminant r1 v1, .Discriminant r2 v2 => llbcTypeDeclRefEqB r1 r2 && decide (v1 = v2)
    | .RawMemory b1 r1, .RawMemory b2 r2 => decide (b1 = b2) && decide (r1 = r2)
    | .RefGlobal i1 g1, .RefGlobal i2 g2 => decide (i1 = i2) && llbcGenericArgsEqB g1 g2
    | .VTableRef t1, .VTableRef t2 => llbcTraitRefEqB t1 t2
    | .Adt v1 fs1, .Adt v2 fs2 =>
      decide (v1 = v2) && beqListMem fs1 fs2 (fun x hx y =>
        have : sizeOf x < sizeOf (ConstExprKind.Adt v1 fs1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
        llbcConstEqB x y)
    | .Repeat v1 c1, .Repeat v2 c2 => llbcConstEqB v1 v2 && llbcConstEqB c1 c2
    | .Call f1 as1, .Call f2 as2 =>
      llbcFnPtrEqB f1 f2 && beqListMem as1 as2 (fun x hx y =>
        have : sizeOf x < sizeOf (ConstExprKind.Call f1 as1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
        llbcConstEqB x y)
    | .TraitConst t1 c1, .TraitConst t2 c2 => llbcTraitRefEqB t1 t2 && decide (c1 = c2)
    | .Cast i1, .Cast i2 => llbcConstEqB i1 i2
    | .TypeId t1, .TypeId t2 => llbcTyEqB t1 t2
    | .Opaque m1, .Opaque m2 => decide (m1 = m2)
    | _, _ => false
  termination_by a => sizeOf a

  private def llbcConstEqB : ConstExpr → ConstExpr → Bool
    | ⟨k1, t1⟩, ⟨k2, t2⟩ => llbcConstKindEqB k1 k2 && llbcTyEqB t1 t2
  termination_by a => sizeOf a
end

mutual
  private theorem llbcRegionEqB_sound (a b : Region) (h : llbcRegionEqB a b = true) : a = b := by
    rw [llbcRegionEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    · rfl
    · simp only [decide_eq_true_eq] at h; subst h; rfl
    · simp only [decide_eq_true_eq] at h; subst h; rfl
    · rw [llbcTyEqB_sound _ _ h]
    · rw [llbcTyEqB_sound _ _ h]
    · simp only [Bool.and_eq_true] at h
      rw [llbcRegionEqB_sound _ _ h.1, llbcRegionEqB_sound _ _ h.2]
    · rfl
  termination_by sizeOf a

  private theorem llbcGenericArgsEqB_sound (a b : GenericArgs) (h : llbcGenericArgsEqB a b = true) : a = b := by
    cases a with | mk ts1 cs1 trs1 rs1 => cases b with | mk ts2 cs2 trs2 rs2 =>
    simp only [llbcGenericArgsEqB, Bool.and_eq_true] at h
    rw [beqListMem_sound _ _ _ (fun x hx y => by
          have : sizeOf x < sizeOf ts1 := list_mem_sizeOf_lt hx
          exact llbcTyEqB_sound x y) h.1.1.1,
      beqListMem_sound _ _ _ (fun x hx y => by
          have : sizeOf x < sizeOf cs1 := list_mem_sizeOf_lt hx
          exact llbcConstEqB_sound x y) h.1.1.2,
      beqListMem_sound _ _ _ (fun x hx y => by
          have : sizeOf x < sizeOf trs1 := list_mem_sizeOf_lt hx
          exact llbcTraitRefEqB_sound x y) h.1.2,
      beqListMem_sound _ _ _ (fun x hx y => by
          have : sizeOf x < sizeOf rs1 := list_mem_sizeOf_lt hx
          exact llbcRegionEqB_sound x y) h.2]
  termination_by sizeOf a
  decreasing_by
    all_goals (try subst_vars)
    all_goals simp_wf
    all_goals try omega

  private theorem llbcTypeDeclRefEqB_sound (a b : TypeDeclRef) (h : llbcTypeDeclRefEqB a b = true) : a = b := by
    cases a with | mk i1 g1 b1 => cases b with | mk i2 g2 b2 =>
    simp only [llbcTypeDeclRefEqB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, llbcGenericArgsEqB_sound _ _ h.1.2, h.2]
  termination_by sizeOf a

  private theorem llbcTraitImplRefEqB_sound (a b : TraitImplRef) (h : llbcTraitImplRefEqB a b = true) : a = b := by
    cases a with | mk i1 g1 => cases b with | mk i2 g2 =>
    simp only [llbcTraitImplRefEqB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, llbcGenericArgsEqB_sound _ _ h.2]
  termination_by sizeOf a

  private theorem llbcTypePatternEqB_sound (a b : TypePattern) (h : llbcTypePatternEqB a b = true) : a = b := by
    rw [llbcTypePatternEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    · rfl
    · simp only [Bool.and_eq_true] at h
      rw [beqOptMem_sound _ _ _ (fun x _ y => llbcConstEqB_sound x y) h.1,
          beqOptMem_sound _ _ _ (fun x _ y => llbcConstEqB_sound x y) h.2]
    · rw [beqListMem_sound _ _ _ (fun x _ y => llbcTypePatternEqB_sound x y) h]
    · simp only [decide_eq_true_eq] at h; subst h; rfl
  termination_by sizeOf a

  private theorem llbcTyEqB_sound (a b : Ty) (h : llbcTyEqB a b = true) : a = b := by
    rw [llbcTyEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    · simp only [decide_eq_true_eq] at h; subst h; rfl
    · simp only [Bool.and_eq_true] at h; rw [llbcTyEqB_sound _ _ h.1, llbcConstEqB_sound _ _ h.2]
    · rw [llbcTyEqB_sound _ _ h]
    · rw [llbcTypeDeclRefEqB_sound _ _ h]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [llbcTyEqB_sound _ _ h.1.1, h.1.2, llbcRegionEqB_sound _ _ h.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [llbcTyEqB_sound _ _ h.1, h.2]
    · rw [llbcFnPtrEqB_sound _ _ h]
    · rename_i a1 r1 v1 in1 out1 br1 ols1 a2 r2 v2 in2 out2 br2 ols2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨rfl, hr⟩, rfl⟩, hin⟩, hout⟩, rfl⟩, hols⟩
      rw [beqOptMem_sound _ _ _ (fun x hx y => by
            have : sizeOf x < sizeOf r1 := by subst hx; simp_wf
            exact llbcTyEqB_sound x y) hr,
          beqListMem_sound _ _ _ (fun x hx y => by
            have : sizeOf x < sizeOf in1 := list_mem_sizeOf_lt hx
            exact llbcTyEqB_sound x y) hin,
          beqOptMem_sound _ _ _ (fun x hx y => by
            have : sizeOf x < sizeOf out1 := by subst hx; simp_wf
            exact llbcTyEqB_sound x y) hout,
          beqListMem_sound _ _ _ (fun ⟨x1, x2⟩ hx ⟨y1, y2⟩ hw => by
            have h1 : sizeOf x1 < sizeOf (x1, x2) := by simp_wf; omega
            have h2 : sizeOf x2 < sizeOf (x1, x2) := by simp_wf; omega
            have h3 : sizeOf (x1, x2) < sizeOf ols1 := list_mem_sizeOf_lt hx
            have : sizeOf x1 < sizeOf ols1 := Nat.lt_trans h1 h3
            have : sizeOf x2 < sizeOf ols1 := Nat.lt_trans h2 h3
            simp only [Bool.and_eq_true] at hw
            rw [llbcRegionEqB_sound x1 y1 hw.1, llbcRegionEqB_sound x2 y2 hw.2]) hols]
    · rename_i vt1 as1 cs1 aas1 vt2 as2 cs2 aas2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, has⟩, rfl⟩, haas⟩
      rw [beqListMem_sound _ _ _ (fun ⟨t1, a1, sp1, o1⟩ hx ⟨t2, a2, sp2, o2⟩ hw => by
            have h1 : sizeOf o1 < sizeOf (t1, a1, sp1, o1) := by simp_wf; omega
            have h2 : sizeOf (t1, a1, sp1, o1) < sizeOf as1 := list_mem_sizeOf_lt hx
            have hlt : sizeOf o1 < sizeOf as1 := Nat.lt_trans h1 h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            rw [hw.1.1.1, hw.1.1.2, hw.1.2, beqOptMem_sound o1 o2 _ (fun u hu v => by
              have h3 : sizeOf u < sizeOf o1 := by rw [hu]; simp_wf
              have : sizeOf u < sizeOf as1 := Nat.lt_trans h3 hlt
              exact llbcTyEqB_sound u v) hw.2]) has,
          beqListMem_sound _ _ _ (fun x hx y hw =>
            have hlt : sizeOf x < sizeOf aas1 := list_mem_sizeOf_lt hx
            beqOptMem_sound x y _ (fun ⟨ts1, cs1⟩ hp ⟨ts2, cs2⟩ hpp => by
              have hltp0 : sizeOf (ts1, cs1) < sizeOf x := by rw [hp]; simp_wf
              have hltp : sizeOf (ts1, cs1) < sizeOf aas1 := Nat.lt_trans hltp0 hlt
              have hlt1 : sizeOf ts1 < sizeOf (ts1, cs1) := by simp_wf; omega
              have hlt2 : sizeOf cs1 < sizeOf (ts1, cs1) := by simp_wf; omega
              simp only [Bool.and_eq_true] at hpp
              rw [beqListMem_sound ts1 ts2 _ (fun t ht t' => by
                    have : sizeOf t < sizeOf aas1 := Nat.lt_trans (list_mem_sizeOf_lt ht) (Nat.lt_trans hlt1 hltp)
                    exact llbcTyEqB_sound t t') hpp.1,
                  beqListMem_sound cs1 cs2 _ (fun c hc c' => by
                    have : sizeOf c < sizeOf aas1 := Nat.lt_trans (list_mem_sizeOf_lt hc) (Nat.lt_trans hlt2 hltp)
                    exact llbcConstEqB_sound c c') hpp.2]) hw) haas]
    · simp only [Bool.and_eq_true] at h; rw [llbcTyEqB_sound _ _ h.1, llbcTypePatternEqB_sound _ _ h.2]
    · rfl
    · simp only [decide_eq_true_eq] at h; subst h; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [llbcTraitRefEqB_sound _ _ h.1.1, h.1.2, llbcGenericArgsEqB_sound _ _ h.2]
    · rw [llbcTyEqB_sound _ _ h]
    · simp only [decide_eq_true_eq] at h; subst h; rfl
  termination_by sizeOf a
  decreasing_by
    all_goals (try subst_vars)
    all_goals simp_wf
    all_goals try omega

  private theorem llbcTraitRefKindEqB_sound (a b : TraitRefKind) (h : llbcTraitRefKindEqB a b = true) : a = b := by
    rw [llbcTraitRefKindEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    · rw [llbcTraitImplRefEqB_sound _ _ h]
    · simp only [decide_eq_true_eq] at h; subst h; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [llbcTraitRefEqB_sound _ _ h.1, h.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [llbcTraitRefEqB_sound _ _ h.1.1.1, h.1.1.2, h.1.2, llbcGenericArgsEqB_sound _ _ h.2]
    · rfl
    · rename_i b1 ps1 ts1 c1 b2 ps2 ts2 c2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, hps⟩, hts⟩, rfl⟩
      rw [beqListMem_sound _ _ _ (fun x hx y => by
            have : sizeOf x < sizeOf ps1 := list_mem_sizeOf_lt hx
            exact llbcTraitRefEqB_sound x y) hps,
          beqListMem_sound _ _ _ (fun ⟨a1, t1⟩ hx ⟨a2, t2⟩ hw => by
            have h1 : sizeOf t1 < sizeOf (a1, t1) := by simp_wf; omega
            have h2 : sizeOf (a1, t1) < sizeOf ts1 := list_mem_sizeOf_lt hx
            have : sizeOf t1 < sizeOf ts1 := Nat.lt_trans h1 h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            rw [hw.1, llbcTyEqB_sound t1 t2 hw.2]) hts]
    · rfl
    · simp only [decide_eq_true_eq] at h; subst h; rfl
  termination_by sizeOf a
  decreasing_by
    all_goals (try subst_vars)
    all_goals simp_wf
    all_goals try omega

  private theorem llbcTraitRefEqB_sound (a b : TraitRef) (h : llbcTraitRefEqB a b = true) : a = b := by
    cases a with | mk k1 id1 g1 => cases b with | mk k2 id2 g2 =>
    simp only [llbcTraitRefEqB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [llbcTraitRefKindEqB_sound _ _ h.1.1, h.1.2, llbcGenericArgsEqB_sound _ _ h.2]
  termination_by sizeOf a
  decreasing_by
    all_goals (try subst_vars)
    all_goals simp_wf
    all_goals try omega

  private theorem llbcFnIdEqB_sound (a b : FnId) (h : llbcFnIdEqB a b = true) : a = b := by
    rw [llbcFnIdEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    · simp only [decide_eq_true_eq] at h; subst h; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [llbcTraitRefEqB_sound _ _ h.1, h.2]
    · simp only [decide_eq_true_eq] at h; subst h; rfl
  termination_by sizeOf a

  private theorem llbcFnPtrEqB_sound (a b : FnPtr) (h : llbcFnPtrEqB a b = true) : a = b := by
    cases a with | mk k1 g1 => cases b with | mk k2 g2 =>
    simp only [llbcFnPtrEqB, Bool.and_eq_true] at h
    rw [llbcFnIdEqB_sound _ _ h.1, llbcGenericArgsEqB_sound _ _ h.2]
  termination_by sizeOf a

  private theorem llbcConstKindEqB_sound (a b : ConstExprKind) (h : llbcConstKindEqB a b = true) : a = b := by
    rw [llbcConstKindEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · subst h; rfl
    · subst h; rfl
    · subst h; rfl
    · subst h; rfl
    · subst h; rfl
    · subst h; rfl
    · rw [llbcFnPtrEqB_sound _ _ h]
    · rw [llbcFnPtrEqB_sound _ _ h]
    · subst h; rfl
    · subst h; rfl
    · rw [h.1, llbcGenericArgsEqB_sound _ _ h.2]
    · rw [llbcTyEqB_sound _ _ h]
    · rw [llbcTyEqB_sound _ _ h]
    · rw [llbcTypeDeclRefEqB_sound _ _ h.1.1, h.1.2, h.2]
    · rw [llbcTypeDeclRefEqB_sound _ _ h.1, h.2]
    · rw [h.1, h.2]
    · rw [h.1, llbcGenericArgsEqB_sound _ _ h.2]
    · rw [llbcTraitRefEqB_sound _ _ h]
    · rename_i v1 fs1 v2 fs2
      rw [h.1, beqListMem_sound _ _ _ (fun x hx y => by
        have : sizeOf x < sizeOf fs1 := list_mem_sizeOf_lt hx
        exact llbcConstEqB_sound x y) h.2]
    · rw [llbcConstEqB_sound _ _ h.1, llbcConstEqB_sound _ _ h.2]
    · rename_i f1 as1 f2 as2
      rw [llbcFnPtrEqB_sound _ _ h.1, beqListMem_sound _ _ _ (fun x hx y => by
        have : sizeOf x < sizeOf as1 := list_mem_sizeOf_lt hx
        exact llbcConstEqB_sound x y) h.2]
    · rw [llbcTraitRefEqB_sound _ _ h.1, h.2]
    · rw [llbcConstEqB_sound _ _ h]
    · rw [llbcTyEqB_sound _ _ h]
    · subst h; rfl
  termination_by sizeOf a

  private theorem llbcConstEqB_sound (a b : ConstExpr) (h : llbcConstEqB a b = true) : a = b := by
    cases a with | mk k1 t1 => cases b with | mk k2 t2 =>
    simp only [llbcConstEqB, Bool.and_eq_true] at h
    rw [llbcConstKindEqB_sound _ _ h.1, llbcTyEqB_sound _ _ h.2]
  termination_by sizeOf a
end

mutual
  private theorem llbcRegionEqB_refl (a : Region) : llbcRegionEqB a a = true := by
    cases a <;> simp [llbcRegionEqB]
    case Lub => exact llbcTyEqB_refl _
    case Llo => exact llbcTyEqB_refl _
    case Intersection => exact ⟨llbcRegionEqB_refl _, llbcRegionEqB_refl _⟩
  termination_by sizeOf a

  private theorem llbcGenericArgsEqB_refl (a : GenericArgs) : llbcGenericArgsEqB a a = true := by
    rcases a with ⟨ts, cs, trs, rs⟩
    simp [llbcGenericArgsEqB,
      beqListMem_refl ts _ (fun x _ => llbcTyEqB_refl x),
      beqListMem_refl cs _ (fun x _ => llbcConstEqB_refl x),
      beqListMem_refl trs _ (fun x _ => llbcTraitRefEqB_refl x),
      beqListMem_refl rs _ (fun x _ => llbcRegionEqB_refl x)]
  termination_by sizeOf a

  private theorem llbcTypeDeclRefEqB_refl (a : TypeDeclRef) : llbcTypeDeclRefEqB a a = true := by
    rcases a with ⟨_, g, _⟩; simp [llbcTypeDeclRefEqB, llbcGenericArgsEqB_refl g]
  termination_by sizeOf a

  private theorem llbcTraitImplRefEqB_refl (a : TraitImplRef) : llbcTraitImplRefEqB a a = true := by
    rcases a with ⟨_, g⟩; simp [llbcTraitImplRefEqB, llbcGenericArgsEqB_refl g]
  termination_by sizeOf a

  private theorem llbcTypePatternEqB_refl (a : TypePattern) : llbcTypePatternEqB a a = true := by
    cases a <;> simp [llbcTypePatternEqB]
    case Range =>
      exact ⟨beqOptMem_refl _ _ (fun x _ => llbcConstEqB_refl x),
        beqOptMem_refl _ _ (fun x _ => llbcConstEqB_refl x)⟩
    case OrPattern => exact beqListMem_refl _ _ (fun x _ => llbcTypePatternEqB_refl x)
  termination_by sizeOf a

  private theorem llbcTyEqB_refl (a : Ty) : llbcTyEqB a a = true := by
    cases a <;> simp [llbcTyEqB]
    case Array => exact ⟨llbcTyEqB_refl _, llbcConstEqB_refl _⟩
    case Slice => exact llbcTyEqB_refl _
    case Adt => exact llbcTypeDeclRefEqB_refl _
    case Ref => exact ⟨llbcTyEqB_refl _, llbcRegionEqB_refl _⟩
    case RawPtr => exact llbcTyEqB_refl _
    case FnDef => exact llbcFnPtrEqB_refl _
    case FnPtr =>
      rename_i a1 r1 v1 in1 out1 br1 ols1
      refine ⟨⟨⟨beqOptMem_refl r1 _ (fun x hx => ?_),
        beqListMem_refl in1 _ (fun x hx => ?_)⟩,
        beqOptMem_refl out1 _ (fun x hx => ?_)⟩,
        beqListMem_refl ols1 _ (fun ⟨x1, x2⟩ hx => ?_)⟩
      · have : sizeOf x < sizeOf r1 := by subst hx; simp_wf
        exact llbcTyEqB_refl x
      · have : sizeOf x < sizeOf in1 := list_mem_sizeOf_lt hx
        exact llbcTyEqB_refl x
      · have : sizeOf x < sizeOf out1 := by subst hx; simp_wf
        exact llbcTyEqB_refl x
      · have h1 : sizeOf x1 < sizeOf (x1, x2) := by simp_wf; omega
        have h2 : sizeOf x2 < sizeOf (x1, x2) := by simp_wf; omega
        have h3 : sizeOf (x1, x2) < sizeOf ols1 := list_mem_sizeOf_lt hx
        have : sizeOf x1 < sizeOf ols1 := Nat.lt_trans h1 h3
        have : sizeOf x2 < sizeOf ols1 := Nat.lt_trans h2 h3
        simp [llbcRegionEqB_refl x1, llbcRegionEqB_refl x2]
    case DynTrait =>
      rename_i vt1 as1 cs1 aas1
      refine ⟨beqListMem_refl as1 _ (fun ⟨a, b, c, o?⟩ hx => ?_),
        beqListMem_refl aas1 _ (fun x hx => ?_)⟩
      · have h1 : sizeOf o? < sizeOf (a, b, c, o?) := by simp_wf; omega
        have h2 : sizeOf (a, b, c, o?) < sizeOf as1 := list_mem_sizeOf_lt hx
        have hlt : sizeOf o? < sizeOf as1 := Nat.lt_trans h1 h2
        simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
        exact beqOptMem_refl o? _ (fun t ht => by
          have h3 : sizeOf t < sizeOf o? := by rw [ht]; simp_wf
          have : sizeOf t < sizeOf as1 := Nat.lt_trans h3 hlt
          exact llbcTyEqB_refl t)
      · have hlt : sizeOf x < sizeOf aas1 := list_mem_sizeOf_lt hx
        refine beqOptMem_refl x _ (fun ⟨p1, p2⟩ hp => ?_)
        have hltp0 : sizeOf (p1, p2) < sizeOf x := by rw [hp]; simp_wf
        have hltp : sizeOf (p1, p2) < sizeOf aas1 := Nat.lt_trans hltp0 hlt
        have hlt1 : sizeOf p1 < sizeOf (p1, p2) := by simp_wf; omega
        have hlt2 : sizeOf p2 < sizeOf (p1, p2) := by simp_wf; omega
        simp only [Bool.and_eq_true]
        refine ⟨beqListMem_refl p1 _ (fun t ht => ?_), beqListMem_refl p2 _ (fun c hc => ?_)⟩
        · have : sizeOf t < sizeOf aas1 := Nat.lt_trans (list_mem_sizeOf_lt ht) (Nat.lt_trans hlt1 hltp)
          exact llbcTyEqB_refl t
        · have : sizeOf c < sizeOf aas1 := Nat.lt_trans (list_mem_sizeOf_lt hc) (Nat.lt_trans hlt2 hltp)
          exact llbcConstEqB_refl c
    case Pattern => exact ⟨llbcTyEqB_refl _, llbcTypePatternEqB_refl _⟩
    case TraitType => exact ⟨llbcTraitRefEqB_refl _, llbcGenericArgsEqB_refl _⟩
    case PtrMetadata => exact llbcTyEqB_refl _
  termination_by sizeOf a
  decreasing_by
    all_goals (try subst_vars)
    all_goals simp_wf
    all_goals try omega

  private theorem llbcTraitRefKindEqB_refl (a : TraitRefKind) : llbcTraitRefKindEqB a a = true := by
    cases a <;> simp [llbcTraitRefKindEqB]
    case TraitImpl => exact llbcTraitImplRefEqB_refl _
    case ParentClause => exact llbcTraitRefEqB_refl _
    case ItemClause => exact ⟨llbcTraitRefEqB_refl _, llbcGenericArgsEqB_refl _⟩
    case BuiltinOrAuto =>
      rename_i _ ps1 ts1 _
      exact ⟨beqListMem_refl _ _ (fun x hx => by
          have : sizeOf x < sizeOf ps1 := list_mem_sizeOf_lt hx
          exact llbcTraitRefEqB_refl x),
        beqListMem_refl _ _ (fun ⟨a1, t1⟩ hx => by
          have h1 : sizeOf (a1, t1) < sizeOf ts1 := list_mem_sizeOf_lt hx
          have h2 : sizeOf t1 < sizeOf (a1, t1) := by simp_wf; omega
          have : sizeOf t1 < sizeOf ts1 := Nat.lt_trans h2 h1
          simp [llbcTyEqB_refl t1])⟩
  termination_by sizeOf a

  private theorem llbcTraitRefEqB_refl (a : TraitRef) : llbcTraitRefEqB a a = true := by
    rcases a with ⟨k, _, g⟩; simp [llbcTraitRefEqB, llbcTraitRefKindEqB_refl k, llbcGenericArgsEqB_refl g]
  termination_by sizeOf a

  private theorem llbcFnIdEqB_refl (a : FnId) : llbcFnIdEqB a a = true := by
    cases a <;> simp [llbcFnIdEqB]
    exact llbcTraitRefEqB_refl _
  termination_by sizeOf a

  private theorem llbcFnPtrEqB_refl (a : FnPtr) : llbcFnPtrEqB a a = true := by
    rcases a with ⟨k, g⟩; simp [llbcFnPtrEqB, llbcFnIdEqB_refl k, llbcGenericArgsEqB_refl g]
  termination_by sizeOf a

  private theorem llbcConstKindEqB_refl (a : ConstExprKind) : llbcConstKindEqB a a = true := by
    cases a <;> simp [llbcConstKindEqB]
    case FnDef => exact llbcFnPtrEqB_refl _
    case FnPtr => exact llbcFnPtrEqB_refl _
    case Global => exact llbcGenericArgsEqB_refl _
    case SizeOf => exact llbcTyEqB_refl _
    case AlignOf => exact llbcTyEqB_refl _
    case OffsetOf => exact llbcTypeDeclRefEqB_refl _
    case Discriminant => exact llbcTypeDeclRefEqB_refl _
    case RefGlobal => exact llbcGenericArgsEqB_refl _
    case VTableRef => exact llbcTraitRefEqB_refl _
    case Adt => exact beqListMem_refl _ _ (fun x _ => llbcConstEqB_refl x)
    case Repeat => exact ⟨llbcConstEqB_refl _, llbcConstEqB_refl _⟩
    case Call => exact ⟨llbcFnPtrEqB_refl _, beqListMem_refl _ _ (fun x _ => llbcConstEqB_refl x)⟩
    case TraitConst => exact llbcTraitRefEqB_refl _
    case Cast => exact llbcConstEqB_refl _
    case TypeId => exact llbcTyEqB_refl _
  termination_by sizeOf a

  private theorem llbcConstEqB_refl (a : ConstExpr) : llbcConstEqB a a = true := by
    rcases a with ⟨k, t⟩; simp [llbcConstEqB, llbcConstKindEqB_refl k, llbcTyEqB_refl t]
  termination_by sizeOf a
end

instance : DecidableEq MiniRust.LLBC.Reg.Region := decEq_of_beq_lawful llbcRegionEqB llbcRegionEqB_sound llbcRegionEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.GenericArgs := decEq_of_beq_lawful llbcGenericArgsEqB llbcGenericArgsEqB_sound llbcGenericArgsEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.TypeDeclRef := decEq_of_beq_lawful llbcTypeDeclRefEqB llbcTypeDeclRefEqB_sound llbcTypeDeclRefEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.TraitImplRef := decEq_of_beq_lawful llbcTraitImplRefEqB llbcTraitImplRefEqB_sound llbcTraitImplRefEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.TypePattern := decEq_of_beq_lawful llbcTypePatternEqB llbcTypePatternEqB_sound llbcTypePatternEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.Ty := decEq_of_beq_lawful llbcTyEqB llbcTyEqB_sound llbcTyEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.TraitRefKind := decEq_of_beq_lawful llbcTraitRefKindEqB llbcTraitRefKindEqB_sound llbcTraitRefKindEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.TraitRef := decEq_of_beq_lawful llbcTraitRefEqB llbcTraitRefEqB_sound llbcTraitRefEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.FnId := decEq_of_beq_lawful llbcFnIdEqB llbcFnIdEqB_sound llbcFnIdEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.FnPtr := decEq_of_beq_lawful llbcFnPtrEqB llbcFnPtrEqB_sound llbcFnPtrEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.ConstExprKind := decEq_of_beq_lawful llbcConstKindEqB llbcConstKindEqB_sound llbcConstKindEqB_refl
instance : DecidableEq MiniRust.LLBC.Reg.ConstExpr := decEq_of_beq_lawful llbcConstEqB llbcConstEqB_sound llbcConstEqB_refl

private def decEq_of_retract {α β : Type} [DecidableEq β] (f : α → β) (g : β → α)
    (h : ∀ x, g (f x) = x) : DecidableEq α := fun a b =>
  match decEq (f a) (f b) with
  | isTrue hfb => isTrue (by rw [← h a, ← h b, hfb])
  | isFalse hne => isFalse (fun heq => hne (congrArg f heq))

mutual
  private def liftTcbGenericArgs : _root_.MiniRust.LLBC.GenericArgs → GenericArgs
    | { types, constGenerics, traitRefs } =>
      { types := liftTcbTyList types
        constGenerics := liftTcbConstList constGenerics
        traitRefs := liftTcbTraitRefList traitRefs
        regions := [] }

  private def liftTcbTyList : List _root_.MiniRust.LLBC.Ty → List Ty
    | [] => []
    | x :: xs => liftTcbTy x :: liftTcbTyList xs

  private def liftTcbOptTy : Option _root_.MiniRust.LLBC.Ty → Option Ty
    | none => none
    | some x => some (liftTcbTy x)

  private def liftTcbConstList : List _root_.MiniRust.LLBC.ConstExpr → List ConstExpr
    | [] => []
    | x :: xs => liftTcbConst x :: liftTcbConstList xs

  private def liftTcbOptConst : Option _root_.MiniRust.LLBC.ConstExpr → Option ConstExpr
    | none => none
    | some x => some (liftTcbConst x)

  private def liftTcbTraitRefList : List _root_.MiniRust.LLBC.TraitRef → List TraitRef
    | [] => []
    | x :: xs => liftTcbTraitRef x :: liftTcbTraitRefList xs

  private def liftTcbAssocTyList :
      List (AssocTypeId × _root_.MiniRust.LLBC.Ty) → List (AssocTypeId × Ty)
    | [] => []
    | (id, t) :: xs => (id, liftTcbTy t) :: liftTcbAssocTyList xs

  private def liftTcbAssocTypes :
      List (TraitDeclId × AssocTypeId × List TraitClauseId × Option _root_.MiniRust.LLBC.Ty) →
      List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty)
    | [] => []
    | (tid, aid, cids, y?) :: xs => (tid, aid, cids, liftTcbOptTy y?) :: liftTcbAssocTypes xs

  private def liftTcbAssocTraitArgs :
      List (Option (List _root_.MiniRust.LLBC.Ty × List _root_.MiniRust.LLBC.ConstExpr)) →
      List (Option (List Ty × List ConstExpr))
    | [] => []
    | none :: xs => none :: liftTcbAssocTraitArgs xs
    | some (ts, cs) :: xs => some (liftTcbTyList ts, liftTcbConstList cs) :: liftTcbAssocTraitArgs xs

  private def liftTcbTypeDeclRef : _root_.MiniRust.LLBC.TypeDeclRef → TypeDeclRef
    | { id, generics, builtin } =>
      { id := id, generics := liftTcbGenericArgs generics, builtin := builtin }

  private def liftTcbTraitImplRef : _root_.MiniRust.LLBC.TraitImplRef → TraitImplRef
    | { id, generics } =>
      { id := id, generics := liftTcbGenericArgs generics }

  private def liftTcbPatternList : List _root_.MiniRust.LLBC.TypePattern → List TypePattern
    | [] => []
    | x :: xs => liftTcbPattern x :: liftTcbPatternList xs

  private def liftTcbPattern : _root_.MiniRust.LLBC.TypePattern → TypePattern
    | .NotNull => .NotNull
    | .Range lo hi => .Range (liftTcbOptConst lo) (liftTcbOptConst hi)
    | .OrPattern ps => .OrPattern (liftTcbPatternList ps)
    | .Other tag => .Other tag

  private def liftTcbTy : _root_.MiniRust.LLBC.Ty → Ty
    | .Scalar s => .Scalar s
    | .Array elem len => .Array (liftTcbTy elem) (liftTcbConst len)
    | .Slice elem => .Slice (liftTcbTy elem)
    | .Adt ref => .Adt (liftTcbTypeDeclRef ref)
    | .Ref pointee kind => .Ref (liftTcbTy pointee) kind .Erased
    | .RawPtr pointee kind => .RawPtr (liftTcbTy pointee) kind
    | .FnDef fp => .FnDef (liftTcbFnPtr fp)
    | .FnPtr abi recvTy? isVariadic inputs output? boundRegions =>
      .FnPtr abi (liftTcbOptTy recvTy?) isVariadic (liftTcbTyList inputs) (liftTcbOptTy output?) boundRegions []
    | .DynTrait vtableTraitId assocTypes clauseTraitIds assocTraitArgs =>
      .DynTrait vtableTraitId (liftTcbAssocTypes assocTypes) clauseTraitIds (liftTcbAssocTraitArgs assocTraitArgs)
    | .Pattern base pat => .Pattern (liftTcbTy base) (liftTcbPattern pat)
    | .Never => .Never
    | .TypeVar v => .TypeVar v
    | .TraitType tr aid g => .TraitType (liftTcbTraitRef tr) aid (liftTcbGenericArgs g)
    | .PtrMetadata p => .PtrMetadata (liftTcbTy p)
    | .Error msg => .Error msg

  private def liftTcbTraitRefKind : _root_.MiniRust.LLBC.TraitRefKind → TraitRefKind
    | .TraitImpl ref => .TraitImpl (liftTcbTraitImplRef ref)
    | .Clause v => .Clause v
    | .ParentClause base cid => .ParentClause (liftTcbTraitRef base) cid
    | .ItemClause base aid cid g => .ItemClause (liftTcbTraitRef base) aid cid (liftTcbGenericArgs g)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c => .BuiltinOrAuto b (liftTcbTraitRefList ps) (liftTcbAssocTyList ts) c
    | .Dyn => .Dyn
    | .Unknown msg => .Unknown msg

  private def liftTcbTraitRef : _root_.MiniRust.LLBC.TraitRef → TraitRef
    | { kind, traitDeclId, traitGenerics } =>
      { kind := liftTcbTraitRefKind kind
        traitDeclId := traitDeclId
        traitGenerics := liftTcbGenericArgs traitGenerics }

  private def liftTcbFnId : _root_.MiniRust.LLBC.FnId → FnId
    | .Fun id => .Fun id
    | .Trait tr mid => .Trait (liftTcbTraitRef tr) mid
    | .Builtin id => .Builtin id

  private def liftTcbFnPtr : _root_.MiniRust.LLBC.FnPtr → FnPtr
    | { kind, generics } =>
      { kind := liftTcbFnId kind, generics := liftTcbGenericArgs generics }

  private def liftTcbConstKind : _root_.MiniRust.LLBC.ConstExprKind → ConstExprKind
    | .Bool b => .Bool b
    | .Integer v => .Integer v
    | .Char c => .Char c
    | .Float s => .Float s
    | .Str s => .Str s
    | .ByteStr bs => .ByteStr bs
    | .FnDef fp => .FnDef (liftTcbFnPtr fp)
    | .FnPtr fp => .FnPtr (liftTcbFnPtr fp)
    | .PtrNoProvenance addr => .PtrNoProvenance addr
    | .Var v => .Var v
    | .Global id g => .Global id (liftTcbGenericArgs g)
    | .SizeOf ty => .SizeOf (liftTcbTy ty)
    | .AlignOf ty => .AlignOf (liftTcbTy ty)
    | .OffsetOf tref v f => .OffsetOf (liftTcbTypeDeclRef tref) v f
    | .Discriminant tref v => .Discriminant (liftTcbTypeDeclRef tref) v
    | .RawMemory bs rels => .RawMemory bs rels
    | .RefGlobal gid g => .RefGlobal gid (liftTcbGenericArgs g)
    | .VTableRef tr => .VTableRef (liftTcbTraitRef tr)
    | .Adt vid fs => .Adt vid (liftTcbConstList fs)
    | .Repeat v c => .Repeat (liftTcbConst v) (liftTcbConst c)
    | .Call fp args => .Call (liftTcbFnPtr fp) (liftTcbConstList args)
    | .TraitConst tr cid => .TraitConst (liftTcbTraitRef tr) cid
    | .Cast inner => .Cast (liftTcbConst inner)
    | .TypeId ty => .TypeId (liftTcbTy ty)
    | .Opaque msg => .Opaque msg

  private def liftTcbConst : _root_.MiniRust.LLBC.ConstExpr → ConstExpr
    | { kind, ty } =>
      { kind := liftTcbConstKind kind, ty := liftTcbTy ty }
end

mutual
  private theorem erase_liftTcbGenericArgs :
      ∀ g, eraseGenericArgs (liftTcbGenericArgs g) = g
    | ⟨ts, cs, trs⟩ => by
      simp [liftTcbGenericArgs, eraseGenericArgs,
        erase_liftTcbTyList ts, erase_liftTcbConstList cs, erase_liftTcbTraitRefList trs]

  private theorem erase_liftTcbTyList :
      ∀ xs, eraseTyList (liftTcbTyList xs) = xs
    | [] => rfl
    | x :: xs => by simp [liftTcbTyList, eraseTyList, erase_liftTcbTy x, erase_liftTcbTyList xs]

  private theorem erase_liftTcbOptTy :
      ∀ o, eraseOptTy (liftTcbOptTy o) = o
    | none => rfl
    | some x => by simp [liftTcbOptTy, eraseOptTy, erase_liftTcbTy x]

  private theorem erase_liftTcbConstList :
      ∀ xs, eraseConstList (liftTcbConstList xs) = xs
    | [] => rfl
    | x :: xs => by simp [liftTcbConstList, eraseConstList, erase_liftTcbConst x, erase_liftTcbConstList xs]

  private theorem erase_liftTcbOptConst :
      ∀ o, eraseOptConst (liftTcbOptConst o) = o
    | none => rfl
    | some x => by simp [liftTcbOptConst, eraseOptConst, erase_liftTcbConst x]

  private theorem erase_liftTcbTraitRefList :
      ∀ xs, eraseTraitRefList (liftTcbTraitRefList xs) = xs
    | [] => rfl
    | x :: xs => by simp [liftTcbTraitRefList, eraseTraitRefList, erase_liftTcbTraitRef x, erase_liftTcbTraitRefList xs]

  private theorem erase_liftTcbAssocTyList :
      ∀ xs, eraseAssocTyList (liftTcbAssocTyList xs) = xs
    | [] => rfl
    | (id, t) :: xs => by simp [liftTcbAssocTyList, eraseAssocTyList, erase_liftTcbTy t, erase_liftTcbAssocTyList xs]

  private theorem erase_liftTcbAssocTypes :
      ∀ xs, eraseAssocTypes (liftTcbAssocTypes xs) = xs
    | [] => rfl
    | (tid, aid, cids, y?) :: xs => by
      simp [liftTcbAssocTypes, eraseAssocTypes, erase_liftTcbOptTy y?, erase_liftTcbAssocTypes xs]

  private theorem erase_liftTcbAssocTraitArgs :
      ∀ xs, eraseAssocTraitArgs (liftTcbAssocTraitArgs xs) = xs
    | [] => rfl
    | none :: xs => by simp [liftTcbAssocTraitArgs, eraseAssocTraitArgs, erase_liftTcbAssocTraitArgs xs]
    | some (ts, cs) :: xs => by
      simp [liftTcbAssocTraitArgs, eraseAssocTraitArgs, erase_liftTcbTyList ts, erase_liftTcbConstList cs,
        erase_liftTcbAssocTraitArgs xs]

  private theorem erase_liftTcbTypeDeclRef :
      ∀ r, eraseTypeDeclRef (liftTcbTypeDeclRef r) = r
    | ⟨_, g, _⟩ => by simp [liftTcbTypeDeclRef, eraseTypeDeclRef, erase_liftTcbGenericArgs g]

  private theorem erase_liftTcbTraitImplRef :
      ∀ r, eraseTraitImplRef (liftTcbTraitImplRef r) = r
    | ⟨_, g⟩ => by simp [liftTcbTraitImplRef, eraseTraitImplRef, erase_liftTcbGenericArgs g]

  private theorem erase_liftTcbPatternList :
      ∀ xs, erasePatternList (liftTcbPatternList xs) = xs
    | [] => rfl
    | x :: xs => by simp [liftTcbPatternList, erasePatternList, erase_liftTcbPattern x, erase_liftTcbPatternList xs]

  private theorem erase_liftTcbPattern :
      ∀ p, erasePattern (liftTcbPattern p) = p
    | .NotNull => rfl
    | .Range lo hi => by simp [liftTcbPattern, erasePattern, erase_liftTcbOptConst lo, erase_liftTcbOptConst hi]
    | .OrPattern ps => by simp [liftTcbPattern, erasePattern, erase_liftTcbPatternList ps]
    | .Other _ => rfl

  private theorem erase_liftTcbTy :
      ∀ t, eraseTy (liftTcbTy t) = t
    | .Scalar _ | .Never | .TypeVar _ | .Error _ => rfl
    | .Array e l => by simp [liftTcbTy, eraseTy, erase_liftTcbTy e, erase_liftTcbConst l]
    | .Slice e => by simp [liftTcbTy, eraseTy, erase_liftTcbTy e]
    | .Adt r => by simp [liftTcbTy, eraseTy, erase_liftTcbTypeDeclRef r]
    | .Ref p _ => by simp [liftTcbTy, eraseTy, erase_liftTcbTy p]
    | .RawPtr p _ => by simp [liftTcbTy, eraseTy, erase_liftTcbTy p]
    | .FnDef fp => by simp [liftTcbTy, eraseTy, erase_liftTcbFnPtr fp]
    | .FnPtr _ r _ ins out? _ => by
      simp [liftTcbTy, eraseTy, erase_liftTcbOptTy r, erase_liftTcbTyList ins, erase_liftTcbOptTy out?]
    | .DynTrait _ as1 _ aas1 => by
      simp [liftTcbTy, eraseTy, erase_liftTcbAssocTypes as1, erase_liftTcbAssocTraitArgs aas1]
    | .Pattern b p => by simp [liftTcbTy, eraseTy, erase_liftTcbTy b, erase_liftTcbPattern p]
    | .TraitType tr _ g => by simp [liftTcbTy, eraseTy, erase_liftTcbTraitRef tr, erase_liftTcbGenericArgs g]
    | .PtrMetadata p => by simp [liftTcbTy, eraseTy, erase_liftTcbTy p]

  private theorem erase_liftTcbTraitRefKind :
      ∀ k, eraseTraitRefKind (liftTcbTraitRefKind k) = k
    | .Clause _ | .SelfId | .Dyn | .Unknown _ => rfl
    | .TraitImpl r => by simp [liftTcbTraitRefKind, eraseTraitRefKind, erase_liftTcbTraitImplRef r]
    | .ParentClause b _ => by simp [liftTcbTraitRefKind, eraseTraitRefKind, erase_liftTcbTraitRef b]
    | .ItemClause b _ _ g => by simp [liftTcbTraitRefKind, eraseTraitRefKind, erase_liftTcbTraitRef b, erase_liftTcbGenericArgs g]
    | .BuiltinOrAuto _ ps ts _ => by
      simp [liftTcbTraitRefKind, eraseTraitRefKind, erase_liftTcbTraitRefList ps, erase_liftTcbAssocTyList ts]

  private theorem erase_liftTcbTraitRef :
      ∀ tr, eraseTraitRef (liftTcbTraitRef tr) = tr
    | ⟨k, _, g⟩ => by simp [liftTcbTraitRef, eraseTraitRef, erase_liftTcbTraitRefKind k, erase_liftTcbGenericArgs g]

  private theorem erase_liftTcbFnId :
      ∀ id, eraseFnId (liftTcbFnId id) = id
    | .Fun _ | .Builtin _ => rfl
    | .Trait tr _ => by simp [liftTcbFnId, eraseFnId, erase_liftTcbTraitRef tr]

  private theorem erase_liftTcbFnPtr :
      ∀ fp, eraseFnPtr (liftTcbFnPtr fp) = fp
    | ⟨k, g⟩ => by simp [liftTcbFnPtr, eraseFnPtr, erase_liftTcbFnId k, erase_liftTcbGenericArgs g]

  private theorem erase_liftTcbConstKind :
      ∀ k, eraseConstKind (liftTcbConstKind k) = k
    | .Bool _ | .Integer _ | .Char _ | .Float _ | .Str _ | .ByteStr _
    | .PtrNoProvenance _ | .Var _ | .RawMemory _ _ | .Opaque _ => rfl
    | .FnDef fp => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbFnPtr fp]
    | .FnPtr fp => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbFnPtr fp]
    | .Global _ g => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbGenericArgs g]
    | .SizeOf t => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbTy t]
    | .AlignOf t => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbTy t]
    | .OffsetOf r _ _ => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbTypeDeclRef r]
    | .Discriminant r _ => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbTypeDeclRef r]
    | .RefGlobal _ g => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbGenericArgs g]
    | .VTableRef tr => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbTraitRef tr]
    | .Adt _ fs => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbConstList fs]
    | .Repeat v c => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbConst v, erase_liftTcbConst c]
    | .Call fp args => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbFnPtr fp, erase_liftTcbConstList args]
    | .TraitConst tr _ => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbTraitRef tr]
    | .Cast i => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbConst i]
    | .TypeId t => by simp [liftTcbConstKind, eraseConstKind, erase_liftTcbTy t]

  private theorem erase_liftTcbConst :
      ∀ c, eraseConst (liftTcbConst c) = c
    | ⟨k, t⟩ => by simp [liftTcbConst, eraseConst, erase_liftTcbConstKind k, erase_liftTcbTy t]
end

instance : DecidableEq _root_.MiniRust.LLBC.GenericArgs := decEq_of_retract liftTcbGenericArgs eraseGenericArgs erase_liftTcbGenericArgs
instance : DecidableEq _root_.MiniRust.LLBC.TypeDeclRef := decEq_of_retract liftTcbTypeDeclRef eraseTypeDeclRef erase_liftTcbTypeDeclRef
instance : DecidableEq _root_.MiniRust.LLBC.TraitImplRef := decEq_of_retract liftTcbTraitImplRef eraseTraitImplRef erase_liftTcbTraitImplRef
instance : DecidableEq _root_.MiniRust.LLBC.TypePattern := decEq_of_retract liftTcbPattern erasePattern erase_liftTcbPattern
instance : DecidableEq _root_.MiniRust.LLBC.Ty := decEq_of_retract liftTcbTy eraseTy erase_liftTcbTy
instance : DecidableEq _root_.MiniRust.LLBC.TraitRefKind := decEq_of_retract liftTcbTraitRefKind eraseTraitRefKind erase_liftTcbTraitRefKind
instance : DecidableEq _root_.MiniRust.LLBC.TraitRef := decEq_of_retract liftTcbTraitRef eraseTraitRef erase_liftTcbTraitRef
instance : DecidableEq _root_.MiniRust.LLBC.FnId := decEq_of_retract liftTcbFnId eraseFnId erase_liftTcbFnId
instance : DecidableEq _root_.MiniRust.LLBC.FnPtr := decEq_of_retract liftTcbFnPtr eraseFnPtr erase_liftTcbFnPtr
instance : DecidableEq _root_.MiniRust.LLBC.ConstExprKind := decEq_of_retract liftTcbConstKind eraseConstKind erase_liftTcbConstKind
instance : DecidableEq _root_.MiniRust.LLBC.ConstExpr := decEq_of_retract liftTcbConst eraseConst erase_liftTcbConst

private def mapOptMem {α β : Type} (o : Option α) (f : ∀ x, o = some x → β) : Option β :=
  match o with | none => none | some x => some (f x rfl)

mutual
  /-- Shift non-free De Bruijn region depths `≥ cutoff` up by `delta`. -/
  def shiftLLBCRegionDepth (delta cutoff : Nat) : Region → Region
    | .Var v => if !v.isFree && v.depth >= cutoff then .Var { v with depth := v.depth + delta } else .Var v
    | .Lub ty => .Lub (shiftLLBCTyRegionDepth delta cutoff ty)
    | .Llo ty => .Llo (shiftLLBCTyRegionDepth delta cutoff ty)
    | .Intersection r1 r2 => .Intersection (shiftLLBCRegionDepth delta cutoff r1) (shiftLLBCRegionDepth delta cutoff r2)
    | r => r
  termination_by r => sizeOf r
  def shiftLLBCGenericArgsRegionDepth (delta cutoff : Nat) : GenericArgs → GenericArgs
    | ⟨ts, cs, trs, rs⟩ =>
      ⟨ts.attach.map (fun ⟨t, ht⟩ => have := list_mem_sizeOf_lt ht; shiftLLBCTyRegionDepth delta cutoff t),
       cs.attach.map (fun ⟨c, hc⟩ => have := list_mem_sizeOf_lt hc; shiftLLBCConstRegionDepth delta cutoff c),
       trs.attach.map (fun ⟨tr, htr⟩ => have := list_mem_sizeOf_lt htr; shiftLLBCTraitRefRegionDepth delta cutoff tr),
       rs.attach.map (fun ⟨r, hr⟩ => have := list_mem_sizeOf_lt hr; shiftLLBCRegionDepth delta cutoff r)⟩
  termination_by g => sizeOf g
  decreasing_by all_goals simp_wf; all_goals try omega
  def shiftLLBCPatternRegionDepth (delta cutoff : Nat) : TypePattern → TypePattern
    | .Range lo hi => .Range
      (mapOptMem lo fun c hc => have : sizeOf c < sizeOf lo := (by subst hc; simp_wf)
        shiftLLBCConstRegionDepth delta cutoff c)
      (mapOptMem hi fun c hc => have : sizeOf c < sizeOf hi := (by subst hc; simp_wf)
        shiftLLBCConstRegionDepth delta cutoff c)
    | .OrPattern ps => .OrPattern (ps.attach.map fun ⟨p, hp⟩ => have := list_mem_sizeOf_lt hp; shiftLLBCPatternRegionDepth delta cutoff p)
    | p => p
  termination_by p => sizeOf p
  decreasing_by all_goals simp_wf; all_goals try omega
  def shiftLLBCTyRegionDepth (delta cutoff : Nat) : Ty → Ty
    | .Array e l => .Array (shiftLLBCTyRegionDepth delta cutoff e) (shiftLLBCConstRegionDepth delta cutoff l)
    | .Slice e => .Slice (shiftLLBCTyRegionDepth delta cutoff e)
    | .Adt ⟨id, g, b⟩ => .Adt ⟨id, shiftLLBCGenericArgsRegionDepth delta cutoff g, b⟩
    | .Ref p k r => .Ref (shiftLLBCTyRegionDepth delta cutoff p) k (shiftLLBCRegionDepth delta cutoff r)
    | .RawPtr p k => .RawPtr (shiftLLBCTyRegionDepth delta cutoff p) k
    | .FnDef ⟨k, g⟩ => .FnDef ⟨shiftLLBCFnIdRegionDepth delta cutoff k, shiftLLBCGenericArgsRegionDepth delta cutoff g⟩
    | .FnPtr abi r v ins out? br ols =>
      let ic := if br > 0 then cutoff + 1 else cutoff
      .FnPtr abi (mapOptMem r fun ty hty => have : sizeOf ty < sizeOf r := (by subst hty; simp_wf); shiftLLBCTyRegionDepth delta ic ty) v
        (ins.attach.map fun ⟨ty, hty⟩ => have := list_mem_sizeOf_lt hty; shiftLLBCTyRegionDepth delta ic ty)
        (mapOptMem out? fun ty hty => have : sizeOf ty < sizeOf out? := (by subst hty; simp_wf); shiftLLBCTyRegionDepth delta ic ty) br
        (ols.attach.map fun ⟨⟨p1, p2⟩, hp⟩ => have := list_mem_sizeOf_lt hp; have : sizeOf p1 < sizeOf (p1, p2) := (by simp_wf; omega)
          have : sizeOf p2 < sizeOf (p1, p2) := (by simp_wf; omega); (shiftLLBCRegionDepth delta ic p1, shiftLLBCRegionDepth delta ic p2))
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid
        (assocs.attach.map fun ⟨⟨a, b, c, o?⟩, he⟩ =>
          have h1 : sizeOf o? < sizeOf (a, b, c, o?) := (by simp_wf; omega)
          have hlt := Nat.lt_trans h1 (list_mem_sizeOf_lt he)
          (a, b, c, mapOptMem o? fun ty hty => have h3 : sizeOf ty < sizeOf o? := (by rw [hty]; simp_wf)
            have : sizeOf ty < sizeOf assocs := Nat.lt_trans h3 hlt; shiftLLBCTyRegionDepth delta cutoff ty)) cs
        (aargs.attach.map fun ⟨p?, hp⟩ => have hlt := list_mem_sizeOf_lt hp
          mapOptMem p? fun ⟨p1, p2⟩ hpr =>
            have hltp := Nat.lt_trans (by rw [hpr]; simp_wf : sizeOf (p1, p2) < sizeOf p?) hlt
            have hlt1 : sizeOf p1 < sizeOf (p1, p2) := (by simp_wf; omega)
            have hlt2 : sizeOf p2 < sizeOf (p1, p2) := (by simp_wf; omega)
            (p1.attach.map fun ⟨ty, hty⟩ => have : sizeOf ty < sizeOf aargs := Nat.lt_trans (list_mem_sizeOf_lt hty) (Nat.lt_trans hlt1 hltp); shiftLLBCTyRegionDepth delta cutoff ty,
             p2.attach.map fun ⟨c, hc⟩ => have : sizeOf c < sizeOf aargs := Nat.lt_trans (list_mem_sizeOf_lt hc) (Nat.lt_trans hlt2 hltp); shiftLLBCConstRegionDepth delta cutoff c))
    | .Pattern b p => .Pattern (shiftLLBCTyRegionDepth delta cutoff b) (shiftLLBCPatternRegionDepth delta cutoff p)
    | .TraitType tr aid g => .TraitType (shiftLLBCTraitRefRegionDepth delta cutoff tr) aid (shiftLLBCGenericArgsRegionDepth delta cutoff g)
    | .PtrMetadata p => .PtrMetadata (shiftLLBCTyRegionDepth delta cutoff p)
    | ty => ty
  termination_by ty => sizeOf ty
  decreasing_by all_goals simp_wf; all_goals try omega
  def shiftLLBCTraitRefKindRegionDepth (delta cutoff : Nat) : TraitRefKind → TraitRefKind
    | .TraitImpl ⟨id, g⟩ => .TraitImpl ⟨id, shiftLLBCGenericArgsRegionDepth delta cutoff g⟩
    | .ParentClause b cid => .ParentClause (shiftLLBCTraitRefRegionDepth delta cutoff b) cid
    | .ItemClause b aid cid g => .ItemClause (shiftLLBCTraitRefRegionDepth delta cutoff b) aid cid (shiftLLBCGenericArgsRegionDepth delta cutoff g)
    | .BuiltinOrAuto b ps ts c => .BuiltinOrAuto b
      (ps.attach.map fun ⟨tr, htr⟩ => have := list_mem_sizeOf_lt htr; shiftLLBCTraitRefRegionDepth delta cutoff tr)
      (ts.attach.map fun ⟨⟨aid, t⟩, ht⟩ => have := list_mem_sizeOf_lt ht; have : sizeOf t < sizeOf (aid, t) := (by simp_wf; omega)
        (aid, shiftLLBCTyRegionDepth delta cutoff t)) c
    | k => k
  termination_by k => sizeOf k
  decreasing_by all_goals simp_wf; all_goals try omega
  def shiftLLBCTraitRefRegionDepth (delta cutoff : Nat) : TraitRef → TraitRef
    | ⟨k, tid, tg⟩ => ⟨shiftLLBCTraitRefKindRegionDepth delta cutoff k, tid, shiftLLBCGenericArgsRegionDepth delta cutoff tg⟩
  termination_by tr => sizeOf tr
  def shiftLLBCFnIdRegionDepth (delta cutoff : Nat) : FnId → FnId
    | .Trait tr mid => .Trait (shiftLLBCTraitRefRegionDepth delta cutoff tr) mid
    | fid => fid
  termination_by fid => sizeOf fid
  def shiftLLBCConstKindRegionDepth (delta cutoff : Nat) : ConstExprKind → ConstExprKind
    | .FnDef ⟨fk, g⟩ => .FnDef ⟨shiftLLBCFnIdRegionDepth delta cutoff fk, shiftLLBCGenericArgsRegionDepth delta cutoff g⟩
    | .FnPtr ⟨fk, g⟩ => .FnPtr ⟨shiftLLBCFnIdRegionDepth delta cutoff fk, shiftLLBCGenericArgsRegionDepth delta cutoff g⟩
    | .Global id g => .Global id (shiftLLBCGenericArgsRegionDepth delta cutoff g)
    | .SizeOf t => .SizeOf (shiftLLBCTyRegionDepth delta cutoff t)
    | .AlignOf t => .AlignOf (shiftLLBCTyRegionDepth delta cutoff t)
    | .OffsetOf ⟨id, g, b⟩ v fld => .OffsetOf ⟨id, shiftLLBCGenericArgsRegionDepth delta cutoff g, b⟩ v fld
    | .Discriminant ⟨id, g, b⟩ v => .Discriminant ⟨id, shiftLLBCGenericArgsRegionDepth delta cutoff g, b⟩ v
    | .RefGlobal id g => .RefGlobal id (shiftLLBCGenericArgsRegionDepth delta cutoff g)
    | .VTableRef tr => .VTableRef (shiftLLBCTraitRefRegionDepth delta cutoff tr)
    | .Adt vid fs => .Adt vid (fs.attach.map fun ⟨c, hc⟩ => have := list_mem_sizeOf_lt hc; shiftLLBCConstRegionDepth delta cutoff c)
    | .Repeat v cnt => .Repeat (shiftLLBCConstRegionDepth delta cutoff v) (shiftLLBCConstRegionDepth delta cutoff cnt)
    | .Call ⟨fk, g⟩ args => .Call ⟨shiftLLBCFnIdRegionDepth delta cutoff fk, shiftLLBCGenericArgsRegionDepth delta cutoff g⟩
      (args.attach.map fun ⟨c, hc⟩ => have := list_mem_sizeOf_lt hc; shiftLLBCConstRegionDepth delta cutoff c)
    | .TraitConst tr cid => .TraitConst (shiftLLBCTraitRefRegionDepth delta cutoff tr) cid
    | .Cast inner => .Cast (shiftLLBCConstRegionDepth delta cutoff inner)
    | .TypeId t => .TypeId (shiftLLBCTyRegionDepth delta cutoff t)
    | k => k
  termination_by k => sizeOf k
  decreasing_by all_goals simp_wf; all_goals try omega
  def shiftLLBCConstRegionDepth (delta cutoff : Nat) : ConstExpr → ConstExpr
    | ⟨k, t⟩ => ⟨shiftLLBCConstKindRegionDepth delta cutoff k, shiftLLBCTyRegionDepth delta cutoff t⟩
  termination_by c => sizeOf c
end

mutual
  def substLLBCRegion (env : GenericArgs) (r : Region) (regCutoff : Nat := 0) : Region :=
    match r with
    | .Static => .Static
    | .Var v =>
      if !v.isFree && v.depth == regCutoff then
        match env.regions[v.id]? with
        | some resolved => if regCutoff > 0 then shiftLLBCRegionDepth regCutoff 0 resolved else resolved
        | none => .Var v
      else .Var v
    | .Body id => .Body id
    | .Lub ty => .Lub (substLLBCTy env ty regCutoff)
    | .Llo ty => .Llo (substLLBCTy env ty regCutoff)
    | .Intersection r1 r2 =>
      .Intersection (substLLBCRegion env r1 regCutoff) (substLLBCRegion env r2 regCutoff)
    | .Erased => .Erased
  termination_by sizeOf r

  def substLLBCGenericArgs (env : GenericArgs) : GenericArgs → (regCutoff : Nat := 0) → GenericArgs
    | ⟨ts, cs, trs, rs⟩, regCutoff =>
      { types := ts.attach.map (fun ⟨t, ht⟩ => have := list_mem_sizeOf_lt ht; substLLBCTy env t regCutoff)
        constGenerics := cs.attach.map (fun ⟨c, hc⟩ => have := list_mem_sizeOf_lt hc; substLLBCConst env c regCutoff)
        traitRefs := trs.attach.map (fun ⟨tr, htr⟩ => have := list_mem_sizeOf_lt htr; substLLBCTraitRef env tr regCutoff)
        regions := rs.attach.map (fun ⟨r, hr⟩ => have := list_mem_sizeOf_lt hr; substLLBCRegion env r regCutoff) }
  termination_by g _ => sizeOf g
  decreasing_by all_goals simp_wf; all_goals try omega

  def substLLBCTypeDeclRef (env : GenericArgs) : TypeDeclRef → (regCutoff : Nat := 0) → TypeDeclRef
    | ⟨id, g, b⟩, regCutoff => { id, generics := substLLBCGenericArgs env g regCutoff, builtin := b }
  termination_by r _ => sizeOf r

  def substLLBCPattern (env : GenericArgs) : TypePattern → (regCutoff : Nat := 0) → TypePattern
    | .NotNull, _ => .NotNull
    | .Range lo hi, regCutoff =>
      .Range
        (mapOptMem lo (fun c hc => have : sizeOf c < sizeOf (TypePattern.Range lo hi) := by subst hc; simp_wf; omega
          substLLBCConst env c regCutoff))
        (mapOptMem hi (fun c hc => have : sizeOf c < sizeOf (TypePattern.Range lo hi) := by subst hc; simp_wf; omega
          substLLBCConst env c regCutoff))
    | .OrPattern ps, regCutoff =>
      .OrPattern (ps.attach.map (fun ⟨p', hp⟩ =>
        have : sizeOf p' < sizeOf (TypePattern.OrPattern ps) := by have := list_mem_sizeOf_lt hp; simp_wf; omega
        substLLBCPattern env p' regCutoff))
    | .Other t, _ => .Other t
  termination_by p _ => sizeOf p

  /-- Total generic substitution on `MiniRust.LLBC.Ty` (for unfolding `TypeDeclKind.Alias`). -/
  def substLLBCTy (env : GenericArgs) : Ty → (regCutoff : Nat := 0) → Ty
    | .Scalar s, _ => .Scalar s
    | .Array e l, regCutoff => .Array (substLLBCTy env e regCutoff) (substLLBCConst env l regCutoff)
    | .Slice e, regCutoff => .Slice (substLLBCTy env e regCutoff)
    | .Adt r, regCutoff => .Adt (substLLBCTypeDeclRef env r regCutoff)
    | .Ref p k r, regCutoff => .Ref (substLLBCTy env p regCutoff) k (substLLBCRegion env r regCutoff)
    | .RawPtr p k, regCutoff => .RawPtr (substLLBCTy env p regCutoff) k
    | .FnDef fp, regCutoff => .FnDef (substLLBCFnPtr env fp regCutoff)
    | .FnPtr abi r v ins out? br ols, regCutoff =>
      let ic := if br > 0 then regCutoff + 1 else regCutoff
      .FnPtr abi (mapOptMem r fun ty hty => have : sizeOf ty < sizeOf r := (by subst hty; simp_wf); substLLBCTy env ty ic) v
        (ins.attach.map fun ⟨ty, hty⟩ => have := list_mem_sizeOf_lt hty; substLLBCTy env ty ic)
        (mapOptMem out? fun ty hty => have : sizeOf ty < sizeOf out? := (by subst hty; simp_wf); substLLBCTy env ty ic) br
        (ols.attach.map fun ⟨⟨p1, p2⟩, hp⟩ => have := list_mem_sizeOf_lt hp; have : sizeOf p1 < sizeOf (p1, p2) := (by simp_wf; omega)
          have : sizeOf p2 < sizeOf (p1, p2) := (by simp_wf; omega); (substLLBCRegion env p1 ic, substLLBCRegion env p2 ic))
    | .DynTrait tid assocs cs aargs, regCutoff =>
      .DynTrait tid
        (assocs.attach.map fun ⟨⟨a, b, c, o?⟩, he⟩ =>
          have h1 : sizeOf o? < sizeOf (a, b, c, o?) := (by simp_wf; omega)
          have hlt := Nat.lt_trans h1 (list_mem_sizeOf_lt he)
          (a, b, c, mapOptMem o? fun ty hty => have h3 : sizeOf ty < sizeOf o? := (by rw [hty]; simp_wf)
            have : sizeOf ty < sizeOf assocs := Nat.lt_trans h3 hlt; substLLBCTy env ty regCutoff)) cs
        (aargs.attach.map fun ⟨p?, hp⟩ => have hlt := list_mem_sizeOf_lt hp
          mapOptMem p? fun ⟨p1, p2⟩ hpr =>
            have hltp := Nat.lt_trans (by rw [hpr]; simp_wf : sizeOf (p1, p2) < sizeOf p?) hlt
            have hlt1 : sizeOf p1 < sizeOf (p1, p2) := (by simp_wf; omega)
            have hlt2 : sizeOf p2 < sizeOf (p1, p2) := (by simp_wf; omega)
            (p1.attach.map fun ⟨ty, hty⟩ => have : sizeOf ty < sizeOf aargs := Nat.lt_trans (list_mem_sizeOf_lt hty) (Nat.lt_trans hlt1 hltp); substLLBCTy env ty regCutoff,
             p2.attach.map fun ⟨c, hc⟩ => have : sizeOf c < sizeOf aargs := Nat.lt_trans (list_mem_sizeOf_lt hc) (Nat.lt_trans hlt2 hltp); substLLBCConst env c regCutoff))
    | .Pattern b p, regCutoff => .Pattern (substLLBCTy env b regCutoff) (substLLBCPattern env p regCutoff)
    | .Never, _ => .Never
    | .TypeVar v, regCutoff =>
      if v.depth == 0 then
        match env.types[v.id]? with
        | some resolved => if regCutoff > 0 then shiftLLBCTyRegionDepth regCutoff 0 resolved else resolved
        | none => .TypeVar v
      else .TypeVar v
    | .TraitType tr aid g, regCutoff =>
      .TraitType (substLLBCTraitRef env tr regCutoff) aid (substLLBCGenericArgs env g regCutoff)
    | .PtrMetadata p, regCutoff => .PtrMetadata (substLLBCTy env p regCutoff)
    | .Error m, _ => .Error m
  termination_by t _ => sizeOf t
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  def substLLBCTraitRefKind (env : GenericArgs) : TraitRefKind → (regCutoff : Nat := 0) → TraitRefKind
    | .TraitImpl ⟨id, g⟩, regCutoff =>
      .TraitImpl { id, generics := substLLBCGenericArgs env g regCutoff }
    | .Clause v, regCutoff =>
      if v.depth == 0 then
        match env.traitRefs[v.id]? with
        | some tr => (if regCutoff > 0 then shiftLLBCTraitRefRegionDepth regCutoff 0 tr else tr).kind
        | none => .Clause v
      else .Clause v
    | .ParentClause b cid, regCutoff => .ParentClause (substLLBCTraitRef env b regCutoff) cid
    | .ItemClause b aid cid g, regCutoff =>
      .ItemClause (substLLBCTraitRef env b regCutoff) aid cid (substLLBCGenericArgs env g regCutoff)
    | .SelfId, _ => .SelfId
    | .BuiltinOrAuto b ps ts c, regCutoff =>
      .BuiltinOrAuto b
        (ps.attach.map (fun ⟨tr, htr⟩ =>
          have : sizeOf tr < sizeOf ps := list_mem_sizeOf_lt htr
          substLLBCTraitRef env tr regCutoff))
        (ts.attach.map (fun ⟨⟨aid, ty⟩, hp⟩ =>
          have h1 : sizeOf (aid, ty) < sizeOf ts := list_mem_sizeOf_lt hp
          have h2 : sizeOf ty < sizeOf (aid, ty) := by simp_wf; omega
          have : sizeOf ty < sizeOf ts := Nat.lt_trans h2 h1
          (aid, substLLBCTy env ty regCutoff))) c
    | .Dyn, _ => .Dyn
    | .Unknown m, _ => .Unknown m
  termination_by k _ => sizeOf k
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  def substLLBCTraitRef (env : GenericArgs) : TraitRef → (regCutoff : Nat := 0) → TraitRef
    | ⟨.Clause v, tid, tg⟩, regCutoff =>
      if v.depth == 0 then
        match env.traitRefs[v.id]? with
        | some resolved => if regCutoff > 0 then shiftLLBCTraitRefRegionDepth regCutoff 0 resolved else resolved
        | none => ⟨.Clause v, tid, substLLBCGenericArgs env tg regCutoff⟩
      else ⟨.Clause v, tid, substLLBCGenericArgs env tg regCutoff⟩
    | ⟨k, tid, tg⟩, regCutoff =>
      ⟨substLLBCTraitRefKind env k regCutoff, tid, substLLBCGenericArgs env tg regCutoff⟩
  termination_by tr _ => sizeOf tr

  def substLLBCFnId (env : GenericArgs) : FnId → (regCutoff : Nat := 0) → FnId
    | .Fun fid, _ => .Fun fid
    | .Trait tr mid, regCutoff => .Trait (substLLBCTraitRef env tr regCutoff) mid
    | .Builtin b, _ => .Builtin b
  termination_by id _ => sizeOf id

  def substLLBCFnPtr (env : GenericArgs) : FnPtr → (regCutoff : Nat := 0) → FnPtr
    | ⟨k, g⟩, regCutoff => ⟨substLLBCFnId env k regCutoff, substLLBCGenericArgs env g regCutoff⟩
  termination_by fp _ => sizeOf fp

  def substLLBCConstKind (env : GenericArgs) : ConstExprKind → (regCutoff : Nat := 0) → ConstExprKind
    | .FnDef fp, regCutoff => .FnDef (substLLBCFnPtr env fp regCutoff)
    | .FnPtr fp, regCutoff => .FnPtr (substLLBCFnPtr env fp regCutoff)
    | .Var v, regCutoff =>
      if v.depth == 0 then
        match env.constGenerics[v.id]? with
        | some c => (if regCutoff > 0 then shiftLLBCConstRegionDepth regCutoff 0 c else c).kind
        | none => .Var v
      else .Var v
    | .Global id g, regCutoff => .Global id (substLLBCGenericArgs env g regCutoff)
    | .SizeOf t, regCutoff => .SizeOf (substLLBCTy env t regCutoff)
    | .AlignOf t, regCutoff => .AlignOf (substLLBCTy env t regCutoff)
    | .OffsetOf r v f, regCutoff => .OffsetOf (substLLBCTypeDeclRef env r regCutoff) v f
    | .Discriminant r v, regCutoff => .Discriminant (substLLBCTypeDeclRef env r regCutoff) v
    | .RefGlobal id g, regCutoff => .RefGlobal id (substLLBCGenericArgs env g regCutoff)
    | .VTableRef tr, regCutoff => .VTableRef (substLLBCTraitRef env tr regCutoff)
    | .Adt vid fs, regCutoff =>
      .Adt vid (fs.attach.map (fun ⟨c, hc⟩ =>
        have : sizeOf c < sizeOf (ConstExprKind.Adt vid fs) := by have := list_mem_sizeOf_lt hc; simp_wf; omega
        substLLBCConst env c regCutoff))
    | .Repeat v cnt, regCutoff => .Repeat (substLLBCConst env v regCutoff) (substLLBCConst env cnt regCutoff)
    | .Call fn args, regCutoff =>
      .Call (substLLBCFnPtr env fn regCutoff) (args.attach.map (fun ⟨c, hc⟩ =>
        have : sizeOf c < sizeOf (ConstExprKind.Call fn args) := by have := list_mem_sizeOf_lt hc; simp_wf; omega
        substLLBCConst env c regCutoff))
    | .TraitConst tr cid, regCutoff => .TraitConst (substLLBCTraitRef env tr regCutoff) cid
    | .Cast c, regCutoff => .Cast (substLLBCConst env c regCutoff)
    | .TypeId t, regCutoff => .TypeId (substLLBCTy env t regCutoff)
    | other, _ => other
  termination_by k _ => sizeOf k

  def substLLBCConst (env : GenericArgs) : ConstExpr → (regCutoff : Nat := 0) → ConstExpr
    | ⟨.Var v, t⟩, regCutoff =>
      if v.depth == 0 then
        match env.constGenerics[v.id]? with
        | some resolved => if regCutoff > 0 then shiftLLBCConstRegionDepth regCutoff 0 resolved else resolved
        | none => ⟨.Var v, substLLBCTy env t regCutoff⟩
      else ⟨.Var v, substLLBCTy env t regCutoff⟩
    | ⟨k, t⟩, regCutoff => ⟨substLLBCConstKind env k regCutoff, substLLBCTy env t regCutoff⟩
  termination_by c _ => sizeOf c
end

end LLBCHelpers

/-! ## Section 3: Symbolic Types and Trait References (`SymTraitRef`, `SymTy`) -/

mutual
  /-- Recursive symbolic trait reference supporting supertrait upcasts (`parentClause`),
      associated-item clauses, concrete impls, and `Self`. -/
  inductive SymTraitRef where
    | clause        (clauseIdx : TraitClauseId)
    | parentClause  (base : SymTraitRef) (clauseId : TraitClauseId)
    | itemClause    (base : SymTraitRef) (assocId : AssocTypeId) (clauseId : TraitClauseId)
    | traitImpl     (implId : TraitImplId) (regions : List RegionVar) (types : List SymTy)
                    (consts : List Int) (traitRefs : List SymTraitRef)
    | builtinOrAuto (traitId : TraitDeclId) (assocTys : List (AssocTypeId × SymTy))
    | selfId
    deriving Repr

  /-- Region-annotated symbolic LLBC type derived directly from `MiniRust.LLBC.Crate`. -/
  inductive SymTy where
    | scalar    (s : ScalarTy)
    | tuple     (elems : List SymTy)
    | array     (elem : SymTy) (len : Nat)
    | slice     (elem : SymTy)
    | adt       (id : TypeDeclId) (regions : List RegionVar) (types : List SymTy)
                (consts : List Int) (traitRefs : List SymTraitRef)
    | box       (inner : SymTy)
    | ref       (ρ : RegionVar) (inner : SymTy) (kind : RefKind)
    | rawPtr    (inner : SymTy) (kind : RefKind)
    | pattern   (base : SymTy) (pat : TcbTypePattern)
    | fnDef     (fnPtr : TcbFnPtr) (regions : List RegionVar)
    | fnPtr     (inputs : List SymTy) (output : SymTy)
    | typeVar   (vid : TypeVarId)
    | traitType (tr : SymTraitRef) (assocId : AssocTypeId)
    | never
    deriving Repr
end

instance : Inhabited SymTraitRef := ⟨.selfId⟩
instance : Inhabited SymTy := ⟨.never⟩

/-- Canonical symbolic unit type `()`. -/
abbrev SymTy.unit : SymTy := .tuple []

namespace SymTy

theorem mem_tuple_sizeOf_lt {t : SymTy} {elems : List SymTy} (h : t ∈ elems) :
    sizeOf t < sizeOf (SymTy.tuple elems) := by
  have := list_mem_sizeOf_lt h; simp_wf; omega

theorem mem_adt_types_sizeOf_lt {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {t : SymTy} (h : t ∈ ts) :
    sizeOf t < sizeOf (SymTy.adt id rs ts cs trs) := by
  have := list_mem_sizeOf_lt h; simp_wf; omega

theorem mem_adt_traitRefs_sizeOf_lt {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {tr : SymTraitRef} (h : tr ∈ trs) :
    sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := by
  have := list_mem_sizeOf_lt h; simp_wf; omega

theorem mem_fnPtr_inputs_sizeOf_lt {inputs : List SymTy} {output : SymTy}
    {t : SymTy} (h : t ∈ inputs) :
    sizeOf t < sizeOf (SymTy.fnPtr inputs output) := by
  have := list_mem_sizeOf_lt h; simp_wf; omega

end SymTy

namespace SymTraitRef

theorem mem_traitImpl_types_sizeOf_lt {implId : TraitImplId} {rs : List RegionVar}
    {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {t : SymTy} (h : t ∈ ts) :
    sizeOf t < sizeOf (SymTraitRef.traitImpl implId rs ts cs trs) := by
  have := list_mem_sizeOf_lt h; simp_wf; omega

theorem mem_traitImpl_traitRefs_sizeOf_lt {implId : TraitImplId} {rs : List RegionVar}
    {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {tr : SymTraitRef} (h : tr ∈ trs) :
    sizeOf tr < sizeOf (SymTraitRef.traitImpl implId rs ts cs trs) := by
  have := list_mem_sizeOf_lt h; simp_wf; omega

theorem mem_builtinOrAuto_assocTys_sizeOf_lt {tid : TraitDeclId}
    {assocTys : List (AssocTypeId × SymTy)} {aid : AssocTypeId} {t : SymTy}
    (h : (aid, t) ∈ assocTys) :
    sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := by
  have h1 := list_mem_sizeOf_lt h
  have h2 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
  simp_wf; omega

end SymTraitRef

mutual
  /-- Structural AST size of a `SymTraitRef`. -/
  def SymTraitRef.structSize : SymTraitRef → Nat
    | .clause _ | .selfId => 1
    | .parentClause b _ | .itemClause b _ _ => 1 + b.structSize
    | .traitImpl id rs ts cs trs =>
      1 + (ts.attach.map (fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        t.structSize)).sum +
        (trs.attach.map (fun ⟨tr, hr⟩ =>
        have : sizeOf tr < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        tr.structSize)).sum
    | .builtinOrAuto tid assocTys =>
      1 + (assocTys.attach.map (fun ⟨⟨aid, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.structSize)).sum
  termination_by tr => sizeOf tr

  /-- Structural AST size of a `SymTy`. -/
  def SymTy.structSize : SymTy → Nat
    | .scalar _ | .fnDef _ _ | .typeVar _ | .never => 1
    | .tuple elems =>
      1 + (elems.attach.map (fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt ht
        t.structSize)).sum
    | .array elem _ | .slice elem | .box elem | .ref _ elem _
    | .rawPtr elem _ | .pattern elem _ => 1 + elem.structSize
    | .adt id rs ts cs trs =>
      1 + (ts.attach.map (fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt ht
        t.structSize)).sum +
        (trs.attach.map (fun ⟨tr, hr⟩ =>
        have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        tr.structSize)).sum
    | .fnPtr inputs output =>
      1 + (inputs.attach.map (fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt ht
        t.structSize)).sum + output.structSize
    | .traitType tr _ => 1 + tr.structSize
  termination_by t => sizeOf t
end

theorem SymTraitRef.structSize_pos (tr : SymTraitRef) : 1 ≤ tr.structSize := by
  cases tr <;> (simp [SymTraitRef.structSize]; try omega)

theorem SymTy.structSize_pos (t : SymTy) : 1 ≤ t.structSize := by
  cases t <;> (simp [SymTy.structSize]; try omega)

mutual
  private def symTraitRefEqB : SymTraitRef → SymTraitRef → Bool
    | .clause c1, .clause c2 => decide (c1 = c2)
    | .parentClause b1 c1, .parentClause b2 c2 => symTraitRefEqB b1 b2 && decide (c1 = c2)
    | .itemClause b1 a1 c1, .itemClause b2 a2 c2 =>
      symTraitRefEqB b1 b2 && decide (a1 = a2) && decide (c1 = c2)
    | .traitImpl i1 rs1 ts1 cs1 trs1, .traitImpl i2 rs2 ts2 cs2 trs2 =>
      decide (i1 = i2) && decide (rs1 = rs2) &&
      beqListMem ts1 ts2 (fun x hx y =>
        have : sizeOf x < sizeOf (SymTraitRef.traitImpl i1 rs1 ts1 cs1 trs1) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt hx
        symTyEqB x y) &&
      decide (cs1 = cs2) &&
      beqListMem trs1 trs2 (fun x hx y =>
        have : sizeOf x < sizeOf (SymTraitRef.traitImpl i1 rs1 ts1 cs1 trs1) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hx
        symTraitRefEqB x y)
    | .builtinOrAuto t1 as1, .builtinOrAuto t2 as2 =>
      decide (t1 = t2) && beqListMem as1 as2 (fun ⟨aid, t⟩ hx y =>
        have : sizeOf t < 1 + t1 + sizeOf as1 := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := t1) hx
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        decide (aid = y.1) && symTyEqB t y.2)
    | .selfId, .selfId => true
    | _, _ => false
  termination_by a => sizeOf a

  private def symTyEqB : SymTy → SymTy → Bool
    | .scalar s1, .scalar s2 => decide (s1 = s2)
    | .tuple es1, .tuple es2 =>
      beqListMem es1 es2 (fun x hx y =>
        have : sizeOf x < sizeOf (SymTy.tuple es1) := SymTy.mem_tuple_sizeOf_lt hx
        symTyEqB x y)
    | .array e1 l1, .array e2 l2 => symTyEqB e1 e2 && decide (l1 = l2)
    | .slice e1, .slice e2 => symTyEqB e1 e2
    | .adt i1 rs1 ts1 cs1 trs1, .adt i2 rs2 ts2 cs2 trs2 =>
      decide (i1 = i2) && decide (rs1 = rs2) &&
      beqListMem ts1 ts2 (fun x hx y =>
        have : sizeOf x < sizeOf (SymTy.adt i1 rs1 ts1 cs1 trs1) :=
          SymTy.mem_adt_types_sizeOf_lt hx
        symTyEqB x y) &&
      decide (cs1 = cs2) &&
      beqListMem trs1 trs2 (fun x hx y =>
        have : sizeOf x < sizeOf (SymTy.adt i1 rs1 ts1 cs1 trs1) :=
          SymTy.mem_adt_traitRefs_sizeOf_lt hx
        symTraitRefEqB x y)
    | .box e1, .box e2 => symTyEqB e1 e2
    | .ref r1 e1 k1, .ref r2 e2 k2 => decide (r1 = r2) && symTyEqB e1 e2 && decide (k1 = k2)
    | .rawPtr e1 k1, .rawPtr e2 k2 => symTyEqB e1 e2 && decide (k1 = k2)
    | .pattern b1 p1, .pattern b2 p2 => symTyEqB b1 b2 && decide (p1 = p2)
    | .fnDef f1 rs1, .fnDef f2 rs2 => decide (f1 = f2) && decide (rs1 = rs2)
    | .fnPtr in1 o1, .fnPtr in2 o2 =>
      beqListMem in1 in2 (fun x hx y =>
        have : sizeOf x < sizeOf (SymTy.fnPtr in1 o1) := SymTy.mem_fnPtr_inputs_sizeOf_lt hx
        symTyEqB x y) &&
      symTyEqB o1 o2
    | .typeVar v1, .typeVar v2 => decide (v1 = v2)
    | .traitType tr1 a1, .traitType tr2 a2 => symTraitRefEqB tr1 tr2 && decide (a1 = a2)
    | .never, .never => true
    | _, _ => false
  termination_by a => sizeOf a
end

mutual
  private theorem symTraitRefEqB_sound (a b : SymTraitRef) (h : symTraitRefEqB a b = true) : a = b := by
    rw [symTraitRefEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · subst h; rfl
    · rw [symTraitRefEqB_sound _ _ h.1, h.2]
    · rw [symTraitRefEqB_sound _ _ h.1.1, h.1.2, h.2]
    · rw [h.1.1.1.1, h.1.1.1.2,
          beqListMem_sound _ _ _ (fun x _ y => symTyEqB_sound x y) h.1.1.2,
          h.1.2, beqListMem_sound _ _ _ (fun x _ y => symTraitRefEqB_sound x y) h.2]
    · rename_i tid1 as1 tid2 as2
      rw [h.1, beqListMem_sound _ _ _ (fun ⟨a1, t1⟩ hx ⟨a2, t2⟩ hw => by
        have : sizeOf t1 < sizeOf (SymTraitRef.builtinOrAuto tid1 as1) :=
          SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid1) hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        rw [hw.1, symTyEqB_sound t1 t2 hw.2]) h.2]
    · rfl
  termination_by sizeOf a

  private theorem symTyEqB_sound (a b : SymTy) (h : symTyEqB a b = true) : a = b := by
    rw [symTyEqB.eq_def] at h
    split at h <;> try exact Bool.noConfusion h
    all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · subst h; rfl
    · rw [beqListMem_sound _ _ _ (fun x _ y => symTyEqB_sound x y) h]
    · rw [symTyEqB_sound _ _ h.1, h.2]
    · rw [symTyEqB_sound _ _ h]
    · rw [h.1.1.1.1, h.1.1.1.2,
          beqListMem_sound _ _ _ (fun x _ y => symTyEqB_sound x y) h.1.1.2,
          h.1.2, beqListMem_sound _ _ _ (fun x _ y => symTraitRefEqB_sound x y) h.2]
    · rw [symTyEqB_sound _ _ h]
    · rw [h.1.1, symTyEqB_sound _ _ h.1.2, h.2]
    · rw [symTyEqB_sound _ _ h.1, h.2]
    · rw [symTyEqB_sound _ _ h.1, h.2]
    · rw [h.1, h.2]
    · rw [beqListMem_sound _ _ _ (fun x _ y => symTyEqB_sound x y) h.1, symTyEqB_sound _ _ h.2]
    · subst h; rfl
    · rw [symTraitRefEqB_sound _ _ h.1, h.2]
    · rfl
  termination_by sizeOf a
end

mutual
  private theorem symTraitRefEqB_refl (a : SymTraitRef) : symTraitRefEqB a a = true := by
    cases a <;> simp [symTraitRefEqB]
    case parentClause => exact symTraitRefEqB_refl _
    case itemClause => exact symTraitRefEqB_refl _
    case traitImpl =>
      exact ⟨beqListMem_refl _ _ (fun x _ => symTyEqB_refl x),
        beqListMem_refl _ _ (fun x _ => symTraitRefEqB_refl x)⟩
    case builtinOrAuto =>
      rename_i _ assocTys
      exact beqListMem_refl _ _ (fun ⟨a, t⟩ hx => by
        have h1 : sizeOf (a, t) < sizeOf assocTys := list_mem_sizeOf_lt hx
        have h2 : sizeOf t < sizeOf (a, t) := by simp_wf; omega
        have : sizeOf t < sizeOf assocTys := Nat.lt_trans h2 h1
        simp [symTyEqB_refl t])
  termination_by sizeOf a

  private theorem symTyEqB_refl (a : SymTy) : symTyEqB a a = true := by
    cases a <;> simp [symTyEqB]
    case tuple => exact beqListMem_refl _ _ (fun x _ => symTyEqB_refl x)
    case array => exact symTyEqB_refl _
    case slice => exact symTyEqB_refl _
    case adt =>
      exact ⟨beqListMem_refl _ _ (fun x _ => symTyEqB_refl x),
        beqListMem_refl _ _ (fun x _ => symTraitRefEqB_refl x)⟩
    case box => exact symTyEqB_refl _
    case ref => exact symTyEqB_refl _
    case rawPtr => exact symTyEqB_refl _
    case pattern => exact symTyEqB_refl _
    case fnPtr => exact ⟨beqListMem_refl _ _ (fun x _ => symTyEqB_refl x), symTyEqB_refl _⟩
    case traitType => exact symTraitRefEqB_refl _
  termination_by sizeOf a
end

instance : DecidableEq SymTraitRef := decEq_of_beq_lawful symTraitRefEqB symTraitRefEqB_sound symTraitRefEqB_refl
instance : DecidableEq SymTy := decEq_of_beq_lawful symTyEqB symTyEqB_sound symTyEqB_refl
instance : BEq SymTraitRef := ⟨fun a b => decide (a = b)⟩
instance : BEq SymTy := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq SymTraitRef where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl
instance : LawfulBEq SymTy where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl

/-! ### Region-Occurrence Helpers & Region/Type Substitution -/

mutual
  /-- All region variables occurring in a `SymTraitRef`. -/
  def SymTraitRef.allRegions : SymTraitRef → List RegionVar
    | .clause _ | .selfId => []
    | .parentClause b _ | .itemClause b _ _ => b.allRegions
    | .traitImpl _ rs ts _ trs =>
      rs ++ (ts.attach.flatMap (fun (x : {t // t ∈ ts}) =>
        have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property
        x.val.allRegions)) ++
      (trs.attach.flatMap (fun (x : {r // r ∈ trs}) =>
        have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property
        x.val.allRegions))
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.flatMap (fun (p : {p // p ∈ assocTys}) =>
        have : sizeOf p.val.2 < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) p.property
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        p.val.2.allRegions)
  termination_by tr => sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  /-- All region variables occurring anywhere in a `SymTy`. -/
  def SymTy.allRegions : SymTy → List RegionVar
    | .scalar _ | .typeVar _ | .never => []
    | .tuple elems =>
      elems.attach.flatMap (fun (x : {e // e ∈ elems}) =>
        have : sizeOf x.val < sizeOf elems := list_mem_sizeOf_lt x.property
        x.val.allRegions)
    | .array elem _ | .slice elem | .box elem | .rawPtr elem _ | .pattern elem _ => elem.allRegions
    | .ref ρ inner _ => ρ :: inner.allRegions
    | .adt _ rs ts _ trs =>
      rs ++ (ts.attach.flatMap (fun (x : {e // e ∈ ts}) =>
        have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property
        x.val.allRegions)) ++
      (trs.attach.flatMap (fun (x : {r // r ∈ trs}) =>
        have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property
        x.val.allRegions))
    | .fnDef _ rs => rs
    | .fnPtr inputs output =>
      (inputs.attach.flatMap (fun (x : {e // e ∈ inputs}) =>
        have : sizeOf x.val < sizeOf inputs := list_mem_sizeOf_lt x.property
        x.val.allRegions)) ++ output.allRegions
    | .traitType tr _ => tr.allRegions
  termination_by t => sizeOf t
  decreasing_by
    all_goals simp_wf
    all_goals try omega
end

def SymTraitRef.containsRegion (ρ : RegionVar) (tr : SymTraitRef) : Bool := tr.allRegions.contains ρ
def SymTy.containsRegion (ρ : RegionVar) (t : SymTy) : Bool := t.allRegions.contains ρ
def SymTraitRef.hasNoRegions (tr : SymTraitRef) : Bool := tr.allRegions.isEmpty
def SymTy.hasNoRegions (t : SymTy) : Bool := t.allRegions.isEmpty

theorem SymTraitRef.containsRegion_iff_mem_allRegions (ρ : RegionVar) (tr : SymTraitRef) :
    tr.containsRegion ρ = true ↔ ρ ∈ tr.allRegions := List.contains_iff_mem
theorem SymTy.containsRegion_iff_mem_allRegions (ρ : RegionVar) (t : SymTy) :
    t.containsRegion ρ = true ↔ ρ ∈ t.allRegions := List.contains_iff_mem
theorem SymTraitRef.hasNoRegions_iff_allRegions_nil (tr : SymTraitRef) :
    tr.hasNoRegions = true ↔ tr.allRegions = [] := List.isEmpty_iff
theorem SymTy.hasNoRegions_iff_allRegions_nil (t : SymTy) :
    t.hasNoRegions = true ↔ t.allRegions = [] := List.isEmpty_iff

theorem SymTy.hasNoRegions_imp_containsRegion_false {t : SymTy} {ρ : RegionVar}
    (h : t.hasNoRegions = true) : t.containsRegion ρ = false := by
  rw [SymTy.hasNoRegions_iff_allRegions_nil] at h
  simp [SymTy.containsRegion, h]

mutual
  /-- Whether a `SymTraitRef` carries any borrow/region arguments. -/
  def SymTraitRef.hasBorrows : SymTraitRef → Bool
    | .clause _ | .selfId => false
    | .parentClause b _ | .itemClause b _ _ => b.hasBorrows
    | .traitImpl id rs ts cs trs =>
      !rs.isEmpty ||
      (ts.attach.any fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        t.hasBorrows) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        r.hasBorrows)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.any fun ⟨⟨_, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.hasBorrows
  termination_by tr => sizeOf tr

  /-- Whether a `SymTy` contains any reference type or ADT/trait region argument. -/
  def SymTy.hasBorrows : SymTy → Bool
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => false
    | .tuple elems =>
      elems.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.hasBorrows
    | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.hasBorrows
    | .ref _ _ _ => true
    | .adt id rs ts cs trs =>
      !rs.isEmpty ||
      (ts.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        e.hasBorrows) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        r.hasBorrows)
    | .traitType tr _ => tr.hasBorrows
  termination_by t => sizeOf t
end

mutual
  /-- Whether a `SymTraitRef` mentions any mutable borrow inside its type/trait arguments. -/
  def SymTraitRef.hasMutBorrow : SymTraitRef → Bool
    | .clause _ | .selfId => false
    | .parentClause b _ | .itemClause b _ _ => b.hasMutBorrow
    | .traitImpl id rs ts cs trs =>
      (ts.attach.any fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        t.hasMutBorrow) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        r.hasMutBorrow)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.any fun ⟨⟨_, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.hasMutBorrow
  termination_by tr => sizeOf tr

  /-- Whether a `SymTy` contains any mutable reference `&'r mut _`. -/
  def SymTy.hasMutBorrow : SymTy → Bool
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => false
    | .tuple elems =>
      elems.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.hasMutBorrow
    | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.hasMutBorrow
    | .ref _ _ .Mut => true
    | .ref _ inner .Shared => inner.hasMutBorrow
    | .adt id rs ts cs trs =>
      (ts.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        e.hasMutBorrow) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        r.hasMutBorrow)
    | .traitType tr _ => tr.hasMutBorrow
  termination_by t => sizeOf t
end

mutual
  /-- Whether a `SymTraitRef` mentions any shared borrow `&'r _`. -/
  def SymTraitRef.hasShrBorrow : SymTraitRef → Bool
    | .clause _ | .selfId => false
    | .parentClause b _ | .itemClause b _ _ => b.hasShrBorrow
    | .traitImpl id rs ts cs trs =>
      (ts.attach.any fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        t.hasShrBorrow) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        r.hasShrBorrow)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.any fun ⟨⟨_, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.hasShrBorrow
  termination_by tr => sizeOf tr

  /-- Whether a `SymTy` contains any shared reference `&'r _`. -/
  def SymTy.hasShrBorrow : SymTy → Bool
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => false
    | .tuple elems =>
      elems.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.hasShrBorrow
    | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.hasShrBorrow
    | .ref _ _ .Shared => true
    | .ref _ inner .Mut => inner.hasShrBorrow
    | .adt id rs ts cs trs =>
      (ts.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        e.hasShrBorrow) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        r.hasShrBorrow)
    | .traitType tr _ => tr.hasShrBorrow
  termination_by t => sizeOf t
end

mutual
  /-- Rename regions in a `SymTraitRef` according to `f`. -/
  def SymTraitRef.substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) : SymTraitRef :=
    match tr with
    | .clause cid => .clause cid
    | .parentClause b cid => .parentClause (b.substRegion f) cid
    | .itemClause b aid cid => .itemClause (b.substRegion f) aid cid
    | .traitImpl id rs ts cs trs =>
      .traitImpl id (rs.map f)
        (ts.attach.map (fun ⟨t, ht⟩ =>
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          t.substRegion f)) cs
        (trs.attach.map (fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          r.substRegion f))
    | .builtinOrAuto tid assocTys =>
      .builtinOrAuto tid (assocTys.attach.map (fun ⟨⟨aid, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        (aid, t.substRegion f)))
    | .selfId => .selfId
  termination_by sizeOf tr

  /-- Rename regions in a `SymTy` according to `f`. -/
  def SymTy.substRegion (f : RegionVar → RegionVar) (t : SymTy) : SymTy :=
    match t with
    | .scalar s => .scalar s
    | .tuple elems =>
      .tuple (elems.attach.map (fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.substRegion f))
    | .array elem len => .array (elem.substRegion f) len
    | .slice elem => .slice (elem.substRegion f)
    | .adt id rs ts cs trs =>
      .adt id (rs.map f)
        (ts.attach.map (fun ⟨e, he⟩ =>
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          e.substRegion f)) cs
        (trs.attach.map (fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          r.substRegion f))
    | .box inner => .box (inner.substRegion f)
    | .ref ρ inner kind => .ref (f ρ) (inner.substRegion f) kind
    | .rawPtr inner kind => .rawPtr (inner.substRegion f) kind
    | .pattern base pat => .pattern (base.substRegion f) pat
    | .fnDef fp rs => .fnDef fp (rs.map f)
    | .fnPtr inputs output =>
      .fnPtr (inputs.attach.map (fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        e.substRegion f)) (output.substRegion f)
    | .typeVar vid => .typeVar vid
    | .traitType tr aid => .traitType (tr.substRegion f) aid
    | .never => .never
  termination_by sizeOf t
end

def SymTy.substSingleRegion (ρ_new ρ_old : RegionVar) (t : SymTy) : SymTy :=
  t.substRegion (fun r => if r == ρ_old then ρ_new else r)

def SymTy.substRegions (env : List (RegionVar × RegionVar)) (t : SymTy) : SymTy :=
  t.substRegion fun r => match env.find? (fun p => p.1 == r) with | some (_, r') => r' | none => r

private def substRegArg (regArgs : List RegionVar) : RegionVar → RegionVar
  | .free id => (regArgs[id]?).getD (.free id)
  | .bound 0 id => (regArgs[id]?).getD (.bound 0 id)
  | r => r

mutual
  /-- Instantiate region, type, and trait-clause generics simultaneously in a `SymTraitRef`. -/
  def SymTraitRef.substGenerics (regArgs : List RegionVar) (tyArgs : List SymTy)
      (trArgs : List SymTraitRef) : SymTraitRef → SymTraitRef
    | .clause cid => (trArgs[cid]?).getD (.clause cid)
    | .parentClause b cid => .parentClause (b.substGenerics regArgs tyArgs trArgs) cid
    | .itemClause b aid cid => .itemClause (b.substGenerics regArgs tyArgs trArgs) aid cid
    | .traitImpl id rs ts cs trs =>
      .traitImpl id (rs.map (substRegArg regArgs))
        (ts.attach.map (fun ⟨t, ht⟩ =>
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          t.substGenerics regArgs tyArgs trArgs)) cs
        (trs.attach.map (fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          r.substGenerics regArgs tyArgs trArgs))
    | .builtinOrAuto tid assocTys =>
      .builtinOrAuto tid (assocTys.attach.map (fun ⟨⟨aid, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        (aid, t.substGenerics regArgs tyArgs trArgs)))
    | .selfId => .selfId
  termination_by tr => sizeOf tr

  /-- Instantiate region, type, and trait-clause generics simultaneously in a `SymTy`. -/
  def SymTy.substGenerics (regArgs : List RegionVar) (tyArgs : List SymTy)
      (trArgs : List SymTraitRef) : SymTy → SymTy
    | .scalar s => .scalar s
    | .tuple elems =>
      .tuple (elems.attach.map (fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.substGenerics regArgs tyArgs trArgs))
    | .array elem len => .array (elem.substGenerics regArgs tyArgs trArgs) len
    | .slice elem => .slice (elem.substGenerics regArgs tyArgs trArgs)
    | .adt id rs ts cs trs =>
      .adt id (rs.map (substRegArg regArgs))
        (ts.attach.map (fun ⟨e, he⟩ =>
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          e.substGenerics regArgs tyArgs trArgs)) cs
        (trs.attach.map (fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          r.substGenerics regArgs tyArgs trArgs))
    | .box inner => .box (inner.substGenerics regArgs tyArgs trArgs)
    | .ref ρ inner kind =>
      .ref (substRegArg regArgs ρ) (inner.substGenerics regArgs tyArgs trArgs) kind
    | .rawPtr inner kind => .rawPtr (inner.substGenerics regArgs tyArgs trArgs) kind
    | .pattern base pat => .pattern (base.substGenerics regArgs tyArgs trArgs) pat
    | .fnDef fp rs => .fnDef fp (rs.map (substRegArg regArgs))
    | .fnPtr inputs output =>
      .fnPtr (inputs.attach.map (fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        e.substGenerics regArgs tyArgs trArgs))
        (output.substGenerics regArgs tyArgs trArgs)
    | .typeVar vid => (tyArgs[vid]?).getD (.typeVar vid)
    | .traitType tr aid => .traitType (tr.substGenerics regArgs tyArgs trArgs) aid
    | .never => .never
  termination_by t => sizeOf t
end

def SymTy.substTypeVars (tyArgs : List SymTy) (t : SymTy) : SymTy :=
  t.substGenerics [] tyArgs []

def SymTraitRef.substTypeVars (tyArgs : List SymTy) (tr : SymTraitRef) : SymTraitRef :=
  tr.substGenerics [] tyArgs []

private theorem list_map_attach_id {α : Type} (xs : List α) (f : ∀ x ∈ xs, α)
    (hf : ∀ x hx, f x hx = x) :
    xs.attach.map (fun ⟨x, hx⟩ => f x hx) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons]
    simp only [List.map_cons, List.map_map, Function.comp_def]
    rw [hf x (.head _), ih (fun y hy => f y (.tail _ hy)) (fun y hy => hf y (.tail _ hy))]

private theorem flatMap_attach_eq_map {α β : Type} (xs : List α) (g : α → List β) :
    xs.attach.flatMap (fun x => g x.val) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g x ++ ·) ih

private theorem list_flatMap_eq_of_mem {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem flatMap_attach_snd {α β γ : Type} (xs : List (α × β)) (g : β → List γ) :
    xs.attach.flatMap (fun p => g p.val.2) = xs.flatMap (fun p => g p.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g p.2 ++ ·) ih

mutual
  @[simp] theorem SymTraitRef.substRegion_id (tr : SymTraitRef) : tr.substRegion id = tr := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.substRegion, SymTraitRef.substRegion_id b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.substRegion, List.map_id]
      congr 1
      · exact list_map_attach_id ts _ (fun t ht =>
          have : sizeOf t < sizeOf ts := list_mem_sizeOf_lt ht
          SymTy.substRegion_id t)
      · exact list_map_attach_id trs _ (fun r hr =>
          have : sizeOf r < sizeOf trs := list_mem_sizeOf_lt hr
          SymTraitRef.substRegion_id r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substRegion]
      congr 1
      exact list_map_attach_id assocTys (fun ⟨aid, t⟩ _ => (aid, t.substRegion id)) (fun p ht => by
        have h1 : sizeOf p.2 < sizeOf p := by rw [← Prod.eta p]; simp_wf; omega
        have h2 : sizeOf p < sizeOf assocTys := list_mem_sizeOf_lt ht
        have : sizeOf p.2 < sizeOf assocTys := Nat.lt_trans h1 h2
        exact Prod.ext rfl (SymTy.substRegion_id p.2))
  termination_by sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  @[simp] theorem SymTy.substRegion_id (t : SymTy) : t.substRegion id = t := by
    cases t with
    | scalar _ | typeVar _ | never => simp [SymTy.substRegion]
    | tuple elems =>
      simp only [SymTy.substRegion]
      congr 1
      exact list_map_attach_id elems _ (fun e he =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        SymTy.substRegion_id e)
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      simp [SymTy.substRegion, SymTy.substRegion_id e]
    | ref _ inner _ => simp [SymTy.substRegion, SymTy.substRegion_id inner]
    | adt id rs ts cs trs =>
      simp only [SymTy.substRegion, List.map_id]
      congr 1
      · exact list_map_attach_id ts _ (fun e he =>
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          SymTy.substRegion_id e)
      · exact list_map_attach_id trs _ (fun r hr =>
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          SymTraitRef.substRegion_id r)
    | fnDef _ _ => simp [SymTy.substRegion]
    | fnPtr inputs output =>
      simp only [SymTy.substRegion]
      congr 1
      · exact list_map_attach_id inputs _ (fun e he =>
          have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
          SymTy.substRegion_id e)
      · exact SymTy.substRegion_id output
    | traitType tr _ => simp [SymTy.substRegion, SymTraitRef.substRegion_id tr]
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.allRegions_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).allRegions = tr.allRegions.map f := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.allRegions]
    | parentClause b _ | itemClause b _ _ =>
      simp [SymTraitRef.substRegion, SymTraitRef.allRegions, SymTraitRef.allRegions_substRegion f b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.substRegion, SymTraitRef.allRegions, List.map_append]
      rw [flatMap_attach_eq_map _ SymTy.allRegions,
          flatMap_attach_eq_map _ SymTraitRef.allRegions,
          flatMap_attach_eq_map ts SymTy.allRegions,
          flatMap_attach_eq_map trs SymTraitRef.allRegions]
      simp only [List.flatMap_map, List.map_flatMap]
      rw [flatMap_attach_eq_map ts (fun x => (x.substRegion f).allRegions),
          flatMap_attach_eq_map trs (fun x => (x.substRegion f).allRegions)]
      congr 1
      · congr 1
        apply list_flatMap_eq_of_mem; intro x hx
        have : sizeOf x < sizeOf ts := list_mem_sizeOf_lt hx
        exact SymTy.allRegions_substRegion f x
      · apply list_flatMap_eq_of_mem; intro x hx
        have : sizeOf x < sizeOf trs := list_mem_sizeOf_lt hx
        exact SymTraitRef.allRegions_substRegion f x
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substRegion, SymTraitRef.allRegions]
      rw [flatMap_attach_snd, flatMap_attach_snd]
      simp only [List.flatMap_map, List.map_flatMap]
      rw [flatMap_attach_eq_map assocTys (fun p => (p.2.substRegion f).allRegions)]
      apply list_flatMap_eq_of_mem; intro ⟨aid, t⟩ ht
      have h1 : sizeOf (aid, t) < sizeOf assocTys := list_mem_sizeOf_lt ht
      have h2 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
      have : sizeOf t < sizeOf assocTys := Nat.lt_trans h2 h1
      exact SymTy.allRegions_substRegion f t
  termination_by sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  theorem SymTy.allRegions_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).allRegions = t.allRegions.map f := by
    cases t with
    | scalar _ | typeVar _ | never => simp [SymTy.substRegion, SymTy.allRegions]
    | tuple elems =>
      simp only [SymTy.substRegion, SymTy.allRegions]
      rw [flatMap_attach_eq_map, flatMap_attach_eq_map]
      simp only [List.flatMap_map, List.map_flatMap]
      rw [flatMap_attach_eq_map elems (fun x => (x.substRegion f).allRegions)]
      apply list_flatMap_eq_of_mem; intro x hx
      have : sizeOf x < sizeOf elems := list_mem_sizeOf_lt hx
      exact SymTy.allRegions_substRegion f x
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      simp [SymTy.substRegion, SymTy.allRegions, SymTy.allRegions_substRegion f e]
    | ref _ inner _ =>
      simp [SymTy.substRegion, SymTy.allRegions, SymTy.allRegions_substRegion f inner]
    | adt id rs ts cs trs =>
      simp only [SymTy.substRegion, SymTy.allRegions, List.map_append]
      rw [flatMap_attach_eq_map _ SymTy.allRegions,
          flatMap_attach_eq_map _ SymTraitRef.allRegions,
          flatMap_attach_eq_map ts SymTy.allRegions,
          flatMap_attach_eq_map trs SymTraitRef.allRegions]
      simp only [List.flatMap_map, List.map_flatMap]
      rw [flatMap_attach_eq_map ts (fun x => (x.substRegion f).allRegions),
          flatMap_attach_eq_map trs (fun x => (x.substRegion f).allRegions)]
      congr 1
      · congr 1
        apply list_flatMap_eq_of_mem; intro x hx
        have : sizeOf x < sizeOf ts := list_mem_sizeOf_lt hx
        exact SymTy.allRegions_substRegion f x
      · apply list_flatMap_eq_of_mem; intro x hx
        have : sizeOf x < sizeOf trs := list_mem_sizeOf_lt hx
        exact SymTraitRef.allRegions_substRegion f x
    | fnDef _ _ => simp [SymTy.substRegion, SymTy.allRegions]
    | fnPtr inputs output =>
      simp only [SymTy.substRegion, SymTy.allRegions, List.map_append]
      rw [flatMap_attach_eq_map, flatMap_attach_eq_map]
      simp only [List.flatMap_map, List.map_flatMap]
      rw [flatMap_attach_eq_map inputs (fun x => (x.substRegion f).allRegions)]
      congr 1
      · apply list_flatMap_eq_of_mem; intro x hx
        have : sizeOf x < sizeOf inputs := list_mem_sizeOf_lt hx
        exact SymTy.allRegions_substRegion f x
      · exact SymTy.allRegions_substRegion f output
    | traitType tr _ =>
      simp [SymTy.substRegion, SymTy.allRegions, SymTraitRef.allRegions_substRegion f tr]
  termination_by sizeOf t
  decreasing_by
    all_goals simp_wf
    all_goals try omega
end

theorem SymTy.hasNoRegions_substRegion (f : RegionVar → RegionVar) {t : SymTy}
    (h : t.hasNoRegions = true) : (t.substRegion f).hasNoRegions = true := by
  rw [SymTy.hasNoRegions_iff_allRegions_nil] at h ⊢
  rw [SymTy.allRegions_substRegion, h]; rfl

/-! ## Section 4: Total Fuel-Bounded Charon-to-`SymTy` Translator (`SymTy.ofLLBCTy?`) -/

def constIntVal? (c : ConstExpr) : Option Int :=
  match c with
  | ⟨.Integer iv, _⟩ => some iv.value
  | ⟨.Bool b, _⟩ => some (if b then 1 else 0)
  | ⟨.Char ch, _⟩ => some (Int.ofNat ch.val.toNat)
  | ⟨.Cast inner, _⟩ => constIntVal? inner
  | _ => none
termination_by sizeOf c

def constNatVal? (c : ConstExpr) : Option Nat :=
  match constIntVal? c with | some (.ofNat n) => some n | _ => none

private def mapMOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do let y ← f x; let ys ← mapMOption f xs; return y :: ys

mutual
  /-- Total fuel-bounded translator from Charon `MiniRust.LLBC.Ty` to `SymTy`,
      unfolding `TypeDeclKind.Alias` up to `aliasFuel` at De Bruijn region binder depth `regDepth`. -/
  def SymTy.ofLLBCTy? (krate : Crate) (aliasFuel : Nat) (ty : Ty) (regDepth : Nat := 0) : Option SymTy :=
    match ty with
    | .Scalar s => some (.scalar s)
    | .Array elem len => do
      let n ← constNatVal? len
      return .array (← SymTy.ofLLBCTy? krate aliasFuel elem regDepth) n
    | .Slice elem => (SymTy.ofLLBCTy? krate aliasFuel elem regDepth).map .slice
    | .Adt ⟨id, ⟨ts, cs, trs, rs⟩, b⟩ =>
      let isTuple := match b with | some (.Tuple _) => true | _ => false
      if isTuple then
        (SymTy.ofLLBCTyList? krate aliasFuel ts regDepth).map .tuple
      else if b == some .Str then
        some (.slice (.scalar (.Integer (.Unsigned .U8))))
      else
        let td? := (krate.typeDecls[id]?).join
        let isBoxDecl := b == some .Box ||
          (td?.map (fun td => td.itemMeta.langItem == some "OwnedBox")).getD false
        if isBoxDecl then
          match ts with
          | pt :: _ => (SymTy.ofLLBCTy? krate aliasFuel pt regDepth).map .box
          | [] => none
        else
          match td?.map TypeDecl.kind with
          | some (.Alias inner) =>
            match aliasFuel with
            | 0 => none
            | fuel' + 1 => SymTy.ofLLBCTy? krate fuel' (substLLBCTy ⟨ts, cs, trs, rs⟩ inner) regDepth
          | _ => do
            let rs' := rs.map (RegionVar.ofLLBCRegionAt regDepth)
            let ts' ← SymTy.ofLLBCTyList? krate aliasFuel ts regDepth
            let cs' ← mapMOption constIntVal? cs
            let trs' ← SymTraitRef.ofLLBCTraitRefList? krate aliasFuel trs regDepth
            return .adt id rs' ts' cs' trs'
    | .Ref pointee kind reg =>
      (SymTy.ofLLBCTy? krate aliasFuel pointee regDepth).map (.ref (RegionVar.ofLLBCRegionAt regDepth reg) · kind)
    | .RawPtr pointee kind => (SymTy.ofLLBCTy? krate aliasFuel pointee regDepth).map (.rawPtr · kind)
    | .FnDef fp => some (.fnDef fp.erase (fp.generics.regions.map (RegionVar.ofLLBCRegionAt regDepth)))
    | .FnPtr _ _ _ inputs output? br _ => do
      let innerDepth := if br > 0 then regDepth + 1 else regDepth
      let ins ← SymTy.ofLLBCTyList? krate aliasFuel inputs innerDepth
      let out ← SymTy.ofLLBCOptTy? krate aliasFuel output? innerDepth
      return .fnPtr ins out
    | .Pattern base pat => (SymTy.ofLLBCTy? krate aliasFuel base regDepth).map (.pattern · pat.erase)
    | .Never => some .never
    | .TypeVar v => if v.depth == 0 then some (.typeVar v.id) else none
    | .TraitType tr assocId _ =>
      (SymTraitRef.ofLLBCTraitRef? krate aliasFuel tr regDepth).map (.traitType · assocId)
    | .DynTrait _ _ _ _ | .PtrMetadata _ | .Error _ => none
  termination_by (aliasFuel, sizeOf ty)

  def SymTy.ofLLBCOptTy? (krate : Crate) (aliasFuel : Nat) : Option Ty → (regDepth : Nat := 0) → Option SymTy
    | none, _ => some SymTy.unit
    | some o, regDepth => SymTy.ofLLBCTy? krate aliasFuel o regDepth
  termination_by o _ => (aliasFuel, sizeOf o)

  def SymTy.ofLLBCTyList? (krate : Crate) (aliasFuel : Nat) : List Ty → (regDepth : Nat := 0) → Option (List SymTy)
    | [], _ => some []
    | t :: ts, regDepth => do
      return (← SymTy.ofLLBCTy? krate aliasFuel t regDepth) :: (← SymTy.ofLLBCTyList? krate aliasFuel ts regDepth)
  termination_by tys _ => (aliasFuel, sizeOf tys)

  def SymTraitRef.ofLLBCTraitRef? (krate : Crate) (aliasFuel : Nat) (tr : TraitRef) (regDepth : Nat := 0) :
      Option SymTraitRef :=
    match tr with
    | ⟨k, tid, _⟩ =>
      match k with
      | .Clause v => if v.depth == 0 then some (.clause v.id) else none
      | .ParentClause base cid =>
        (SymTraitRef.ofLLBCTraitRef? krate aliasFuel base regDepth).map (.parentClause · cid)
      | .ItemClause base aid cid _ =>
        (SymTraitRef.ofLLBCTraitRef? krate aliasFuel base regDepth).map (.itemClause · aid cid)
      | .TraitImpl ⟨id, ⟨ts, cs, trs, rs⟩⟩ => do
        let rs' := rs.map (RegionVar.ofLLBCRegionAt regDepth)
        let ts' ← SymTy.ofLLBCTyList? krate aliasFuel ts regDepth
        let cs' ← mapMOption constIntVal? cs
        let trs' ← SymTraitRef.ofLLBCTraitRefList? krate aliasFuel trs regDepth
        return .traitImpl id rs' ts' cs' trs'
      | .BuiltinOrAuto _ _ assocTypes _ =>
        (SymTraitRef.ofLLBCAssocTyList? krate aliasFuel assocTypes regDepth).map (.builtinOrAuto tid ·)
      | .SelfId => some .selfId
      | .Dyn | .Unknown _ => none
  termination_by (aliasFuel, sizeOf tr)

  def SymTraitRef.ofLLBCTraitRefList? (krate : Crate) (aliasFuel : Nat) :
      List TraitRef → (regDepth : Nat := 0) → Option (List SymTraitRef)
    | [], _ => some []
    | tr :: rest, regDepth => do
      return (← SymTraitRef.ofLLBCTraitRef? krate aliasFuel tr regDepth) ::
        (← SymTraitRef.ofLLBCTraitRefList? krate aliasFuel rest regDepth)
  termination_by trs _ => (aliasFuel, sizeOf trs)

  def SymTraitRef.ofLLBCAssocTyList? (krate : Crate) (aliasFuel : Nat) :
      List (AssocTypeId × Ty) → (regDepth : Nat := 0) → Option (List (AssocTypeId × SymTy))
    | [], _ => some []
    | (aid, ty) :: rest, regDepth => do
      return (aid, ← SymTy.ofLLBCTy? krate aliasFuel ty regDepth) ::
        (← SymTraitRef.ofLLBCAssocTyList? krate aliasFuel rest regDepth)
  termination_by assocTypes _ => (aliasFuel, sizeOf assocTypes)
end

/-! ## Section 5: Symbolic Places and Symbolic Values (`SymProjElem`, `SymPlace`, `SymVal`) -/

inductive SymProjElem where
  | deref
  | field       (variant? : Option VariantId) (field : FieldId)
  | index       (idx : Option Nat) (fromEnd : Bool := false)
  | subslice    (fromIdx toIdx : Option Nat) (fromEnd : Bool := false)
  | ptrMetadata
  deriving DecidableEq, Repr, Inhabited

inductive SymPlaceRoot where
  | loc    (id : LocalId)
  | global (id : GlobalDeclId)
  deriving DecidableEq, Repr, Inhabited

structure SymPlace where
  root : SymPlaceRoot
  proj : List SymProjElem := []
  deriving DecidableEq, Repr, Inhabited

namespace SymPlace

def ofLocal (id : LocalId) (proj : List SymProjElem := []) : SymPlace := { root := .loc id, proj }
def ofGlobal (id : GlobalDeclId) (proj : List SymProjElem := []) : SymPlace := { root := .global id, proj }
def push (p : SymPlace) (elem : SymProjElem) : SymPlace := { p with proj := p.proj ++ [elem] }
def isLocal (p : SymPlace) : Bool := match p.root with | .loc _ => true | .global _ => false
def localId? (p : SymPlace) : Option LocalId := match p.root with | .loc id => some id | .global _ => none
def globalId? (p : SymPlace) : Option GlobalDeclId := match p.root with | .global id => some id | .loc _ => none

end SymPlace

/-- Symbolic values (`SymVal`) over Charon `0.1.340`. -/
inductive SymVal where
  | bool        (b : Bool)
  | int         (it : IntegerTy) (n : Int)
  | char        (c : Char)
  | fnDef       (fp : TcbFnPtr)
  | tuple       (fields : List SymVal)
  | variant     (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fields : List SymVal)
  | array       (elemTy : SymTy) (elems : List SymVal)
  | slice       (elemTy : SymTy) (elems : List SymVal)
  | box         (inner : SymVal)
  | boxDerefPtr (boxPlace : SymPlace) (innerTy : SymTy)
  | bot         (ty : SymTy)
  | loanMut     (ℓ : LLBC.Loan) (ty : SymTy)
  | borrowMut   (ℓ : LLBC.Loan) (inner : SymVal)
  | loanShr     (ℓ : LLBC.Loan) (snap : SymVal)
  | borrowShr   (ℓ : LLBC.Loan) (ty : SymTy)
  | borrowRes   (ℓ : LLBC.Loan) (ty : SymTy)
  | borrowFake  (ty : SymTy)
  | sym         (σ : SymId) (ty : SymTy)
  | symB        (σ : SymId) (ty : SymTy)
  | ignored     (ty : SymTy)
  deriving Repr

instance : Inhabited SymVal := ⟨.tuple []⟩
abbrev SymVal.unit : SymVal := .tuple []

private def symValEqB : SymVal → SymVal → Bool
  | .bool x1, .bool x2 => decide (x1 = x2)
  | .int t1 n1, .int t2 n2 => decide (t1 = t2) && decide (n1 = n2)
  | .char c1, .char c2 => decide (c1 = c2)
  | .fnDef f1, .fnDef f2 => decide (f1 = f2)
  | .tuple fs1, .tuple fs2 =>
    beqListMem fs1 fs2 (fun x hx y =>
      have : sizeOf x < sizeOf (SymVal.tuple fs1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
      symValEqB x y)
  | .variant t1 v1 d1 fs1, .variant t2 v2 d2 fs2 =>
    decide (t1 = t2) && decide (v1 = v2) && decide (d1 = d2) &&
    beqListMem fs1 fs2 (fun x hx y =>
      have : sizeOf x < sizeOf (SymVal.variant t1 v1 d1 fs1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
      symValEqB x y)
  | .array t1 es1, .array t2 es2 =>
    decide (t1 = t2) && beqListMem es1 es2 (fun x hx y =>
      have : sizeOf x < sizeOf (SymVal.array t1 es1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
      symValEqB x y)
  | .slice t1 es1, .slice t2 es2 =>
    decide (t1 = t2) && beqListMem es1 es2 (fun x hx y =>
      have : sizeOf x < sizeOf (SymVal.slice t1 es1) := by have := list_mem_sizeOf_lt hx; simp_wf; omega
      symValEqB x y)
  | .box i1, .box i2 => symValEqB i1 i2
  | .boxDerefPtr p1 t1, .boxDerefPtr p2 t2 => decide (p1 = p2) && decide (t1 = t2)
  | .bot t1, .bot t2 => decide (t1 = t2)
  | .loanMut l1 t1, .loanMut l2 t2 => decide (l1 = l2) && decide (t1 = t2)
  | .borrowMut l1 i1, .borrowMut l2 i2 => decide (l1 = l2) && symValEqB i1 i2
  | .loanShr l1 s1, .loanShr l2 s2 => decide (l1 = l2) && symValEqB s1 s2
  | .borrowShr l1 t1, .borrowShr l2 t2 => decide (l1 = l2) && decide (t1 = t2)
  | .borrowRes l1 t1, .borrowRes l2 t2 => decide (l1 = l2) && decide (t1 = t2)
  | .borrowFake t1, .borrowFake t2 => decide (t1 = t2)
  | .sym s1 t1, .sym s2 t2 => decide (s1 = s2) && decide (t1 = t2)
  | .symB s1 t1, .symB s2 t2 => decide (s1 = s2) && decide (t1 = t2)
  | .ignored t1, .ignored t2 => decide (t1 = t2)
  | _, _ => false
termination_by a => sizeOf a

private theorem symValEqB_sound (a b : SymVal) (h : symValEqB a b = true) : a = b := by
  rw [symValEqB.eq_def] at h
  split at h <;> try exact Bool.noConfusion h
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · subst h; rfl
  · rw [h.1, h.2]
  · subst h; rfl
  · subst h; rfl
  · rw [beqListMem_sound _ _ _ (fun x _ y => symValEqB_sound x y) h]
  · rw [h.1.1.1, h.1.1.2, h.1.2, beqListMem_sound _ _ _ (fun x _ y => symValEqB_sound x y) h.2]
  · rw [h.1, beqListMem_sound _ _ _ (fun x _ y => symValEqB_sound x y) h.2]
  · rw [h.1, beqListMem_sound _ _ _ (fun x _ y => symValEqB_sound x y) h.2]
  · rw [symValEqB_sound _ _ h]
  · rw [h.1, h.2]
  · subst h; rfl
  · rw [h.1, h.2]
  · rw [h.1, symValEqB_sound _ _ h.2]
  · rw [h.1, symValEqB_sound _ _ h.2]
  · rw [h.1, h.2]
  · rw [h.1, h.2]
  · subst h; rfl
  · rw [h.1, h.2]
  · rw [h.1, h.2]
  · subst h; rfl
termination_by sizeOf a

private theorem symValEqB_refl (a : SymVal) : symValEqB a a = true := by
  cases a <;> simp [symValEqB]
  case tuple => exact beqListMem_refl _ _ (fun x _ => symValEqB_refl x)
  case variant => exact beqListMem_refl _ _ (fun x _ => symValEqB_refl x)
  case array => exact beqListMem_refl _ _ (fun x _ => symValEqB_refl x)
  case slice => exact beqListMem_refl _ _ (fun x _ => symValEqB_refl x)
  case box => exact symValEqB_refl _
  case borrowMut => exact symValEqB_refl _
  case loanShr => exact symValEqB_refl _
termination_by sizeOf a

instance : DecidableEq SymVal := decEq_of_beq_lawful symValEqB symValEqB_sound symValEqB_refl
instance : BEq SymVal := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq SymVal where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl

namespace SymVal

def mkSym (σ : SymId) (ty : SymTy) : SymVal := if ty.hasBorrows then .symB σ ty else .sym σ ty

private def tyList? : (fs : List SymVal) → (∀ f ∈ fs, Option SymTy) → Option (List SymTy)
  | [], _ => some []
  | f :: fs, g => do return (← g f (.head _)) :: (← tyList? fs (fun z hz => g z (.tail _ hz)))

/-- Recover the symbolic type of `v` when uniquely determined by `v`. -/
def ty? : SymVal → Option SymTy
  | .bool _ => some (.scalar .Bool)
  | .int it _ => some (.scalar (.Integer it))
  | .char _ => some (.scalar .Char)
  | .fnDef fp => some (.fnDef fp [])
  | .tuple fields =>
    (tyList? fields (fun f hf =>
      have : sizeOf f < sizeOf (SymVal.tuple fields) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
      f.ty?)).map .tuple
  | .variant _ _ _ _ => none
  | .array elemTy elems => some (.array elemTy elems.length)
  | .slice elemTy _ => some (.slice elemTy)
  | .box inner => inner.ty?.map .box
  | .boxDerefPtr _ innerTy => some (.rawPtr innerTy .Mut)
  | .bot ty | .loanMut _ ty | .sym _ ty | .symB _ ty | .ignored ty => some ty
  | .borrowMut _ inner => inner.ty?.map (fun t => .ref .erased t .Mut)
  | .loanShr _ snap => snap.ty?
  | .borrowShr _ ty => some (.ref .erased ty .Shared)
  | .borrowRes _ ty => some (.ref .erased ty .Mut)
  | .borrowFake ty => some (.ref .erased ty .Shared)
termination_by v => sizeOf v

def isPlain : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .sym _ _ => true
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.isPlain
  | .box inner => inner.isPlain
  | _ => false
termination_by v => sizeOf v

def isPlainOrBot : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .sym _ _ | .bot _ => true
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.isPlainOrBot
  | .box inner => inner.isPlainOrBot
  | _ => false
termination_by v => sizeOf v

def isConcrete : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .bot _ | .loanMut _ _
  | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ => true
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.isConcrete
  | .box inner | .borrowMut _ inner | .loanShr _ inner => inner.isConcrete
  | _ => false
termination_by v => sizeOf v

def isEnvVal : SymVal → Bool
  | .ignored _ => false
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.isEnvVal
  | .box inner | .borrowMut _ inner | .loanShr _ inner => inner.isEnvVal
  | _ => true
termination_by v => sizeOf v

def hasLoans : SymVal → Bool
  | .loanMut _ _ | .loanShr _ _ => true
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.hasLoans
  | .box inner | .borrowMut _ inner => inner.hasLoans
  | _ => false
termination_by v => sizeOf v

def hasNoLoans (v : SymVal) : Bool := !v.hasLoans

def hasBorrows : SymVal → Bool
  | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .symB _ _ => true
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.hasBorrows
  | .box inner | .loanShr _ inner => inner.hasBorrows
  | _ => false
termination_by v => sizeOf v

def hasNoBorrows (v : SymVal) : Bool := !v.hasBorrows

def hasOuterLoan : SymVal → Bool
  | .loanMut _ _ | .loanShr _ _ => true
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.hasOuterLoan
  | _ => false
termination_by v => sizeOf v

def hasNoLoansOrBorrows (v : SymVal) : Bool := !v.hasLoans && !v.hasBorrows

def containsLoan (ℓ : LLBC.Loan) : SymVal → Bool
  | .loanMut ℓ' _ | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ == ℓ'
  | .borrowMut ℓ' inner | .loanShr ℓ' inner => (ℓ == ℓ') || inner.containsLoan ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.containsLoan ℓ
  | .box inner => inner.containsLoan ℓ
  | _ => false
termination_by v => sizeOf v

def containsLoanMut (ℓ : LLBC.Loan) : SymVal → Bool
  | .loanMut ℓ' _ => ℓ == ℓ'
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.containsLoanMut ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.containsLoanMut ℓ
  | _ => false
termination_by v => sizeOf v

def containsLoanShr (ℓ : LLBC.Loan) : SymVal → Bool
  | .loanShr ℓ' inner => (ℓ == ℓ') || inner.containsLoanShr ℓ
  | .borrowMut _ inner | .box inner => inner.containsLoanShr ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.containsLoanShr ℓ
  | _ => false
termination_by v => sizeOf v

def containsBorrowMut (ℓ : LLBC.Loan) : SymVal → Bool
  | .borrowMut ℓ' inner => (ℓ == ℓ') || inner.containsBorrowMut ℓ
  | .loanShr _ inner | .box inner => inner.containsBorrowMut ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.containsBorrowMut ℓ
  | _ => false
termination_by v => sizeOf v

def containsBorrowShrRes (ℓ : LLBC.Loan) : SymVal → Bool
  | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ == ℓ'
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.containsBorrowShrRes ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.containsBorrowShrRes ℓ
  | _ => false
termination_by v => sizeOf v

def containsBorrowRes (ℓ : LLBC.Loan) : SymVal → Bool
  | .borrowRes ℓ' _ => ℓ == ℓ'
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.containsBorrowRes ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.containsBorrowRes ℓ
  | _ => false
termination_by v => sizeOf v

def containsSym (σ : SymId) : SymVal → Bool
  | .sym σ' _ | .symB σ' _ => σ == σ'
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.containsSym σ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.containsSym σ
  | _ => false
termination_by v => sizeOf v

def allSyms : SymVal → List SymId
  | .sym σ _ | .symB σ _ => [σ]
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.allSyms
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.flatMap fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.allSyms
  | _ => []
termination_by v => sizeOf v

def allLoansShr : SymVal → List LLBC.Loan
  | .loanShr ℓ inner => ℓ :: inner.allLoansShr
  | .borrowMut _ inner | .box inner => inner.allLoansShr
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.flatMap fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.allLoansShr
  | _ => []
termination_by v => sizeOf v

def substLoan (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) : SymVal :=
  match v with
  | .tuple fs => .tuple (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.substLoan ℓ_new ℓ_old)
  | .variant tid vid disc fs => .variant tid vid disc (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.substLoan ℓ_new ℓ_old)
  | .array ty es => .array ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; e.substLoan ℓ_new ℓ_old)
  | .slice ty es => .slice ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; e.substLoan ℓ_new ℓ_old)
  | .box inner => .box (inner.substLoan ℓ_new ℓ_old)
  | .loanMut ℓ ty => .loanMut (if ℓ == ℓ_old then ℓ_new else ℓ) ty
  | .borrowMut ℓ inner => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (inner.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ snap => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (snap.substLoan ℓ_new ℓ_old)
  | .borrowShr ℓ ty => .borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ) ty
  | .borrowRes ℓ ty => .borrowRes (if ℓ == ℓ_old then ℓ_new else ℓ) ty
  | other => other
termination_by sizeOf v

def substSym (σ : SymId) (w : SymVal) (v : SymVal) : SymVal :=
  match v with
  | .sym σ' ty => if σ' == σ then w else .sym σ' ty
  | .symB σ' ty => if σ' == σ then w else .symB σ' ty
  | .tuple fs => .tuple (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; substSym σ w f)
  | .variant tid vid disc fs => .variant tid vid disc (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; substSym σ w f)
  | .array ty es => .array ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; substSym σ w e)
  | .slice ty es => .slice ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; substSym σ w e)
  | .box inner => .box (substSym σ w inner)
  | .borrowMut ℓ inner => .borrowMut ℓ (substSym σ w inner)
  | .loanShr ℓ snap => .loanShr ℓ (substSym σ w snap)
  | other => other
termination_by sizeOf v

def substSymB (σ_new σ_old : SymId) (v : SymVal) : SymVal :=
  match v with
  | .symB σ ty => .symB (if σ == σ_old then σ_new else σ) ty
  | .tuple fs => .tuple (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.substSymB σ_new σ_old)
  | .variant tid vid disc fs => .variant tid vid disc (fs.attach.map fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.substSymB σ_new σ_old)
  | .array ty es => .array ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; e.substSymB σ_new σ_old)
  | .slice ty es => .slice ty (es.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he; e.substSymB σ_new σ_old)
  | .box inner => .box (inner.substSymB σ_new σ_old)
  | .borrowMut ℓ inner => .borrowMut ℓ (inner.substSymB σ_new σ_old)
  | .loanShr ℓ snap => .loanShr ℓ (snap.substSymB σ_new σ_old)
  | other => other
termination_by sizeOf v

def substRegion (f : RegionVar → RegionVar) (v : SymVal) : SymVal :=
  match v with
  | .tuple fs => .tuple (fs.attach.map fun ⟨x, hx⟩ => have : sizeOf x < sizeOf fs := list_mem_sizeOf_lt hx; x.substRegion f)
  | .variant tid vid disc fs => .variant tid vid disc (fs.attach.map fun ⟨x, hx⟩ => have : sizeOf x < sizeOf fs := list_mem_sizeOf_lt hx; x.substRegion f)
  | .array ty es => .array (ty.substRegion f) (es.attach.map fun ⟨x, hx⟩ => have : sizeOf x < sizeOf es := list_mem_sizeOf_lt hx; x.substRegion f)
  | .slice ty es => .slice (ty.substRegion f) (es.attach.map fun ⟨x, hx⟩ => have : sizeOf x < sizeOf es := list_mem_sizeOf_lt hx; x.substRegion f)
  | .box inner => .box (inner.substRegion f)
  | .boxDerefPtr p ty => .boxDerefPtr p (ty.substRegion f)
  | .bot ty => .bot (ty.substRegion f)
  | .loanMut ℓ ty => .loanMut ℓ (ty.substRegion f)
  | .borrowMut ℓ inner => .borrowMut ℓ (inner.substRegion f)
  | .loanShr ℓ snap => .loanShr ℓ (snap.substRegion f)
  | .borrowShr ℓ ty => .borrowShr ℓ (ty.substRegion f)
  | .borrowRes ℓ ty => .borrowRes ℓ (ty.substRegion f)
  | .borrowFake ty => .borrowFake (ty.substRegion f)
  | .sym σ ty => .sym σ (ty.substRegion f)
  | .symB σ ty => .symB σ (ty.substRegion f)
  | .ignored ty => .ignored (ty.substRegion f)
  | other => other
termination_by sizeOf v

theorem isPlain_imp_isPlainOrBot (v : SymVal) (h : v.isPlain = true) : v.isPlainOrBot = true := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => simp [isPlainOrBot]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ => simp [isPlain] at h
  | box inner => simpa [isPlainOrBot] using isPlain_imp_isPlainOrBot inner (by simpa [isPlain] using h)
  | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
    simp only [isPlain, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [isPlainOrBot, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩
    have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
    exact isPlain_imp_isPlainOrBot f (h ⟨f, hf⟩)
termination_by sizeOf v

theorem isPlainOrBot_imp_hasLoans_false (v : SymVal) (h : v.isPlainOrBot = true) :
    v.hasLoans = false := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ | bot _ => simp [hasLoans]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ => simp [isPlainOrBot] at h
  | box inner => simpa [hasLoans] using isPlainOrBot_imp_hasLoans_false inner (by simpa [isPlainOrBot] using h)
  | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
    simp only [isPlainOrBot, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩
    have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
    exact isPlainOrBot_imp_hasLoans_false f (h ⟨f, hf⟩)
termination_by sizeOf v

theorem isPlainOrBot_imp_hasBorrows_false (v : SymVal) (h : v.isPlainOrBot = true) :
    v.hasBorrows = false := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ | bot _ => simp [hasBorrows]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ => simp [isPlainOrBot] at h
  | box inner => simpa [hasBorrows] using isPlainOrBot_imp_hasBorrows_false inner (by simpa [isPlainOrBot] using h)
  | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
    simp only [isPlainOrBot, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩
    have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
    exact isPlainOrBot_imp_hasBorrows_false f (h ⟨f, hf⟩)
termination_by sizeOf v

theorem hasOuterLoan_imp_hasLoans (v : SymVal) (h : v.hasOuterLoan = true) :
    v.hasLoans = true := by
  cases v with
  | loanMut _ _ | loanShr _ _ => simp [hasLoans]
  | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
    simp only [hasOuterLoan, List.any_eq_true, List.mem_attach] at h
    rcases h with ⟨⟨f, hf⟩, _, hfl⟩
    simp only [hasLoans, List.any_eq_true, List.mem_attach]
    have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
    exact ⟨⟨f, hf⟩, trivial, hasOuterLoan_imp_hasLoans f hfl⟩
  | bool _ | int _ _ | char _ | fnDef _ | box _ | boxDerefPtr _ _ | bot _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | symB _ _ | ignored _ => simp [hasOuterLoan] at h
termination_by sizeOf v

end SymVal

/-! ## Section 6: Region Abstractions, Local Slots, & Symbolic State -/

inductive AbsProjKind where
  | projLoans | projBorrows | loanMut | borrowMut | loanShr | borrowShr | symProj
  deriving DecidableEq, Repr, Inhabited

/-- Entry inside a `RegionAbs`, including `symProj` 0-`HiTy` symbolic projection links. -/
inductive AbsProjEntry where
  | projLoans   (σ : SymId) (ty : SymTy) (regions : List RegionVar)
  | projBorrows (σ : SymId) (ty : SymTy) (regions : List RegionVar)
  | loanMut     (ℓ : LLBC.Loan) (ty : SymTy)
  | borrowMut   (ℓ : LLBC.Loan) (val : SymVal)
  | loanShr     (ℓ : LLBC.Loan) (snap : SymVal)
  | borrowShr   (ℓ : LLBC.Loan) (ty : SymTy)
  | symProj     (σ : SymId) (ty : SymTy) (regions : List RegionVar) (isLoan : Bool := false)
  deriving DecidableEq, Repr

instance : Inhabited AbsProjEntry := ⟨.loanMut 0 .never⟩
instance : BEq AbsProjEntry := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq AbsProjEntry where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl

namespace AbsProjEntry

def kind : AbsProjEntry → AbsProjKind
  | .projLoans _ _ _ => .projLoans | .projBorrows _ _ _ => .projBorrows
  | .loanMut _ _ => .loanMut | .borrowMut _ _ => .borrowMut
  | .loanShr _ _ => .loanShr | .borrowShr _ _ => .borrowShr
  | .symProj _ _ _ _ => .symProj

def symId? : AbsProjEntry → Option SymId
  | .projLoans σ _ _ | .projBorrows σ _ _ | .symProj σ _ _ _ => some σ | _ => none

def loan? : AbsProjEntry → Option LLBC.Loan
  | .loanMut ℓ _ | .borrowMut ℓ _ | .loanShr ℓ _ | .borrowShr ℓ _ => some ℓ | _ => none

def ty? : AbsProjEntry → Option SymTy
  | .projLoans _ ty _ | .projBorrows _ ty _ | .loanMut _ ty | .borrowShr _ ty
  | .symProj _ ty _ _ => some ty
  | .borrowMut _ val => val.ty?.map (fun t => .ref .erased t .Mut)
  | .loanShr _ snap => snap.ty?

def regions : AbsProjEntry → List RegionVar
  | .projLoans _ _ rs | .projBorrows _ _ rs | .symProj _ _ rs _ => rs | _ => []

def isActiveLoan : AbsProjEntry → Bool
  | .projLoans _ _ _ | .loanMut _ _ | .loanShr _ _ => true
  | .symProj _ _ _ isLoan => isLoan
  | .projBorrows _ _ _ | .borrowMut _ _ | .borrowShr _ _ => false

def containsLoan (ℓ : LLBC.Loan) : AbsProjEntry → Bool
  | .loanMut ℓ' _ | .borrowShr ℓ' _ => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | _ => false

def containsLoanMut (ℓ : LLBC.Loan) : AbsProjEntry → Bool
  | .loanMut ℓ' _ => ℓ == ℓ'
  | .borrowMut _ v | .loanShr _ v => v.containsLoanMut ℓ
  | _ => false

def containsLoanShr (ℓ : LLBC.Loan) : AbsProjEntry → Bool
  | .loanShr ℓ' snap => (ℓ == ℓ') || snap.containsLoanShr ℓ
  | .borrowMut _ v => v.containsLoanShr ℓ
  | _ => false

def containsBorrowMut (ℓ : LLBC.Loan) : AbsProjEntry → Bool
  | .borrowMut ℓ' v => (ℓ == ℓ') || v.containsBorrowMut ℓ
  | .loanShr _ snap => snap.containsBorrowMut ℓ
  | _ => false

def containsBorrowShrRes (ℓ : LLBC.Loan) : AbsProjEntry → Bool
  | .borrowShr ℓ' _ => ℓ == ℓ'
  | .borrowMut _ v | .loanShr _ v => v.containsBorrowShrRes ℓ
  | _ => false

def containsSym (σ : SymId) : AbsProjEntry → Bool
  | .projLoans σ' _ _ | .projBorrows σ' _ _ | .symProj σ' _ _ _ => σ == σ'
  | .borrowMut _ v | .loanShr _ v => v.containsSym σ
  | _ => false

def substLoan (ℓ_new ℓ_old : LLBC.Loan) : AbsProjEntry → AbsProjEntry
  | .loanMut ℓ ty => .loanMut (if ℓ == ℓ_old then ℓ_new else ℓ) ty
  | .borrowMut ℓ v => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ s => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (s.substLoan ℓ_new ℓ_old)
  | .borrowShr ℓ ty => .borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ) ty
  | e => e

def substSym (σ : SymId) (w : SymVal) : AbsProjEntry → AbsProjEntry
  | .borrowMut ℓ v => .borrowMut ℓ (SymVal.substSym σ w v)
  | .loanShr ℓ s => .loanShr ℓ (SymVal.substSym σ w s)
  | e => e

def substSymB (σ_new σ_old : SymId) : AbsProjEntry → AbsProjEntry
  | .projLoans σ ty rs => .projLoans (if σ == σ_old then σ_new else σ) ty rs
  | .projBorrows σ ty rs => .projBorrows (if σ == σ_old then σ_new else σ) ty rs
  | .symProj σ ty rs il => .symProj (if σ == σ_old then σ_new else σ) ty rs il
  | .borrowMut ℓ v => .borrowMut ℓ (v.substSymB σ_new σ_old)
  | .loanShr ℓ s => .loanShr ℓ (s.substSymB σ_new σ_old)
  | e => e

def substRegion (f : RegionVar → RegionVar) : AbsProjEntry → AbsProjEntry
  | .projLoans σ ty rs => .projLoans σ (ty.substRegion f) (rs.map f)
  | .projBorrows σ ty rs => .projBorrows σ (ty.substRegion f) (rs.map f)
  | .loanMut ℓ ty => .loanMut ℓ (ty.substRegion f)
  | .borrowMut ℓ v => .borrowMut ℓ (v.substRegion f)
  | .loanShr ℓ s => .loanShr ℓ (s.substRegion f)
  | .borrowShr ℓ ty => .borrowShr ℓ (ty.substRegion f)
  | .symProj σ ty rs il => .symProj σ (ty.substRegion f) (rs.map f) (isLoan := il)

end AbsProjEntry

/-- Region abstraction `A_id(regions) { entries }` in a DAG of region abstractions.
    (`'static` globals live on `SymState.staticLoans` rather than region abstractions.) -/
structure RegionAbs where
  id      : AbsId
  regions : List RegionVar := []
  parents : List AbsId := []
  entries : List AbsProjEntry := []
  canEnd  : Bool := true
  deriving DecidableEq, Repr, Inhabited

instance : BEq RegionAbs := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq RegionAbs where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl

namespace RegionAbs

def hasNoLoans (A : RegionAbs) : Bool := A.entries.all fun e => !e.isActiveLoan
def canEndNow (A : RegionAbs) : Bool := A.canEnd && A.hasNoLoans && A.parents.isEmpty
def containsLoan (ℓ : LLBC.Loan) (A : RegionAbs) : Bool := A.entries.any (·.containsLoan ℓ)
def containsLoanMut (ℓ : LLBC.Loan) (A : RegionAbs) : Bool := A.entries.any (·.containsLoanMut ℓ)
def containsLoanShr (ℓ : LLBC.Loan) (A : RegionAbs) : Bool := A.entries.any (·.containsLoanShr ℓ)
def containsBorrowMut (ℓ : LLBC.Loan) (A : RegionAbs) : Bool := A.entries.any (·.containsBorrowMut ℓ)
def containsBorrowShrRes (ℓ : LLBC.Loan) (A : RegionAbs) : Bool := A.entries.any (·.containsBorrowShrRes ℓ)
def containsSym (σ : SymId) (A : RegionAbs) : Bool := A.entries.any (·.containsSym σ)

def removeParent (aid : AbsId) (A : RegionAbs) : RegionAbs :=
  { A with parents := A.parents.filter (· != aid) }

def rewriteParent (a_new a_old : AbsId) (A : RegionAbs) : RegionAbs :=
  { A with parents := A.parents.map (fun id => if id == a_old then a_new else id) }

def substLoan (ℓ_new ℓ_old : LLBC.Loan) (A : RegionAbs) : RegionAbs :=
  { A with entries := A.entries.map (AbsProjEntry.substLoan ℓ_new ℓ_old) }

def substSym (σ : SymId) (w : SymVal) (A : RegionAbs) : RegionAbs :=
  { A with entries := A.entries.map (AbsProjEntry.substSym σ w) }

def substSymB (σ_new σ_old : SymId) (A : RegionAbs) : RegionAbs :=
  { A with entries := A.entries.map (AbsProjEntry.substSymB σ_new σ_old) }

def substRegion (f : RegionVar → RegionVar) (A : RegionAbs) : RegionAbs :=
  { A with regions := A.regions.map f, entries := A.entries.map (AbsProjEntry.substRegion f) }

@[simp] theorem removeParent_id (aid : AbsId) (A : RegionAbs) : (A.removeParent aid).id = A.id := rfl
@[simp] theorem removeParent_regions (aid : AbsId) (A : RegionAbs) : (A.removeParent aid).regions = A.regions := rfl
@[simp] theorem removeParent_entries (aid : AbsId) (A : RegionAbs) : (A.removeParent aid).entries = A.entries := rfl
@[simp] theorem removeParent_canEnd (aid : AbsId) (A : RegionAbs) : (A.removeParent aid).canEnd = A.canEnd := rfl
@[simp] theorem removeParent_hasNoLoans (aid : AbsId) (A : RegionAbs) : (A.removeParent aid).hasNoLoans = A.hasNoLoans := rfl
@[simp] theorem removeParent_containsLoan (ℓ : LLBC.Loan) (aid : AbsId) (A : RegionAbs) :
    (A.removeParent aid).containsLoan ℓ = A.containsLoan ℓ := rfl
@[simp] theorem removeParent_containsSym (σ : SymId) (aid : AbsId) (A : RegionAbs) :
    (A.removeParent aid).containsSym σ = A.containsSym σ := rfl

@[simp] theorem rewriteParent_id (a_new a_old : AbsId) (A : RegionAbs) : (A.rewriteParent a_new a_old).id = A.id := rfl
@[simp] theorem rewriteParent_regions (a_new a_old : AbsId) (A : RegionAbs) : (A.rewriteParent a_new a_old).regions = A.regions := rfl
@[simp] theorem rewriteParent_entries (a_new a_old : AbsId) (A : RegionAbs) : (A.rewriteParent a_new a_old).entries = A.entries := rfl
@[simp] theorem rewriteParent_canEnd (a_new a_old : AbsId) (A : RegionAbs) : (A.rewriteParent a_new a_old).canEnd = A.canEnd := rfl
@[simp] theorem rewriteParent_hasNoLoans (a_new a_old : AbsId) (A : RegionAbs) : (A.rewriteParent a_new a_old).hasNoLoans = A.hasNoLoans := rfl
@[simp] theorem rewriteParent_containsLoan (ℓ : LLBC.Loan) (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteParent a_new a_old).containsLoan ℓ = A.containsLoan ℓ := rfl
@[simp] theorem rewriteParent_containsSym (σ : SymId) (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteParent a_new a_old).containsSym σ = A.containsSym σ := rfl

end RegionAbs

inductive LocalSlot where
  | dead (ty : SymTy)
  | live (val : SymVal)
  deriving DecidableEq, Repr

instance : Inhabited LocalSlot := ⟨.dead .never⟩
instance : BEq LocalSlot := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq LocalSlot where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl

namespace LocalSlot

def ty? : LocalSlot → Option SymTy | .dead ty => some ty | .live val => val.ty?
def val? : LocalSlot → Option SymVal | .dead _ => none | .live val => some val
def isLive : LocalSlot → Bool | .live _ => true | .dead _ => false
def isDead : LocalSlot → Bool | .dead _ => true | .live _ => false
def containsLoan (ℓ : LLBC.Loan) : LocalSlot → Bool | .dead _ => false | .live val => val.containsLoan ℓ
def containsSym (σ : SymId) : LocalSlot → Bool | .dead _ => false | .live val => val.containsSym σ
def substLoan (ℓ_new ℓ_old : LLBC.Loan) : LocalSlot → LocalSlot | .dead ty => .dead ty | .live val => .live (val.substLoan ℓ_new ℓ_old)
def substSym (σ : SymId) (w : SymVal) : LocalSlot → LocalSlot | .dead ty => .dead ty | .live val => .live (SymVal.substSym σ w val)
def substSymB (σ_new σ_old : SymId) : LocalSlot → LocalSlot | .dead ty => .dead ty | .live val => .live (val.substSymB σ_new σ_old)
def substRegion (f : RegionVar → RegionVar) : LocalSlot → LocalSlot | .dead ty => .dead (ty.substRegion f) | .live val => .live (val.substRegion f)

end LocalSlot

/-- Unified symbolic state `Ω` for `LLBC#` over Charon `0.1.340`. -/
structure SymState where
  locals      : Std.ExtTreeMap LocalId LocalSlot compare := ∅
  anons       : Std.ExtTreeMap LLBC.Unnamed SymVal compare := ∅
  staticLoans : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅
  abs         : List RegionAbs := []

namespace SymState

def empty : SymState := { locals := ∅, anons := ∅, staticLoans := ∅, abs := [] }
instance : Inhabited SymState := ⟨empty⟩

def getLocal? (Ω : SymState) (id : LocalId) : Option LocalSlot := Ω.locals[id]?
def setLocal (Ω : SymState) (id : LocalId) (slot : LocalSlot) : SymState := { Ω with locals := Ω.locals.insert id slot }
def eraseLocal (Ω : SymState) (id : LocalId) : SymState := { Ω with locals := Ω.locals.erase id }

def getAnon? (Ω : SymState) (u : LLBC.Unnamed) : Option SymVal := Ω.anons[u]?
def setAnon (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) : SymState := { Ω with anons := Ω.anons.insert u v }
def eraseAnon (Ω : SymState) (u : LLBC.Unnamed) : SymState := { Ω with anons := Ω.anons.erase u }

def getStaticLoan? (Ω : SymState) (ℓ : LLBC.Loan) : Option SymTy := Ω.staticLoans[ℓ]?
def setStaticLoan (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) : SymState := { Ω with staticLoans := Ω.staticLoans.insert ℓ ty }

def findAbs? (Ω : SymState) (aid : AbsId) : Option RegionAbs := Ω.abs.find? (fun A => A.id == aid)
def pushAbs (Ω : SymState) (A : RegionAbs) : SymState := { Ω with abs := Ω.abs ++ [A] }
def pushAbsList (Ω : SymState) (As : List RegionAbs) : SymState := { Ω with abs := Ω.abs ++ As }
def removeAbs (Ω : SymState) (aid : AbsId) : SymState := { Ω with abs := Ω.abs.filter (fun A => A.id != aid) }
def updateAbsEntries (Ω : SymState) (aid : AbsId) (entries' : List AbsProjEntry) : SymState :=
  { Ω with abs := Ω.abs.map (fun A => if A.id == aid then { A with entries := entries' } else A) }
def removeParentAll (Ω : SymState) (aid : AbsId) : SymState := { Ω with abs := Ω.abs.map (RegionAbs.removeParent aid) }
def rewriteParentAll (Ω : SymState) (a_new a_old : AbsId) : SymState :=
  { Ω with abs := Ω.abs.map (RegionAbs.rewriteParent a_new a_old) }

def substLoan (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) : SymState :=
  { Ω with
    locals := Ω.locals.map (fun _ slot => slot.substLoan ℓ_new ℓ_old)
    anons := Ω.anons.map (fun _ val => val.substLoan ℓ_new ℓ_old)
    abs := Ω.abs.map (RegionAbs.substLoan ℓ_new ℓ_old) }

def substSym (Ω : SymState) (σ : SymId) (w : SymVal) : SymState :=
  { Ω with
    locals := Ω.locals.map (fun _ slot => slot.substSym σ w)
    anons := Ω.anons.map (fun _ val => SymVal.substSym σ w val)
    abs := Ω.abs.map (RegionAbs.substSym σ w) }

def substSymB (Ω : SymState) (σ_new σ_old : SymId) : SymState :=
  { Ω with
    locals := Ω.locals.map (fun _ slot => slot.substSymB σ_new σ_old)
    anons := Ω.anons.map (fun _ val => val.substSymB σ_new σ_old)
    abs := Ω.abs.map (RegionAbs.substSymB σ_new σ_old) }

@[ext]
theorem ext {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (habs : Ω₁.abs = Ω₂.abs) : Ω₁ = Ω₂ := by
  cases Ω₁; cases Ω₂; simp_all

@[simp] theorem getLocal?_empty (id : LocalId) : empty.getLocal? id = none := Std.ExtTreeMap.getElem?_empty
@[simp] theorem getAnon?_empty (u : LLBC.Unnamed) : empty.getAnon? u = none := Std.ExtTreeMap.getElem?_empty
@[simp] theorem getStaticLoan?_empty (ℓ : LLBC.Loan) : empty.getStaticLoan? ℓ = none := Std.ExtTreeMap.getElem?_empty
@[simp] theorem empty_abs : empty.abs = [] := rfl
@[simp] theorem setLocal_abs (Ω : SymState) (id : LocalId) (s : LocalSlot) : (Ω.setLocal id s).abs = Ω.abs := rfl
@[simp] theorem eraseLocal_abs (Ω : SymState) (id : LocalId) : (Ω.eraseLocal id).abs = Ω.abs := rfl
@[simp] theorem setAnon_abs (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) : (Ω.setAnon u v).abs = Ω.abs := rfl
@[simp] theorem eraseAnon_abs (Ω : SymState) (u : LLBC.Unnamed) : (Ω.eraseAnon u).abs = Ω.abs := rfl
@[simp] theorem setStaticLoan_abs (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) : (Ω.setStaticLoan ℓ ty).abs = Ω.abs := rfl
@[simp] theorem pushAbs_locals (Ω : SymState) (A : RegionAbs) : (Ω.pushAbs A).locals = Ω.locals := rfl
@[simp] theorem pushAbs_anons (Ω : SymState) (A : RegionAbs) : (Ω.pushAbs A).anons = Ω.anons := rfl
@[simp] theorem pushAbs_staticLoans (Ω : SymState) (A : RegionAbs) : (Ω.pushAbs A).staticLoans = Ω.staticLoans := rfl

end SymState

end Aeneas.Sym
