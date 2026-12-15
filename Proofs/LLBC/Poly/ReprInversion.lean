import PolyMiniRust.HasRepr
import PolyMiniRust.Resolve
import Proofs.PolyMiniRust.Proofs

/-!
# Representation Inversion, Program Monotonicity, and `resolvePoly?` Well-Formedness

Provides the declarative bridge between `MiniRust.Poly` (`HasRepr`, `OracleValid`,
`traitsStubProgram`, `resolvePoly?`) and downstream LLBC soundness modules:

1. **Section 1: Program-Monotonicity (`ProgramTraitsSub`)** of `LayoutStrategy.checkWf`,
   `PointeeInfo.checkWf`, `PtrType.checkWf`, `Ty.checkWf` / `Ty.Wf`, `checkPointeeRepr`,
   `AdtHasRepr`, and `OracleValid`, plus `traitsStubProgram` trait-map transfer lemmas.
2. **Section 2: Declarative `AdtHasRepr` Inversion Lemmas** (`inv_opaque`, `inv_struct`,
   `inv_enum`, `inv_union`) unpacking field correspondence, alignment, `PointeeInfo`,
   `UnsafeCell`, `freeze`, `unpin`, and `inhabited` without unfolding checkers downstream.
3. **Section 3: `resolvePoly?` Well-Formedness & `AdtHasRepr` Bridge** (`MonoEnvWf`,
   `resolvePoly?_layout`, `resolvePoly?_wf`, `resolvePoly?_adt_hasRepr`, and constructor
   unfolding lemmas for `PolyTyDef`).
-/

namespace LLBC.Poly

open Specr MiniRust MiniRust.Poly

/-! ## Private Helpers: `Except`, `forIn`, `BEq`→`Eq`, and Power-of-Two Alignment -/

section Helpers

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem wf_isOk_iff {α : Type} {x : Except String α} :
    x.isOk = true ↔ ∃ a, x = .ok a := by
  cases x with
  | error _ => simp [Except.isOk, Except.toBool]
  | ok a => simp [Except.isOk, Except.toBool]

private theorem wf_isOk_unit_iff {x : Except String Unit} :
    x.isOk = true ↔ x = .ok () := by
  cases x with
  | error _ => simp [Except.isOk, Except.toBool]
  | ok u => cases u; simp [Except.isOk, Except.toBool]

private theorem ensureWfPure_ok (b : Bool) (msg : String)
    (h : MiniRust.ensureWfPure b msg = .ok ()) : b = true := by
  unfold MiniRust.ensureWfPure at h
  cases b <;> simp_all

private theorem ensureWfPure_of_true (msg : String) :
    MiniRust.ensureWfPure true msg = .ok () := rfl

private theorem eq_of_bne_false {α : Type} [BEq α] (a b : α)
    (h : (a != b) = false) : (a == b) = true := by
  cases hab : (a == b) with
  | true => rfl
  | false => simp [bne, hab] at h

private theorem forIn_list_unit_all {α : Type} (xs : List α)
    (step : α → Except String Unit)
    (h : forIn xs () (fun x _ => do step x; pure (.yield ())) = .ok ()) :
    ∀ x ∈ xs, step x = .ok () := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    intro x hx
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hs : step hd with
    | error e => simp [hs] at h
    | ok u =>
      cases u
      simp [hs, pure, Except.pure] at h
      cases hx with
      | head => exact hs
      | tail _ htl => exact ih h x htl

private theorem forIn_list_unit_mono {α : Type} (xs : List α)
    (step1 step2 : α → Except String Unit)
    (hmono : ∀ x ∈ xs, step1 x = .ok () → step2 x = .ok ())
    (h : forIn xs () (fun x _ => do step1 x; pure (.yield ())) = .ok ()) :
    forIn xs () (fun x _ => do step2 x; pure (.yield ())) = .ok () := by
  induction xs with
  | nil => exact h
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h ⊢
    cases hs1 : step1 hd with
    | error e => simp [hs1] at h
    | ok u =>
      cases u
      simp [hs1, pure, Except.pure] at h
      have hs2 : step2 hd = .ok () := hmono hd (List.Mem.head _) hs1
      simp only [hs2, pure, Except.pure]
      exact ih (fun x hx => hmono x (List.Mem.tail _ hx)) h

private theorem forIn_list_append_all {α β : Type} (xs : List α)
    (f : α → Except String β) (P : β → Prop)
    (hstep : ∀ x ∈ xs, ∀ b, f x = .ok b → P b)
    (acc0 : List β) (hacc0 : ∀ b ∈ acc0, P b)
    (res : List β)
    (h : forIn xs acc0 (fun x acc => do
      let b ← f x
      pure (.yield (acc ++ [b]))) = .ok res) :
    ∀ b ∈ res, P b := by
  induction xs generalizing acc0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hacc0
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hf : f hd with
    | error e => simp [hf] at h
    | ok b =>
      simp [hf, pure, Except.pure] at h
      refine ih (fun x hx => hstep x (List.Mem.tail _ hx)) (acc0 ++ [b]) ?_ h
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hacc0 y hy
      · exact hstep hd (List.Mem.head _) _ hf

private theorem size_eq_of_beq {a b : Size} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Size.mk (Nat.eq_of_beq_eq_true h)

private theorem align_eq_of_beq {a b : Align} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Align.mk (Nat.eq_of_beq_eq_true h)

private theorem traitName_eq_of_beq {a b : TraitName} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 => cases r1 with | mk u1 =>
  cases b with | mk r2 => cases r2 with | mk u2 =>
  have h' : (u1 == u2) = true := h
  rw [beq_iff_eq] at h'
  subst h'; rfl

private theorem option_align_eq_of_beq {a b : Option Align} (h : (a == b) = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => change false = true at h; exact Bool.noConfusion h
  | some x =>
    cases b with
    | none => change false = true at h; exact Bool.noConfusion h
    | some y => exact congrArg some (align_eq_of_beq h)

private theorem tupleHeadLayout_eq_of_beq {a b : TupleHeadLayout} (h : (a == b) = true) : a = b := by
  cases a with | mk e1 a1 p1 =>
  cases b with | mk e2 a2 p2 =>
  change MiniRust.instBEqTupleHeadLayout.beq ⟨e1, a1, p1⟩ ⟨e2, a2, p2⟩ = true at h
  unfold MiniRust.instBEqTupleHeadLayout.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨he, ha, hp⟩
  rw [size_eq_of_beq he, align_eq_of_beq ha, option_align_eq_of_beq hp]

private theorem layoutStrategy_eq_of_beq {a b : LayoutStrategy} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | Sized s1 a1 =>
    cases b with
    | Sized s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1, align_eq_of_beq h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h
  | Slice s1 a1 =>
    cases b with
    | Slice s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1, align_eq_of_beq h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h
  | TraitObject t1 =>
    cases b with
    | TraitObject t2 => exact congrArg LayoutStrategy.TraitObject (traitName_eq_of_beq h)
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h
  | Tuple h1 t1 ih =>
    cases b with
    | Tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [tupleHeadLayout_eq_of_beq h.1, ih h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqLayoutStrategy.beq] at h

private theorem intType_eq_of_beq {a b : IntType} (h : (a == b) = true) : a = b := by
  cases a with | mk s1 sz1 =>
  cases b with | mk s2 sz2 =>
  change MiniRust.instBEqIntType.beq ⟨s1, sz1⟩ ⟨s2, sz2⟩ = true at h
  unfold MiniRust.instBEqIntType.beq at h
  simp only [Bool.and_eq_true] at h
  have hs1 := h.1
  have hs : s1 = s2 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd hs1 (by decide)
  rw [hs, size_eq_of_beq h.2]

private theorem primPattern_eq_of_beq {a b : PrimPattern} (h : (a == b) = true) : a = b := by
  cases a with
  | PatternedPtrNonNull =>
    cases b with
    | PatternedPtrNonNull => rfl
    | PatternedInt _ => simp [BEq.beq, MiniRust.instBEqPrimPattern.beq] at h
  | PatternedInt n1 =>
    cases b with
    | PatternedPtrNonNull => simp [BEq.beq, MiniRust.instBEqPrimPattern.beq] at h
    | PatternedInt n2 =>
      congr 1
      change (n1 == n2) = true at h
      induction n1 generalizing n2 with
      | nil =>
        cases n2 with
        | nil => rfl
        | cons _ _ => simp [BEq.beq] at h
      | cons x xs ih =>
        cases n2 with
        | nil => simp [BEq.beq] at h
        | cons y ys =>
          rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
          change ((a1 == a2 && b1 == b2) && xs == ys) = true at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1.1, h.1.2, h.2]

private theorem offsetSizeList_eq_of_beq {xs ys : List (Offset × Size)}
    (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [BEq.beq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [BEq.beq] at h
    | cons y ys =>
      rcases x with ⟨o1, s1⟩; rcases y with ⟨o2, s2⟩
      change ((o1 == o2 && s1 == s2) && xs == ys) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1.1, size_eq_of_beq h.1.2, ih h.2]

private theorem unsafeCellStrategy_eq_of_beq {a b : UnsafeCellStrategy}
    (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | Sized c1 =>
    cases b with
    | Sized c2 => exact congrArg UnsafeCellStrategy.Sized (offsetSizeList_eq_of_beq h)
    | _ => simp [BEq.beq, MiniRust.instBEqUnsafeCellStrategy.beq] at h
  | Slice c1 =>
    cases b with
    | Slice c2 => exact congrArg UnsafeCellStrategy.Slice (offsetSizeList_eq_of_beq h)
    | _ => simp [BEq.beq, MiniRust.instBEqUnsafeCellStrategy.beq] at h
  | TraitObject =>
    cases b with
    | TraitObject => rfl
    | _ => simp [BEq.beq, MiniRust.instBEqUnsafeCellStrategy.beq] at h
  | Tuple h1 t1 ih =>
    cases b with
    | Tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [offsetSizeList_eq_of_beq h.1, ih h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqUnsafeCellStrategy.beq] at h

private theorem pointeeInfo_eq_of_beq {a b : PointeeInfo} (h : (a == b) = true) : a = b := by
  cases a with | mk lay1 inh1 uc1 fr1 un1 =>
  cases b with | mk lay2 inh2 uc2 fr2 un2 =>
  change MiniRust.instBEqPointeeInfo.beq ⟨lay1, inh1, uc1, fr1, un1⟩ ⟨lay2, inh2, uc2, fr2, un2⟩ = true at h
  unfold MiniRust.instBEqPointeeInfo.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have h2' : inh1 = inh2 := by
    cases inh1 <;> cases inh2 <;> first | rfl | exact absurd h2 (by decide)
  have h4' : fr1 = fr2 := by
    cases fr1 <;> cases fr2 <;> first | rfl | exact absurd h4 (by decide)
  have h5' : un1 = un2 := by
    cases un1 <;> cases un2 <;> first | rfl | exact absurd h5 (by decide)
  rw [layoutStrategy_eq_of_beq h1, h2', unsafeCellStrategy_eq_of_beq h3, h4', h5']

private theorem ptrType_eq_of_beq {a b : PtrType} (h : (a == b) = true) : a = b := by
  cases a with
  | Ref m1 p1 =>
    cases b with
    | Ref m2 p2 =>
      change (m1 == m2 && p1 == p2) = true at h
      simp only [Bool.and_eq_true] at h
      have hm1 := h.1
      have hm : m1 = m2 := by cases m1 <;> cases m2 <;> first | rfl | exact absurd hm1 (by decide)
      rw [hm, pointeeInfo_eq_of_beq h.2]
    | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq] at h
  | Box p1 =>
    cases b with
    | Box p2 => exact congrArg PtrType.Box (pointeeInfo_eq_of_beq h)
    | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq] at h
  | Raw mk1 =>
    cases b with
    | Raw mk2 =>
      congr 1
      cases mk1 with
      | None =>
        cases mk2 with
        | None => rfl
        | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq, MiniRust.instBEqPointerMetaKind.beq] at h
      | ElementCount =>
        cases mk2 with
        | ElementCount => rfl
        | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq, MiniRust.instBEqPointerMetaKind.beq] at h
      | VTablePointer t1 =>
        cases mk2 with
        | VTablePointer t2 => exact congrArg PointerMetaKind.VTablePointer (traitName_eq_of_beq h)
        | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq, MiniRust.instBEqPointerMetaKind.beq] at h
    | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq] at h
  | FnPtr =>
    cases b with
    | FnPtr => rfl
    | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq] at h
  | VTablePtr t1 =>
    cases b with
    | VTablePtr t2 => exact congrArg PtrType.VTablePtr (traitName_eq_of_beq h)
    | _ => simp [BEq.beq, MiniRust.instBEqPtrType.beq] at h

mutual
  private theorem discriminator_eq_of_beq {a b : Discriminator}
      (h : MiniRust.Discriminator.beq a b = true) : a = b := by
    match a, b with
    | .Known i1, .Known i2 =>
      unfold MiniRust.Discriminator.beq at h
      simp only [beq_iff_eq] at h
      subst h; rfl
    | .Invalid, .Invalid => rfl
    | .Branch o1 t1 f1 ⟨c1⟩, .Branch o2 t2 f2 ⟨c2⟩ =>
      unfold MiniRust.Discriminator.beq at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨ho, ht⟩, hf⟩, hc⟩
      rw [size_eq_of_beq ho, intType_eq_of_beq ht,
        discriminator_eq_of_beq hf, discriminatorChildren_eq_of_beq hc]
    | .Known _, .Invalid | .Known _, .Branch _ _ _ _
    | .Invalid, .Known _ | .Invalid, .Branch _ _ _ _
    | .Branch _ _ _ _, .Known _ | .Branch _ _ _ _, .Invalid =>
      unfold MiniRust.Discriminator.beq at h; exact Bool.noConfusion h
  termination_by sizeOf a
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega

  private theorem discriminatorChildren_eq_of_beq
      {c1 c2 : List ((Int × Int) × Discriminator)}
      (h : MiniRust.Discriminator.beqChildren c1 c2 = true) : c1 = c2 := by
    match c1, c2 with
    | [], [] => rfl
    | (k1, d1) :: r1, (k2, d2) :: r2 =>
      unfold MiniRust.Discriminator.beqChildren at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, discriminator_eq_of_beq h.1.2, discriminatorChildren_eq_of_beq h.2]
    | [], _ :: _ | _ :: _, [] =>
      unfold MiniRust.Discriminator.beqChildren at h; exact Bool.noConfusion h
  termination_by sizeOf c1
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega
end

private theorem specMapIntTypeInt_eq_of_beq {a b : SpecMap Offset (IntType × Int)}
    (h : (a == b) = true) : a = b := by
  cases a with | mk e1 => cases b with | mk e2 =>
  congr 1
  change (e1 == e2) = true at h
  induction e1 generalizing e2 with
  | nil =>
    cases e2 with
    | nil => rfl
    | cons _ _ => simp [BEq.beq] at h
  | cons x xs ih =>
    cases e2 with
    | nil => simp [BEq.beq] at h
    | cons y ys =>
      rcases x with ⟨o1, it1, i1⟩; rcases y with ⟨o2, it2, i2⟩
      change ((o1 == o2 && (it1 == it2 && i1 == i2)) && xs == ys) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [size_eq_of_beq h.1.1, intType_eq_of_beq h.1.2.1, h.1.2.2, ih ys h.2]

mutual
  private theorem ty_eq_of_beq {a b : Ty} (h : MiniRust.Ty.beq a b = true) : a = b := by
    match a, b with
    | .Int it1, .Int it2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.Int (intType_eq_of_beq h)
    | .Bool, .Bool => rfl
    | .Ptr p1, .Ptr p2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.Ptr (ptrType_eq_of_beq h)
    | .PatternedPrim b1 p1, .PatternedPrim b2 p2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [ty_eq_of_beq h.1, primPattern_eq_of_beq h.2]
    | .Tuple f1 l1 u1, .Tuple f2 l2 u2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [tyFields_eq_of_beq h.1.1, tupleHeadLayout_eq_of_beq h.1.2, tyOpt_eq_of_beq h.2]
    | .Array e1 c1, .Array e2 c2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [ty_eq_of_beq h.1, h.2]
    | .Slice e1, .Slice e2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.Slice (ty_eq_of_beq h)
    | .Union f1 c1 s1 a1, .Union f2 c2 s2 a2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [tyFields_eq_of_beq h.1.1.1, offsetSizeList_eq_of_beq h.1.1.2,
        size_eq_of_beq h.1.2, align_eq_of_beq h.2]
    | .Enum ⟨v1⟩ dt1 d1 s1 a1, .Enum ⟨v2⟩ dt2 d2 s2 a2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [tyVariantEntries_eq_of_beq h.1.1.1.1, intType_eq_of_beq h.1.1.1.2,
        discriminator_eq_of_beq h.1.1.2, size_eq_of_beq h.1.2, align_eq_of_beq h.2]
    | .TraitObject t1, .TraitObject t2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.TraitObject (traitName_eq_of_beq h)
    | .Int _, .Bool | .Int _, .Ptr _ | .Int _, .PatternedPrim _ _ | .Int _, .Tuple _ _ _
    | .Int _, .Array _ _ | .Int _, .Slice _ | .Int _, .Union _ _ _ _ | .Int _, .Enum _ _ _ _ _
    | .Int _, .TraitObject _
    | .Bool, .Int _ | .Bool, .Ptr _ | .Bool, .PatternedPrim _ _ | .Bool, .Tuple _ _ _
    | .Bool, .Array _ _ | .Bool, .Slice _ | .Bool, .Union _ _ _ _ | .Bool, .Enum _ _ _ _ _
    | .Bool, .TraitObject _
    | .Ptr _, .Int _ | .Ptr _, .Bool | .Ptr _, .PatternedPrim _ _ | .Ptr _, .Tuple _ _ _
    | .Ptr _, .Array _ _ | .Ptr _, .Slice _ | .Ptr _, .Union _ _ _ _ | .Ptr _, .Enum _ _ _ _ _
    | .Ptr _, .TraitObject _
    | .PatternedPrim _ _, .Int _ | .PatternedPrim _ _, .Bool | .PatternedPrim _ _, .Ptr _
    | .PatternedPrim _ _, .Tuple _ _ _ | .PatternedPrim _ _, .Array _ _ | .PatternedPrim _ _, .Slice _
    | .PatternedPrim _ _, .Union _ _ _ _ | .PatternedPrim _ _, .Enum _ _ _ _ _ | .PatternedPrim _ _, .TraitObject _
    | .Tuple _ _ _, .Int _ | .Tuple _ _ _, .Bool | .Tuple _ _ _, .Ptr _ | .Tuple _ _ _, .PatternedPrim _ _
    | .Tuple _ _ _, .Array _ _ | .Tuple _ _ _, .Slice _ | .Tuple _ _ _, .Union _ _ _ _
    | .Tuple _ _ _, .Enum _ _ _ _ _ | .Tuple _ _ _, .TraitObject _
    | .Array _ _, .Int _ | .Array _ _, .Bool | .Array _ _, .Ptr _ | .Array _ _, .PatternedPrim _ _
    | .Array _ _, .Tuple _ _ _ | .Array _ _, .Slice _ | .Array _ _, .Union _ _ _ _
    | .Array _ _, .Enum _ _ _ _ _ | .Array _ _, .TraitObject _
    | .Slice _, .Int _ | .Slice _, .Bool | .Slice _, .Ptr _ | .Slice _, .PatternedPrim _ _
    | .Slice _, .Tuple _ _ _ | .Slice _, .Array _ _ | .Slice _, .Union _ _ _ _
    | .Slice _, .Enum _ _ _ _ _ | .Slice _, .TraitObject _
    | .Union _ _ _ _, .Int _ | .Union _ _ _ _, .Bool | .Union _ _ _ _, .Ptr _
    | .Union _ _ _ _, .PatternedPrim _ _ | .Union _ _ _ _, .Tuple _ _ _ | .Union _ _ _ _, .Array _ _
    | .Union _ _ _ _, .Slice _ | .Union _ _ _ _, .Enum _ _ _ _ _ | .Union _ _ _ _, .TraitObject _
    | .Enum _ _ _ _ _, .Int _ | .Enum _ _ _ _ _, .Bool | .Enum _ _ _ _ _, .Ptr _
    | .Enum _ _ _ _ _, .PatternedPrim _ _ | .Enum _ _ _ _ _, .Tuple _ _ _ | .Enum _ _ _ _ _, .Array _ _
    | .Enum _ _ _ _ _, .Slice _ | .Enum _ _ _ _ _, .Union _ _ _ _ | .Enum _ _ _ _ _, .TraitObject _
    | .TraitObject _, .Int _ | .TraitObject _, .Bool | .TraitObject _, .Ptr _
    | .TraitObject _, .PatternedPrim _ _ | .TraitObject _, .Tuple _ _ _ | .TraitObject _, .Array _ _
    | .TraitObject _, .Slice _ | .TraitObject _, .Union _ _ _ _ | .TraitObject _, .Enum _ _ _ _ _ =>
      unfold MiniRust.Ty.beq at h; exact Bool.noConfusion h
  termination_by sizeOf a
  decreasing_by
    all_goals simp_wf
    all_goals (try simp [SpecMap.mk.sizeOf_spec])
    all_goals omega

  private theorem variant_eq_of_beq {a b : Variant} (h : MiniRust.Variant.beq a b = true) : a = b := by
    match a, b with
    | ⟨t1, tag1⟩, ⟨t2, tag2⟩ =>
      unfold MiniRust.Variant.beq at h
      simp only [Bool.and_eq_true] at h
      rw [ty_eq_of_beq h.1, specMapIntTypeInt_eq_of_beq h.2]
  termination_by sizeOf a
  decreasing_by
    simp_wf; omega

  private theorem tyFields_eq_of_beq {f1 f2 : List (Offset × Ty)}
      (h : MiniRust.Ty.beqFields f1 f2 = true) : f1 = f2 := by
    match f1, f2 with
    | [], [] => rfl
    | (o1, t1) :: r1, (o2, t2) :: r2 =>
      unfold MiniRust.Ty.beqFields at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1.1, ty_eq_of_beq h.1.2, tyFields_eq_of_beq h.2]
    | [], _ :: _ | _ :: _, [] =>
      unfold MiniRust.Ty.beqFields at h; exact Bool.noConfusion h
  termination_by sizeOf f1
  decreasing_by
    all_goals simp_wf; omega

  private theorem tyOpt_eq_of_beq {o1 o2 : Option Ty}
      (h : MiniRust.Ty.beqOpt o1 o2 = true) : o1 = o2 := by
    match o1, o2 with
    | none, none => rfl
    | some t1, some t2 =>
      unfold MiniRust.Ty.beqOpt at h
      exact congrArg some (ty_eq_of_beq h)
    | none, some _ | some _, none =>
      unfold MiniRust.Ty.beqOpt at h; exact Bool.noConfusion h
  termination_by sizeOf o1
  decreasing_by
    simp_wf

  private theorem tyVariantEntries_eq_of_beq {v1 v2 : List (Int × Variant)}
      (h : MiniRust.Ty.beqVariantEntries v1 v2 = true) : v1 = v2 := by
    match v1, v2 with
    | [], [] => rfl
    | (d1, va1) :: r1, (d2, va2) :: r2 =>
      unfold MiniRust.Ty.beqVariantEntries at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, variant_eq_of_beq h.1.2, tyVariantEntries_eq_of_beq h.2]
    | [], _ :: _ | _ :: _, [] =>
      unfold MiniRust.Ty.beqVariantEntries at h; exact Bool.noConfusion h
  termination_by sizeOf v1
  decreasing_by
    all_goals simp_wf; omega
end

private theorem ty_eq_of_beq' {a b : Ty} (h : (a == b) = true) : a = b :=
  ty_eq_of_beq h

end Helpers

/-! ## Section 1: Program-Monotonicity of `Ty.Wf`, `PointeeInfo.Wf`, `AdtHasRepr`, and `OracleValid` -/

section ProgramMono

/-- Program trait-table inclusion: every trait known in `prog1` is also known in `prog2`. -/
def ProgramTraitsSub (prog1 prog2 : MiniRust.Program) : Prop :=
  ∀ tn, prog1.traits.containsKey tn = true → prog2.traits.containsKey tn = true

/-- Alias for `ProgramTraitsSub`. -/
abbrev ProgramTraitsAgree := ProgramTraitsSub

theorem ProgramTraitsSub.refl (prog : MiniRust.Program) : ProgramTraitsSub prog prog :=
  fun _ h => h

theorem ProgramTraitsSub.trans {p1 p2 p3 : MiniRust.Program}
    (h12 : ProgramTraitsSub p1 p2) (h23 : ProgramTraitsSub p2 p3) :
    ProgramTraitsSub p1 p3 :=
  fun tn h => h23 tn (h12 tn h)

theorem ProgramTraitsSub.of_traits_eq {p1 p2 : MiniRust.Program}
    (h : p1.traits = p2.traits) : ProgramTraitsSub p1 p2 :=
  fun _ h1 => h ▸ h1

theorem LayoutStrategy.checkWf_mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) (lay : LayoutStrategy)
    (h : lay.checkWf T p1 = .ok ()) : lay.checkWf T p2 = .ok () := by
  induction lay with
  | Sized sz al => exact h
  | Slice sz al => exact h
  | TraitObject tn =>
    unfold LayoutStrategy.checkWf at h ⊢
    have ht := ensureWfPure_ok _ _ h
    rw [hsub tn ht]; rfl
  | Tuple head tail ih =>
    unfold LayoutStrategy.checkWf at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    obtain ⟨_, h3, h4⟩ := except_bind_ok h2
    simp only [h1, bind, Except.bind, ih h3, h4]

theorem PointeeInfo.checkWf_mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) (pi : PointeeInfo)
    (h : pi.checkWf T p1 = .ok ()) : pi.checkWf T p2 = .ok () := by
  unfold PointeeInfo.checkWf at h ⊢
  obtain ⟨_, h1, h2⟩ := except_bind_ok h
  simp only [LayoutStrategy.checkWf_mono hsub pi.layout h1, bind, Except.bind, h2]

theorem PtrType.checkWf_mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) (pt : PtrType)
    (h : pt.checkWf T p1 = .ok ()) : pt.checkWf T p2 = .ok () := by
  cases pt with
  | Ref m pi | Box pi =>
    unfold PtrType.checkWf at h ⊢
    exact PointeeInfo.checkWf_mono hsub pi h
  | Raw mk =>
    cases mk with
    | None | ElementCount => exact h
    | VTablePointer tn =>
      unfold PtrType.checkWf at h ⊢
      dsimp only at h ⊢
      have ht := ensureWfPure_ok _ _ h
      rw [hsub tn ht]; rfl
  | FnPtr => exact h
  | VTablePtr tn =>
    unfold PtrType.checkWf at h ⊢
    dsimp only at h ⊢
    have ht := ensureWfPure_ok _ _ h
    rw [hsub tn ht]; rfl

private theorem checkTyLayoutWf_mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) (ty : Ty)
    (h : (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T p1
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()) :
    (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T p2
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok () := by
  cases hl : ty.layout? T with
  | none => simp [hl, throwWf] at h
  | some lay =>
    simp only [hl] at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    rw [LayoutStrategy.checkWf_mono hsub lay h1]
    exact h2

private theorem foldr_ins_perm {α : Type} (ins : α → List α → List α)
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ∃ b : Bool, ins x (y :: ys) = if b then y :: ins x ys else x :: y :: ys) :
    (∀ x xs, List.Perm (ins x xs) (x :: xs)) ∧ (∀ l, List.Perm (l.foldr ins []) l) := by
  have hins : ∀ x xs, List.Perm (ins x xs) (x :: xs) := by
    intro x xs
    induction xs with
    | nil => rw [hnil]
    | cons y ys ih =>
      obtain ⟨b, hb⟩ := hcons x y ys
      rw [hb]
      cases b
      · exact List.Perm.refl _
      · exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys)
  refine ⟨hins, fun l => ?_⟩
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact List.Perm.trans (hins x _) (List.Perm.cons x ih)

private theorem sortByKey_perm {α K : Type} [Ord K] (l : SpecList α) (f : α → K) :
    List.Perm (SpecList.sortByKey l f) l := by
  unfold SpecList.sortByKey
  refine (foldr_ins_perm _ ?_ ?_).2 l
  · intro x; rfl
  · intro x y ys; exact ⟨compare (f x) (f y) == .gt, rfl⟩

private theorem sortByKey_mem {α K : Type} [Ord K] (f : α → K) (xs : List α) {x : α}
    (hmem : x ∈ SpecList.sortByKey xs f) : x ∈ xs :=
  (sortByKey_perm xs f).mem_iff.mp hmem

private theorem foldr_ins_map {α β K : Type} [Ord K] (proj : α → β) (keyFn : α → K)
    (hkey : ∀ a b, proj a = proj b → keyFn a = keyFn b)
    (ins : α → List α → List α)
    (hcons : ∀ x y ys, ins x (y :: ys) = if compare (keyFn x) (keyFn y) == .gt then y :: ins x ys else x :: y :: ys)
    (hnil : ∀ x, ins x [] = [x]) :
    ∀ l1 l2 : List α, l1.map proj = l2.map proj →
      (l1.foldr ins []).map proj = (l2.foldr ins []).map proj := by
  have hins : ∀ (a1 a2 : α) (s1 s2 : List α),
      proj a1 = proj a2 → s1.map proj = s2.map proj →
      (ins a1 s1).map proj = (ins a2 s2).map proj := by
    intro a1 a2 s1 s2 ha hs
    induction s1 generalizing s2 with
    | nil =>
      cases s2 with
      | nil => simp [hnil, ha]
      | cons _ _ => simp at hs
    | cons y1 ys1 ih =>
      cases s2 with
      | nil => simp at hs
      | cons y2 ys2 =>
        simp only [List.map_cons, List.cons.injEq] at hs
        rcases hs with ⟨hy, hys⟩
        rw [hcons a1 y1 ys1, hcons a2 y2 ys2]
        have hcmp : compare (keyFn a1) (keyFn y1) = compare (keyFn a2) (keyFn y2) := by
          rw [hkey a1 a2 ha, hkey y1 y2 hy]
        rw [hcmp]
        cases compare (keyFn a2) (keyFn y2) == .gt
        · simp [ha, hy, hys]
        · simp [hy, ih ys2 hys]
  intro l1 l2 hl
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x1 xs1 ih =>
    cases l2 with
    | nil => simp at hl
    | cons x2 xs2 =>
      simp only [List.map_cons, List.cons.injEq] at hl
      rcases hl with ⟨hx, hxs⟩
      simp only [List.foldr_cons]
      exact hins x1 x2 _ _ hx (ih xs2 hxs)

private theorem tupleSort_fst_eq {T : Type} [Target T] (p1 p2 : Program)
    (fs : List (Offset × Ty)) :
    (SpecList.sortByKey (Ty.attachTupleFieldsWf T p1 fs) (fun (offset, (ty : Ty), _) =>
      let sz := match ty.layout? T with | some (LayoutStrategy.Sized sz _) => sz | _ => Size.ZERO
      (offset, sz))).map (fun (o, t, _) => (o, t)) =
    (SpecList.sortByKey (Ty.attachTupleFieldsWf T p2 fs) (fun (offset, (ty : Ty), _) =>
      let sz := match ty.layout? T with | some (LayoutStrategy.Sized sz _) => sz | _ => Size.ZERO
      (offset, sz))).map (fun (o, t, _) => (o, t)) := by
  let proj : Offset × Ty × WfM Unit → Offset × Ty := fun (o, t, _) => (o, t)
  let keyFn : Offset × Ty × WfM Unit → Offset × Size := fun (offset, ty, _) =>
    let sz := match ty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO
    (offset, sz)
  have hkey : ∀ a b : Offset × Ty × WfM Unit, proj a = proj b → keyFn a = keyFn b := by
    intro ⟨o1, t1, w1⟩ ⟨o2, t2, w2⟩ h
    simp only [proj, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  have hrec : ∀ l1 l2 : List (Offset × Ty × WfM Unit),
      l1.map proj = l2.map proj →
      (SpecList.sortByKey l1 keyFn).map proj = (SpecList.sortByKey l2 keyFn).map proj := by
    intro l1 l2 hl
    unfold SpecList.sortByKey
    refine foldr_ins_map proj keyFn hkey _ ?_ ?_ l1 l2 hl
    · intro x y ys; rfl
    · intro x; rfl
  refine hrec _ _ ?_
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨o, t⟩
    simp [Ty.attachTupleFieldsWf, proj, ih]

private theorem attachTupleFieldsWf_mem {T : Type} [Target T] (p : Program)
    (fs : List (Offset × Ty)) {o : Offset} {t : Ty} {w : WfM Unit}
    (hmem : (o, t, w) ∈ Ty.attachTupleFieldsWf T p fs) :
    (o, t) ∈ fs ∧ w = Ty.checkWf T p t := by
  induction fs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨o0, t0⟩
    simp only [Ty.attachTupleFieldsWf, List.mem_cons] at hmem
    rcases hmem with h | h
    · cases h; exact ⟨List.Mem.head _, rfl⟩
    · obtain ⟨hm, hw⟩ := ih h
      exact ⟨List.Mem.tail _ hm, hw⟩

private theorem tupleSortedForIn_mono {T : Type} [Target T]
    (s1 s2 : List (Offset × Ty × WfM Unit))
    (hmono : ∀ (o : Offset) (t : Ty) (w1 w2 : WfM Unit),
      (o, t, w1) ∈ s1 → (o, t, w2) ∈ s2 → w1 = .ok () → w2 = .ok ())
    (hmap : s1.map (fun (o, t, _) => (o, t)) = s2.map (fun (o, t, _) => (o, t)))
    (init : Size) {res : Size}
    (h : forIn s1 init (fun (offset, (ty : Ty), wfAction) __s =>
      have last_end := __s
      do
      wfAction
      ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
      let some lay := ty.layout? T | (do
        throwWf "Type::Tuple: invalid field layout"
        pure (ForInStep.yield last_end))
      let LayoutStrategy.Sized sz _ := lay | (do
        throwWf "Type::Tuple: unsized field type in head"
        pure (ForInStep.yield last_end))
      have last_end := offset + sz
      pure (ForInStep.yield last_end)) = Except.ok res) :
    forIn s2 init (fun (offset, (ty : Ty), wfAction) __s =>
      have last_end := __s
      do
      wfAction
      ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
      let some lay := ty.layout? T | (do
        throwWf "Type::Tuple: invalid field layout"
        pure (ForInStep.yield last_end))
      let LayoutStrategy.Sized sz _ := lay | (do
        throwWf "Type::Tuple: unsized field type in head"
        pure (ForInStep.yield last_end))
      have last_end := offset + sz
      pure (ForInStep.yield last_end)) = Except.ok res := by
  induction s1 generalizing s2 init with
  | nil =>
    cases s2 with
    | nil => exact h
    | cons _ _ => simp at hmap
  | cons x1 r1 ih =>
    cases s2 with
    | nil => simp at hmap
    | cons x2 r2 =>
      rcases x1 with ⟨o1, t1, w1⟩
      rcases x2 with ⟨o2, t2, w2⟩
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨⟨rfl, rfl⟩, hr⟩
      simp only [List.forIn_cons, bind, Except.bind] at h ⊢
      obtain ⟨step, hstep, hrest1⟩ := except_bind_ok h
      obtain ⟨u1, hw1, hstep1⟩ := except_bind_ok hstep
      cases u1
      have hw2 : w2 = .ok () := hmono o1 t1 w1 w2 (List.Mem.head _) (List.Mem.head _) hw1
      obtain ⟨_, hge, hstep2⟩ := except_bind_ok hstep1
      simp only [hw2, hge, pure, Except.pure]
      cases hl : t1.layout? T with
      | none => simp [hl, throwWf] at hstep2
      | some lay =>
        simp only [hl] at hstep2 ⊢
        cases lay with
        | Sized sz al =>
          simp only [pure, Except.pure, Except.ok.injEq] at hstep2
          subst hstep2
          exact ih r2 (fun o t w1' w2' hm1 hm2 =>
            hmono o t w1' w2' (List.Mem.tail _ hm1) (List.Mem.tail _ hm2)) hr (o1 + sz) hrest1
        | _ => simp [throwWf] at hstep2

private theorem sizeOf_lt_mem_fields {o : Offset} {t : Ty} {fs : List (Offset × Ty)}
    (h : (o, t) ∈ fs) : sizeOf t < sizeOf fs := by
  induction fs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => simp_wf; omega
    | tail _ htl => have := ih htl; simp_wf; omega

private theorem sizeOf_lt_mem_variants {d : Int} {v : Variant} {vs : List (Int × Variant)}
    (h : (d, v) ∈ vs) : sizeOf v.ty < sizeOf vs := by
  induction vs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => cases v; simp_wf; omega
    | tail _ htl => have := ih htl; simp_wf; omega

private theorem checkTyLayoutWf_eq_bool {T : Type} [Target T] (p : Program) :
    Ty.checkWf T p .Bool =
    (do
      let some layout := Ty.layout? T .Bool | throwWf "Type: invalid layout"
      layout.checkWf T p
      layout.checkAligned
      ensureWfPure (layout.metaKind == Ty.metaKind .Bool)
        "Type::meta_kind() must match the Type::layout()'s kind") := rfl

theorem Ty.checkWf_mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) (ty : Ty)
    (h : ty.checkWf T p1 = .ok ()) : ty.checkWf T p2 = .ok () := by
  have hcl : ∀ (t : Ty) (hc : (do
      let some layout := t.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T p1
      layout.checkAligned
      ensureWfPure (layout.metaKind == t.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()),
      (do
        let some layout := t.layout? T | throwWf "Type: invalid layout"
        layout.checkWf T p2
        layout.checkAligned
        ensureWfPure (layout.metaKind == t.metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind") = .ok () :=
    fun t hc => checkTyLayoutWf_mono hsub t hc
  match ty with
  | .Int int_type =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    rw [h1]
    exact hcl (.Int int_type) h2
  | .Bool =>
    rw [checkTyLayoutWf_eq_bool] at h ⊢
    exact hcl .Bool h
  | .Ptr ptr_type =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    rw [PtrType.checkWf_mono hsub ptr_type h1]
    exact hcl (.Ptr ptr_type) h2
  | .PatternedPrim inner pat =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    rw [Ty.checkWf_mono hsub inner h1]
    dsimp only at h2 ⊢
    cases inner with
    | Int int_ty =>
      cases pat with
      | PatternedInt niches =>
        obtain ⟨_, h3, h4⟩ := except_bind_ok h2
        dsimp only at h3 ⊢
        rw [h3]; exact hcl _ h4
      | PatternedPtrNonNull =>
        obtain ⟨_, h3, _⟩ := except_bind_ok h2
        simp [throwWf] at h3
    | Ptr pt =>
      cases pt with
      | Raw mk =>
        cases pat with
        | PatternedInt _ =>
          obtain ⟨_, h3, _⟩ := except_bind_ok h2
          simp [throwWf] at h3
        | PatternedPtrNonNull =>
          exact hcl _ h2
      | _ =>
        obtain ⟨_, h3, _⟩ := except_bind_ok h2
        simp [throwWf] at h3
    | _ =>
      obtain ⟨_, h3, _⟩ := except_bind_ok h2
      simp [throwWf] at h3
  | .Tuple sized_fields head unsized_field =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨lastEnd, hfor1, hrest1⟩ := except_bind_ok h
    have hmono_mem : ∀ (o : Offset) (t : Ty) (w1 w2 : WfM Unit),
        (o, t, w1) ∈ SpecList.sortByKey (Ty.attachTupleFieldsWf T p1 sized_fields)
          (fun (offset, (ty : Ty), _) =>
            let sz := match ty.layout? T with | some (LayoutStrategy.Sized sz _) => sz | _ => Size.ZERO
            (offset, sz)) →
        (o, t, w2) ∈ SpecList.sortByKey (Ty.attachTupleFieldsWf T p2 sized_fields)
          (fun (offset, (ty : Ty), _) =>
            let sz := match ty.layout? T with | some (LayoutStrategy.Sized sz _) => sz | _ => Size.ZERO
            (offset, sz)) →
        w1 = .ok () → w2 = .ok () := by
      intro o t w1 w2 hm1 hm2 hw1
      have hm1' := attachTupleFieldsWf_mem p1 sized_fields (sortByKey_mem _ _ hm1)
      have hm2' := attachTupleFieldsWf_mem p2 sized_fields (sortByKey_mem _ _ hm2)
      rw [hm1'.2] at hw1
      rw [hm2'.2]
      have _hlt : sizeOf t < sizeOf (Ty.Tuple sized_fields head unsized_field) := by
        have := sizeOf_lt_mem_fields hm1'.1
        simp_wf; omega
      exact Ty.checkWf_mono hsub t hw1
    have hfor2 := tupleSortedForIn_mono _ _ hmono_mem (tupleSort_fst_eq p1 p2 sized_fields) Size.ZERO hfor1
    change (forIn (SpecList.sortByKey (Ty.attachTupleFieldsWf T p2 sized_fields) _) Size.ZERO _) = Except.ok lastEnd at hfor2
    dsimp only at hfor2 hrest1 ⊢
    erw [hfor2]
    obtain ⟨_, huf1, hrest2⟩ := except_bind_ok hrest1
    have huf2 : Ty.checkUnsizedFieldWf T p2 unsized_field = .ok () := by
      cases huf_eq : unsized_field with
      | none => rw [huf_eq] at huf1; exact huf1
      | some uf =>
        rw [huf_eq] at huf1
        unfold Ty.checkUnsizedFieldWf at huf1 ⊢
        obtain ⟨_, huw1, hurest⟩ := except_bind_ok huf1
        have _hlt : sizeOf uf < 1 + sizeOf sized_fields + sizeOf head + sizeOf unsized_field := by
          rw [huf_eq]; simp_wf; omega
        rw [Ty.checkWf_mono hsub uf huw1]
        exact hurest
    rw [huf2]
    obtain ⟨_, hhead, hrest3⟩ := except_bind_ok hrest2
    obtain ⟨_, hle, hrest4⟩ := except_bind_ok hrest3
    simp only [bind, Except.bind]
    rw [hhead, hle]
    dsimp only
    cases hp : head.packed_align with
    | none =>
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrest4 ⊢
      exact hcl (.Tuple sized_fields head unsized_field) hrest4
    | some pa =>
      simp only [hp, Option.isSome_some, ↓reduceIte] at hrest4 ⊢
      obtain ⟨_, hpa, hlay⟩ := except_bind_ok hrest4
      rw [hpa]
      exact hcl (.Tuple sized_fields head unsized_field) hlay
  | .Array elem count =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    obtain ⟨_, h3, h4⟩ := except_bind_ok h2
    rw [h1, Ty.checkWf_mono hsub elem h3]
    dsimp only at h4 ⊢
    cases hl : elem.layout? T with
    | none => simp [hl, throwWf, bind, Except.bind] at h4
    | some lay =>
      simp only [hl] at h4 ⊢
      cases lay with
      | Sized _ _ =>
        dsimp only at h4 ⊢
        obtain ⟨_, h5, h6⟩ := except_bind_ok h4
        rw [h5]
        exact hcl (.Array elem count) h6
      | _ => simp [throwWf, bind, Except.bind] at h4
  | .Slice elem =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    rw [Ty.checkWf_mono hsub elem h1]
    dsimp only at h2 ⊢
    cases hl : elem.layout? T with
    | none => simp [hl, throwWf, bind, Except.bind] at h2
    | some lay =>
      simp only [hl] at h2 ⊢
      cases lay with
      | Sized _ _ =>
        dsimp only at h2 ⊢
        obtain ⟨_, h3, h4⟩ := except_bind_ok h2
        rw [h3]
        exact hcl (.Slice elem) h4
      | _ => simp [throwWf, bind, Except.bind] at h2
  | .Union fields chunks size align =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, huf1, hrest1⟩ := except_bind_ok h
    have huf2 : Ty.checkUnionFieldsWf T p2 fields size = .ok () := by
      have haux : ∀ fs : List (Offset × Ty), (∀ p ∈ fs, p ∈ fields) →
          Ty.checkUnionFieldsWf T p1 fs size = .ok () →
          Ty.checkUnionFieldsWf T p2 fs size = .ok () := by
        intro fs hsubfs hfs
        induction fs with
        | nil => exact hfs
        | cons hd tl ih =>
          rcases hd with ⟨fo, ft⟩
          unfold Ty.checkUnionFieldsWf at hfs ⊢
          obtain ⟨_, hfw1, hfrest⟩ := except_bind_ok hfs
          have _hlt : sizeOf ft < sizeOf (Ty.Union fields chunks size align) := by
            have := sizeOf_lt_mem_fields (hsubfs (fo, ft) (List.Mem.head _))
            simp_wf; omega
          rw [Ty.checkWf_mono hsub ft hfw1]
          cases hl : ft.layout? T with
          | none => simp [hl, throwWf] at hfrest
          | some lay =>
            simp only [hl] at hfrest ⊢
            cases lay with
            | Sized sz _ =>
              dsimp only at hfrest ⊢
              obtain ⟨_, hfit, hfrest2⟩ := except_bind_ok hfrest
              rw [hfit]
              exact ih (fun p hp => hsubfs p (List.Mem.tail _ hp)) hfrest2
            | _ => simp [throwWf] at hfrest
      exact haux fields (fun _ hx => hx) huf1
    rw [huf2]
    dsimp only
    obtain ⟨lastEnd, hfor, hrest2⟩ := except_bind_ok hrest1
    obtain ⟨_, hsz, hlay⟩ := except_bind_ok hrest2
    have hfor' : (forIn chunks Size.ZERO fun x __s => do
        ensureWfPure (decide (x.fst ≥ __s)) "Type::Union: chunks are not stored in ascending order"
        pure (ForInStep.yield (x.fst + x.snd))) = Except.ok lastEnd := hfor
    rw [hfor']
    simp only [bind, Except.bind]
    rw [hsz]
    exact hcl (.Union fields chunks size align) hlay
  | .Enum ⟨variantEntries⟩ discriminant_ty discriminator size align =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, hdt, hrest1⟩ := except_bind_ok h
    obtain ⟨_, hev1, hrest2⟩ := except_bind_ok hrest1
    have hev2 : Ty.checkEnumVariantsWf T p2 variantEntries discriminant_ty size align = .ok () := by
      have haux : ∀ vs : List (Int × Variant), (∀ p ∈ vs, p ∈ variantEntries) →
          Ty.checkEnumVariantsWf T p1 vs discriminant_ty size align = .ok () →
          Ty.checkEnumVariantsWf T p2 vs discriminant_ty size align = .ok () := by
        intro vs hsubvs hvs
        induction vs with
        | nil => exact hvs
        | cons hd tl ih =>
          rcases hd with ⟨disc, ⟨vty, vtagger⟩⟩
          unfold Ty.checkEnumVariantsWf at hvs ⊢
          obtain ⟨_, hdisc, hvrest⟩ := except_bind_ok hvs
          obtain ⟨_, hvwf1, hvrest2⟩ := except_bind_ok hvrest
          rw [hdisc]
          have hvwf2 : Ty.checkVariantWf T p2 ⟨vty, vtagger⟩ size align = .ok () := by
            unfold Ty.checkVariantWf at hvwf1 ⊢
            obtain ⟨_, hvt1, hv1⟩ := except_bind_ok hvwf1
            have _hlt : sizeOf vty < sizeOf (Ty.Enum ⟨variantEntries⟩ discriminant_ty discriminator size align) := by
              have hlt1 := sizeOf_lt_mem_variants (hsubvs (disc, ⟨vty, vtagger⟩) (List.Mem.head _))
              have hveq : sizeOf ({ ty := vty, tagger := vtagger } : Variant).ty = sizeOf vty := rfl
              rw [hveq] at hlt1
              simp only [Ty.Enum.sizeOf_spec, SpecMap.mk.sizeOf_spec]
              omega
            rw [Ty.checkWf_mono hsub vty hvt1]
            exact hv1
          rw [hvwf2]
          exact ih (fun p hp => hsubvs p (List.Mem.tail _ hp)) hvrest2
      exact haux variantEntries (fun _ hx => hx) hev1
    rw [hdt, hev2]
    obtain ⟨_, hdsc, hrest3⟩ := except_bind_ok hrest2
    obtain ⟨_, hgal, hrest4⟩ := except_bind_ok hrest3
    obtain ⟨_, htags, hlay⟩ := except_bind_ok hrest4
    rw [hdsc, hgal, htags]
    exact hcl (.Enum ⟨variantEntries⟩ discriminant_ty discriminator size align) hlay
  | .TraitObject trait_name =>
    unfold Ty.checkWf at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    have ht := ensureWfPure_ok _ _ h1
    have h1' : ensureWfPure (p2.traits.containsKey trait_name) "Type::TraitObject: trait name doesn't exist" = .ok () := by
      unfold ensureWfPure; rw [hsub trait_name ht]; rfl
    rw [h1']
    exact hcl (.TraitObject trait_name) h2
termination_by sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [Ty.Tuple.sizeOf_spec, Ty.Enum.sizeOf_spec, Ty.Union.sizeOf_spec, SpecMap.mk.sizeOf_spec] at _hlt)
  all_goals first | omega | exact _hlt

theorem Ty.wf_mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) (ty : Ty) (h : ty.Wf T p1) : ty.Wf T p2 := by
  unfold Ty.Wf at h ⊢
  rw [wf_isOk_unit_iff] at h ⊢
  exact Ty.checkWf_mono hsub ty h

theorem checkPointeeRepr_mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) (spec : AdtReprSpec) (ty : Ty) (pi : PointeeInfo)
    (h : checkPointeeRepr T p1 spec ty pi = .ok ()) :
    checkPointeeRepr T p2 spec ty pi = .ok () := by
  unfold checkPointeeRepr at h ⊢
  cases hl : ty.layout? T with
  | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at h
  | some lay =>
    simp only [hl, bind, Except.bind] at h ⊢
    cases hne : (pi.layout != lay) with
    | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at h
    | false =>
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hwf1 : (pi.checkWf T p1).isOk with
      | false => simp [hwf1, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hwf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hwf1' : pi.checkWf T p1 = .ok () := wf_isOk_unit_iff.mp hwf1
        have hwf2' : pi.checkWf T p2 = .ok () := PointeeInfo.checkWf_mono hsub pi hwf1'
        have hwf2 : (pi.checkWf T p2).isOk = true := wf_isOk_unit_iff.mpr hwf2'
        simp only [hwf2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact h

theorem AdtHasRepr.mono {T : Type} [Target T] {p1 p2 : Program}
    (hsub : ProgramTraitsSub p1 p2) {spec : AdtReprSpec} {r : ResolvedTy} {c : Nat}
    (h : AdtHasRepr T p1 spec r c) : AdtHasRepr T p2 spec r c :=
  { ty_wf := Ty.wf_mono hsub r.ty h.ty_wf
    kind_ok := h.kind_ok
    pointee_ok := checkPointeeRepr_mono hsub spec r.ty r.pointee h.pointee_ok }

theorem OracleValid.mono {T : Type} [Target T] {p1 p2 : Program} {bundle : PolyBundle}
    (hsub : ProgramTraitsSub p1 p2) (h : OracleValid T p1 bundle) :
    OracleValid T p2 bundle := by
  refine ⟨h.1, fun entry hmem => ?_⟩
  obtain ⟨spec, r, hspec, hrepr⟩ := h.2 entry hmem
  exact ⟨spec, r, hspec, AdtHasRepr.mono hsub hrepr⟩

theorem OracleValid.of_traits_eq {T : Type} [Target T] {p1 p2 : Program} {bundle : PolyBundle}
    (heq : p1.traits = p2.traits) (h : OracleValid T p1 bundle) :
    OracleValid T p2 bundle :=
  OracleValid.mono (ProgramTraitsSub.of_traits_eq heq) h

private theorem ord_then_eq_self (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

private theorem traitName_compare_eq_def (a b : TraitName) :
    compare a b = compare a.raw.raw b.raw.raw := by
  cases a with | mk ra => cases ra with | mk ua =>
  cases b with | mk rb => cases rb with | mk ub =>
  change ((compare ua ub).then .eq).then .eq = compare ua ub
  rw [ord_then_eq_self, ord_then_eq_self]

private theorem traitName_eq_of_compare_eq {a b : TraitName} (h : compare a b = .eq) : a = b := by
  rw [traitName_compare_eq_def] at h
  have h2 := Std.LawfulEqOrd.eq_of_compare h
  cases a with | mk ra => cases ra with | mk ua =>
  cases b with | mk rb => cases rb with | mk ub =>
  dsimp only at h2
  subst h2; rfl

private theorem traitName_compare_refl (a : TraitName) : compare a a = .eq := by
  rw [traitName_compare_eq_def]
  exact Std.ReflOrd.compare_self

private theorem traitName_compare_symm_eq (a b : TraitName) :
    (compare a b == .eq) = (compare b a == .eq) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; rw [traitName_eq_of_compare_eq h]; exact traitName_compare_refl b
  · intro h; rw [traitName_eq_of_compare_eq h]; exact traitName_compare_refl a

private theorem traitName_compare_congr_left (k ek k' : TraitName) (h : compare k ek = .eq) :
    compare k k' = compare ek k' := by
  have heq := traitName_eq_of_compare_eq h
  subst heq; rfl

private theorem specMap_insert_entries_nil {V : Type} (k : TraitName) (v : V) :
    ((SpecMap.mk ([] : List (TraitName × V))).insert k v).2.entries = [(k, v)] := rfl

private theorem specMap_insert_entries_cons {V : Type} (ek : TraitName) (ev : V)
    (tl : List (TraitName × V)) (k : TraitName) (v : V) :
    ((SpecMap.mk ((ek, ev) :: tl)).insert k v).2.entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insert k v).2.entries := by
  unfold SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_insert_containsKey_self {V : Type}
    (m : SpecMap TraitName V) (k : TraitName) (v : V) :
    (m.insert k v).2.containsKey k = true := by
  cases m with | mk es =>
  induction es with
  | nil =>
    simp [SpecMap.containsKey, SpecMap.get, specMap_insert_entries_nil, traitName_compare_refl]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.containsKey, SpecMap.get, specMap_insert_entries_cons] at ih ⊢
    cases hcmp : compare k ek with
    | lt => simp [List.find?, traitName_compare_refl]
    | eq => simp [List.find?, traitName_compare_refl]
    | gt =>
      have hne : (compare ek k == .eq) = false := by
        rw [traitName_compare_symm_eq ek k, hcmp]; rfl
      simp only [List.find?, hne]
      exact ih

private theorem specMap_insert_containsKey_old {V : Type}
    (m : SpecMap TraitName V) (k k' : TraitName) (v : V) (h : m.containsKey k' = true) :
    (m.insert k v).2.containsKey k' = true := by
  cases m with | mk es =>
  induction es with
  | nil => simp [SpecMap.containsKey, SpecMap.get] at h
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.containsKey, SpecMap.get, specMap_insert_entries_cons] at h ih ⊢
    cases hcmp : compare k ek with
    | lt =>
      simp only [List.find?_cons] at h ⊢
      cases hck : compare ek k' == .eq
      · simp [hck] at h; cases compare k k' == .eq <;> simp [h]
      · cases compare k k' == .eq <;> simp
    | eq =>
      simp only [List.find?_cons] at h ⊢
      have heq_cmp := traitName_compare_congr_left k ek k' hcmp
      cases hck : compare ek k' == .eq
      · simp [hck] at h; simp [heq_cmp, hck, h]
      · simp [heq_cmp, hck]
    | gt =>
      simp only [List.find?_cons] at h ⊢
      cases hck : compare ek k' == .eq
      · simp [hck] at h; exact ih h
      · simp

private theorem specMap_insert_containsKey_inv {V : Type}
    (m : SpecMap TraitName V) (k k' : TraitName) (v : V) (h : (m.insert k v).2.containsKey k' = true) :
    compare k k' == .eq ∨ m.containsKey k' = true := by
  cases m with | mk es =>
  induction es with
  | nil =>
    simp only [SpecMap.containsKey, SpecMap.get, specMap_insert_entries_nil, List.find?_cons] at h ⊢
    cases hck : compare k k' == .eq
    · simp [hck] at h
    · exact Or.inl rfl
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.containsKey, SpecMap.get, specMap_insert_entries_cons] at h ih ⊢
    cases hcmp : compare k ek with
    | lt =>
      rw [hcmp] at h
      simp only [List.find?] at h ⊢
      cases hck : compare k k' == .eq
      · simp [hck] at h; right; exact h
      · exact Or.inl rfl
    | eq =>
      rw [hcmp] at h
      simp only [List.find?] at h ⊢
      have heq_cmp := traitName_compare_congr_left k ek k' hcmp
      cases hck : compare k k' == .eq
      · simp [hck] at h
        rw [heq_cmp] at hck
        right
        simp [hck, h]
      · exact Or.inl rfl
    | gt =>
      rw [hcmp] at h
      simp only [List.find?] at h ⊢
      cases hck : compare ek k' == .eq
      · simp [hck] at h
        rcases ih h with hc | hc
        · exact Or.inl hc
        · right; exact hc
      · right; rfl

private theorem traitsStubProgram_traits_forIn (bundle : PolyBundle) :
    (traitsStubProgram bundle).traits =
    Id.run (forIn bundle.traits.toList SpecMap.empty (fun td traitsMap => do
      let mut mset : SpecSet TraitMethodName := SpecSet.empty
      let slots := (td.vtableMethodSlots.getD (List.range td.methods.length)) ++
        (td.vtableMethodMap.map Prod.snd) ++ (td.superTraitSlots.map (·.1))
      for i in slots do
        mset := mset.insert ⟨mkName i⟩
      pure (.yield (traitsMap.insert ⟨mkName td.id⟩ mset).2))) := by
  unfold traitsStubProgram
  simp only [Id.run, bind, pure, ← Array.forIn_toList]

theorem traitsStubProgram_containsKey (bundle : PolyBundle) (td : PolyTraitDecl)
    (htd : td ∈ bundle.traits.toList) :
    (traitsStubProgram bundle).traits.containsKey ⟨mkName td.id⟩ = true := by
  rw [traitsStubProgram_traits_forIn]
  let body : PolyTraitDecl → SpecMap TraitName (SpecSet TraitMethodName) →
      Id (ForInStep (SpecMap TraitName (SpecSet TraitMethodName))) := fun td traitsMap => do
    let mut mset : SpecSet TraitMethodName := SpecSet.empty
    let slots := (td.vtableMethodSlots.getD (List.range td.methods.length)) ++
      (td.vtableMethodMap.map Prod.snd) ++ (td.superTraitSlots.map (·.1))
    for i in slots do
      mset := mset.insert ⟨mkName i⟩
    pure (.yield (traitsMap.insert ⟨mkName td.id⟩ mset).2)
  have hgen : ∀ (tds : List PolyTraitDecl) (init : SpecMap TraitName (SpecSet TraitMethodName)),
      td ∈ tds → (Id.run (forIn tds init body)).containsKey ⟨mkName td.id⟩ = true := by
    intro tds
    induction tds with
    | nil => intro _ hmem; cases hmem
    | cons hd tl ih =>
      intro init hmem
      simp only [List.forIn_cons, Id.run, bind, pure] at ih ⊢
      dsimp only [body]
      cases hmem with
      | head =>
        have hpres : ∀ (rest : List PolyTraitDecl) (acc : SpecMap TraitName (SpecSet TraitMethodName)),
            acc.containsKey ⟨mkName td.id⟩ = true →
            (forIn rest acc body).containsKey ⟨mkName td.id⟩ = true := by
          intro rest
          induction rest with
          | nil => intro acc ha; exact ha
          | cons rhd rtl ir =>
            intro acc ha
            simp only [List.forIn_cons, bind, pure]
            dsimp only [body]
            exact ir _ (specMap_insert_containsKey_old acc ⟨mkName rhd.id⟩ ⟨mkName td.id⟩ _ ha)
        exact hpres tl _ (specMap_insert_containsKey_self init ⟨mkName td.id⟩ _)
      | tail _ htl => exact ih _ htl
  exact hgen bundle.traits.toList SpecMap.empty htd

theorem traitsStubProgram_containsKey_inv (bundle : PolyBundle) (tn : TraitName)
    (h : (traitsStubProgram bundle).traits.containsKey tn = true) :
    ∃ td ∈ bundle.traits.toList, (⟨mkName td.id⟩ : TraitName) = tn := by
  rw [traitsStubProgram_traits_forIn] at h
  let body : PolyTraitDecl → SpecMap TraitName (SpecSet TraitMethodName) →
      Id (ForInStep (SpecMap TraitName (SpecSet TraitMethodName))) := fun td traitsMap => do
    let mut mset : SpecSet TraitMethodName := SpecSet.empty
    let slots := (td.vtableMethodSlots.getD (List.range td.methods.length)) ++
      (td.vtableMethodMap.map Prod.snd) ++ (td.superTraitSlots.map (·.1))
    for i in slots do
      mset := mset.insert ⟨mkName i⟩
    pure (.yield (traitsMap.insert ⟨mkName td.id⟩ mset).2)
  have hgen : ∀ (tds : List PolyTraitDecl) (init : SpecMap TraitName (SpecSet TraitMethodName)),
      (Id.run (forIn tds init body)).containsKey tn = true →
      init.containsKey tn = true ∨ ∃ td ∈ tds, (⟨mkName td.id⟩ : TraitName) = tn := by
    intro tds
    induction tds with
    | nil => intro init hi; exact Or.inl hi
    | cons hd tl ih =>
      intro init hi
      simp only [List.forIn_cons, Id.run, bind, pure] at ih hi
      dsimp only [body] at hi
      rcases ih _ hi with hhd | ⟨td, htd, heq⟩
      · rcases specMap_insert_containsKey_inv init ⟨mkName hd.id⟩ tn _ hhd with hcmp | hold
        · exact Or.inr ⟨hd, List.Mem.head _, traitName_eq_of_compare_eq (beq_iff_eq.mp hcmp)⟩
        · exact Or.inl hold
      · exact Or.inr ⟨td, List.Mem.tail _ htd, heq⟩
  rcases hgen bundle.traits.toList SpecMap.empty h with hempty | ⟨td, htd, heq⟩
  · simp [SpecMap.containsKey, SpecMap.get, SpecMap.empty] at hempty
  · exact ⟨td, htd, heq⟩

theorem ProgramTraitsSub.of_traitsStubProgram {prog : Program} {bundle : PolyBundle}
    (h : ∀ td ∈ bundle.traits.toList, prog.traits.containsKey ⟨mkName td.id⟩ = true) :
    ProgramTraitsSub (traitsStubProgram bundle) prog := by
  intro tn htn
  obtain ⟨td, htd, rfl⟩ := traitsStubProgram_containsKey_inv bundle tn htn
  exact h td htd

theorem OracleValid.of_traitsStubProgram {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle}
    (ht : ∀ td ∈ bundle.traits.toList, prog.traits.containsKey ⟨mkName td.id⟩ = true)
    (h : OracleValid T (traitsStubProgram bundle) bundle) :
    OracleValid T prog bundle :=
  OracleValid.mono (ProgramTraitsSub.of_traitsStubProgram ht) h

end ProgramMono

/-! ## Section 2: Declarative Inversion Lemmas for `AdtHasRepr` -/

section AdtInversion

/-- Expected head `UnsafeCell` list computed by `checkPointeeRepr` for a struct. -/
def expectedTupleHeadCells (sizedFields : List (Offset × Ty)) (specSized : List ResolvedTy) :
    List (Offset × Size) :=
  (sizedFields.zip specSized).flatMap fun ((off, _), sf) =>
    match sf.pointee.unsafe_cells with
    | .Sized fcells => shiftCells off fcells
    | _ => []

/-- Expected `UnsafeCell` list computed by `checkPointeeRepr` for a union (`R22-H3`: any `!Freeze`
    non-zero-sized union covers `[0..sz)`). -/
def expectedUnionCells (specFields : List ResolvedTy) (sz : Size) : List (Offset × Size) :=
  let expFreeze := specFields.all (·.pointee.freeze)
  if expFreeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]

/-- Expected `UnsafeCell` list computed by `checkPointeeRepr` for an enum (`R26B-H1`: tagless
    single-live-variant enums per-field; `R22-H3`: any other `!Freeze` non-zero-sized enum covers `[0..sz)`). -/
def expectedEnumCells (vmap : SpecMap Int Variant) (disc : Discriminator)
    (specVariants : List (Int × List ResolvedTy)) (sz : Size) :
    List (Offset × Size) :=
  let expFreeze := specVariants.all fun (_, fs) => fs.all (·.pointee.freeze)
  let defaultExpected : List (Offset × Size) :=
    if expFreeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]
  match disc with
  | .Known d =>
    match vmap.get d, specVariants.find? (·.1 == d) with
    | some v, some (_, specFs) =>
      if v.tagger.entries.isEmpty then
        match v.ty with
        | .Tuple sizedFields _ none => expectedTupleHeadCells sizedFields specFs
        | _ => defaultExpected
      else defaultExpected
    | _, _ => defaultExpected
  | _ => defaultExpected

private theorem forIn_expectedTupleHeadCells_aux (xs : List ((Offset × Ty) × ResolvedTy))
    (acc : List (Offset × Size)) :
    (forIn xs acc (fun x __s =>
      match x.2.pointee.unsafe_cells with
      | .Sized fcells => (pure (.yield (__s ++ shiftCells x.1.1 fcells)) : Except String (ForInStep (List (Offset × Size))))
      | _ => pure (.yield __s)) : Except String (List (Offset × Size))) =
    .ok (acc ++ xs.flatMap (fun ((off, _), sf) =>
      match sf.pointee.unsafe_cells with
      | .Sized fcells => shiftCells off fcells
      | _ => [])) := by
  induction xs generalizing acc with
  | nil => simp [pure, Except.pure]
  | cons hd tl ih =>
    rcases hd with ⟨⟨off, _⟩, sf⟩
    simp only [List.forIn_cons, bind, Except.bind, Except.pure, pure]
    cases hc : sf.pointee.unsafe_cells <;> (dsimp only; erw [ih]; simp [hc, List.append_assoc])

private theorem if_error_ne_ok {P : Prop} [Decidable P] {s₁ s₂ : String}
    (h : (if P then Except.error s₁ else (Except.error s₂ : Except String Unit)) = Except.ok ()) : False := by
  by_cases hp : P <;> simp [hp] at h

private theorem forIn_Id_expectedTupleHeadCells_aux (xs : List ((Offset × Ty) × ResolvedTy))
    (acc : List (Offset × Size)) :
    (forIn (m := Id) xs acc (fun x __s =>
      match x.2.pointee.unsafe_cells with
      | .Sized fcells => (pure (.yield (__s ++ shiftCells x.1.1 fcells)) : Id (ForInStep (List (Offset × Size))))
      | _ => pure (.yield __s)) : Id (List (Offset × Size))) =
    acc ++ xs.flatMap (fun ((off, _), sf) =>
      match sf.pointee.unsafe_cells with
      | .Sized fcells => shiftCells off fcells
      | _ => []) := by
  induction xs generalizing acc with
  | nil => simp [pure]
  | cons hd tl ih =>
    rcases hd with ⟨⟨off, _⟩, sf⟩
    simp only [List.forIn_cons, bind, pure]
    cases hc : sf.pointee.unsafe_cells <;> (dsimp only; erw [ih]; simp [hc, List.append_assoc])

private theorem forIn_list_eq_flatMap_tuple (xs : List ((Offset × Ty) × ResolvedTy))
    (f : ((Offset × Ty) × ResolvedTy) → List (Offset × Size) → Except String (ForInStep (List (Offset × Size))))
    (hf : ∀ off ty sf s,
      f ((off, ty), sf) s = .ok (.yield (s ++
        match sf.pointee.unsafe_cells with
        | .Sized fcells => shiftCells off fcells
        | _ => [])))
    (acc : List (Offset × Size)) :
    forIn xs acc f = .ok (acc ++ xs.flatMap (fun ((off, _), sf) =>
      match sf.pointee.unsafe_cells with
      | .Sized fcells => shiftCells off fcells
      | _ => [])) := by
  induction xs generalizing acc with
  | nil => simp [pure, Except.pure]
  | cons hd tl ih =>
    rcases hd with ⟨⟨off, ty⟩, sf⟩
    simp only [List.forIn_cons, bind, Except.bind, List.flatMap_cons]
    rw [hf off ty sf acc]
    dsimp only
    rw [ih]
    simp [List.append_assoc]

private theorem list_eq_of_beq_list_eq {α : Type} [BEq α]
    (heq : ∀ a b : α, (a == b) = true → a = b) {xs ys : List α}
    (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [BEq.beq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [BEq.beq] at h
    | cons y ys =>
      change (x == y && xs == ys) = true at h
      simp only [Bool.and_eq_true] at h
      rw [heq x y h.1, ih h.2]

private theorem natPairList_eq_of_beq {xs ys : List (Nat × Nat)}
    (h : (xs == ys) = true) : xs = ys := by
  refine list_eq_of_beq_list_eq (fun a b hab => ?_) h
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  change (a1 == b1 && a2 == b2) = true at hab
  simp only [Bool.and_eq_true, beq_iff_eq] at hab
  rw [hab.1, hab.2]

private theorem normUnsafeCells_eq_of_beq {a b : NormUnsafeCells}
    (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | sized cs1 =>
    cases b with
    | sized cs2 => exact congrArg NormUnsafeCells.sized (natPairList_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqNormUnsafeCells.beq] at h
  | slice cs1 =>
    cases b with
    | slice cs2 => exact congrArg NormUnsafeCells.slice (natPairList_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqNormUnsafeCells.beq] at h
  | tuple h1 t1 ih =>
    cases b with
    | tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [natPairList_eq_of_beq h.1, ih h.2]
    | _ => simp [BEq.beq, instBEqNormUnsafeCells.beq] at h
  | traitObject =>
    cases b with
    | traitObject => rfl
    | _ => simp [BEq.beq, instBEqNormUnsafeCells.beq] at h

private theorem align_bytes_eq {a : Align} : a.bytes = Int.ofNat a.bytesNat := rfl

private theorem align_bytesNat_eq {a : Align} : a.bytes.toNat = a.bytesNat := by
  simp only [Align.bytes, Align.bytesNat]
  rfl

private theorem align_bytesNat_pos (a : Align) : 0 < a.bytesNat := by
  simp only [Align.bytesNat]
  exact Nat.two_pow_pos a.log2

private theorem align_le_iff_bytesNat_le {a b : Align} : a ≤ b ↔ a.bytesNat ≤ b.bytesNat := by
  change a.log2 ≤ b.log2 ↔ 2 ^ a.log2 ≤ 2 ^ b.log2
  exact (Nat.pow_le_pow_iff_right (a := 2) (by omega)).symm

private theorem align_bytes_dvd_iff {a : Align} {off : Offset} :
    a.bytes ∣ off.bytes ↔ off.bytes.toNat % a.bytesNat = 0 := by
  simp only [Align.bytes, Size.bytes, Align.bytesNat]
  constructor
  · intro h
    have hnat : (2 ^ a.log2) ∣ off.raw := Int.ofNat_dvd.mp h
    exact Nat.mod_eq_zero_of_dvd hnat
  · intro h
    have hnat : (2 ^ a.log2) ∣ off.raw := Nat.dvd_of_mod_eq_zero h
    exact Int.ofNat_dvd.mpr hnat

private theorem sizedLayoutOf?_some_iff {T : Type} [Target T] {ty : Ty} {sz al : Nat} :
    sizedLayoutOf? T ty = some (sz, al) ↔
    ∃ s a, ty.layout? T = some (.Sized s a) ∧ sz = s.bytesNat ∧ al = a.bytesNat := by
  unfold sizedLayoutOf?
  cases hl : ty.layout? T with
  | none => simp
  | some lay =>
    cases lay with
    | Sized s a =>
      simp only [Option.some.injEq, Prod.mk.injEq, LayoutStrategy.Sized.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨s, a, ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨s', a', ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    | _ => simp

private theorem isPow2Nat_one : isPow2Nat 1 = true := by decide

private theorem isPow2Nat_pos {n : Nat} (h : isPow2Nat n = true) : 0 < n := by
  unfold isPow2Nat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem two_pow_and_sub_one (k : Nat) : (2 ^ k) &&& (2 ^ k - 1) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases hik : i = k <;> by_cases hlt : i < k <;> simp [hik, hlt] <;> omega

private theorem isPow2Nat_align (a : Align) : isPow2Nat a.bytesNat = true := by
  unfold isPow2Nat Align.bytesNat
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨Nat.two_pow_pos a.log2, two_pow_and_sub_one a.log2⟩

private theorem pow2_of_and_sub_one (n : Nat) (hpos : 0 < n) (hand : n &&& (n - 1) = 0) :
    n = 2 ^ n.log2 := by
  rcases Nat.eq_zero_or_pos (n % 2) with heven | hodd
  · have hm2_pos : 0 < n / 2 := by omega
    have hland2 : (n / 2) &&& (n / 2 - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbit := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hbit
      rw [show (n - 1) / 2 = n / 2 - 1 by omega] at hbit
      simpa [Nat.testBit_and, Nat.zero_testBit] using hbit
    have ih2 := pow2_of_and_sub_one (n / 2) hm2_pos hland2
    have hlog : n.log2 = (n / 2).log2 + 1 := by
      rw [Nat.log2_def]
      have hge2 : n ≥ 2 := by omega
      simp [hge2]
    rw [hlog, Nat.pow_succ, Nat.mul_comm, ← ih2]
    omega
  · have hq0 : n / 2 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbit := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hbit
      rw [show (n - 1) / 2 = n / 2 by omega] at hbit
      simpa using hbit
    have hm1 : n = 1 := by omega
    subst hm1; simp
termination_by n

private theorem isPow2Nat_exists_pow2 {n : Nat} (h : isPow2Nat n = true) :
    ∃ k, n = 2 ^ k := by
  have hpos := isPow2Nat_pos h
  unfold isPow2Nat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨n.log2, pow2_of_and_sub_one n hpos h.2⟩

private theorem align_dvd_of_pow2_le {a : Align} {b : Nat}
    (hb : isPow2Nat b = true) (hle : a.bytesNat ≤ b) : a.bytesNat ∣ b := by
  obtain ⟨k, rfl⟩ := isPow2Nat_exists_pow2 hb
  change 2 ^ a.log2 ≤ 2 ^ k at hle
  have hk : a.log2 ≤ k := (Nat.pow_le_pow_iff_right (a := 2) (by omega)).mp hle
  exact Nat.pow_dvd_pow 2 hk

private theorem alignUp_mod_zero (x a : Nat) (ha : 0 < a) : alignUp x a % a = 0 := by
  unfold alignUp
  have hne : (a == 0) = false := by cases a with | zero => omega | succ _ => rfl
  simp [hne, Nat.mul_mod_left]

private theorem reprCFields_go_spec (cursor accAlign : Nat) (offsRev : List Nat)
    (fs : List (Nat × Nat))
    (hacc : isPow2Nat accAlign = true)
    (hfs : ∀ p ∈ fs, isPow2Nat p.2 = true) :
    let res := reprCFields.go none cursor accAlign offsRev fs
    res.1.length = offsRev.length + fs.length ∧
    ∃ newOffs, res.1 = offsRev.reverse ++ newOffs ∧
      newOffs.length = fs.length ∧
      accAlign ≤ res.2.2 ∧
      isPow2Nat res.2.2 = true ∧
      (∀ i (hi : i < fs.length) (hne : i < newOffs.length),
        (fs[i]).2 ≤ res.2.2 ∧ (newOffs[i]'hne) % (fs[i]).2 = 0) := by
  induction fs generalizing cursor accAlign offsRev with
  | nil =>
    simp [reprCFields.go, hacc]
  | cons hd tl ih =>
    rcases hd with ⟨sz, al⟩
    have hal_pow : isPow2Nat al = true := hfs (sz, al) (List.Mem.head _)
    have hal_pos : 0 < al := isPow2Nat_pos hal_pow
    have hmax_pow : isPow2Nat (max accAlign al) = true := by
      rcases Nat.le_total accAlign al with hle | hle
      · rw [Nat.max_eq_right hle]; exact hal_pow
      · rw [Nat.max_eq_left hle]; exact hacc
    have ih' := ih (alignUp cursor al + sz) (max accAlign al) (alignUp cursor al :: offsRev)
      hmax_pow (fun p hp => hfs p (List.Mem.tail _ hp))
    dsimp only at ih'
    obtain ⟨hlen, newOffs, hrev, hnewlen, hle_acc, hpow_res, hforall⟩ := ih'
    simp only [reprCFields.go, effAlign]
    refine ⟨by simp [hlen]; omega, alignUp cursor al :: newOffs, ?_, by simp [hnewlen],
      Nat.le_trans (Nat.le_max_left _ _) hle_acc, hpow_res, ?_⟩
    · rw [hrev]; simp [List.reverse_cons, List.append_assoc]
    · intro i hi hne
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact ⟨Nat.le_trans (Nat.le_max_right _ _) hle_acc, alignUp_mod_zero cursor al hal_pos⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact hforall j (by simp at hi; omega) (by simp at hne; omega)

private theorem reprCFields_spec (initOff minAlign : Nat) (fs : List (Nat × Nat))
    (hmin : isPow2Nat minAlign = true)
    (hfs : ∀ p ∈ fs, isPow2Nat p.2 = true) :
    let res := reprCFields none initOff minAlign fs
    res.1.length = fs.length ∧
    minAlign ≤ res.2.2 ∧
    isPow2Nat res.2.2 = true ∧
    (∀ i (hi : i < fs.length) (hne : i < res.1.length),
      (fs[i]).2 ≤ res.2.2 ∧ (res.1[i]'hne) % (fs[i]).2 = 0) := by
  have h := reprCFields_go_spec initOff minAlign [] fs hmin hfs
  dsimp only at h
  obtain ⟨hlen, newOffs, hrev, hnewlen, hle, hpow, hfa⟩ := h
  simp only [reprCFields, hrev, List.reverse_nil, List.nil_append] at *
  refine ⟨hnewlen, hle, hpow, fun i hi hne => hfa i hi hne⟩

theorem AdtHasRepr.ty_wf' {T : Type} [Target T] {prog : Program} {spec : AdtReprSpec}
    {r : ResolvedTy} {c : Nat} (h : AdtHasRepr T prog spec r c) :
    r.ty.checkWf T prog = .ok () :=
  wf_isOk_unit_iff.mp h.ty_wf

private theorem checkPointeeRepr_header {T : Type} [Target T] {prog : Program}
    {spec : AdtReprSpec} {ty : Ty} {pi : PointeeInfo}
    (hp : checkPointeeRepr T prog spec ty pi = .ok ()) :
    ty.layout? T = some pi.layout ∧
    pi.checkWf T prog = .ok () ∧
    (match spec with
    | .opaque isUnsafeCell isPhantomPinned =>
      (isUnsafeCell = true → pi.freeze = false ∧
        normalizeUnsafeCells pi.unsafe_cells = allNormCellsForLayout pi.layout) ∧
      (isUnsafeCell = false → pi.freeze = true →
        hasNoStaticUnsafeCells (normalizeUnsafeCells pi.unsafe_cells) = true) ∧
      (isPhantomPinned = true → pi.unpin = false)
    | .struct fields _ isUnsafeCell isPhantomPinned _ =>
      let (specSized, specUnsized) := splitStructFields fields
      pi.inhabited = fields.all (·.pointee.inhabited) ∧
      (isUnsafeCell = true → pi.freeze = false ∧
        normalizeUnsafeCells pi.unsafe_cells = allNormCellsForLayout pi.layout) ∧
      (isUnsafeCell = false →
        pi.freeze = fields.all (·.pointee.freeze) ∧
        match ty, pi.unsafe_cells, specUnsized with
        | .Tuple sizedFields _ none, .Sized cells, none =>
          normalizeCells cells = normalizeCells (expectedTupleHeadCells sizedFields specSized)
        | .Tuple sizedFields _ (some _), .Tuple headCells tailCells, some u =>
          normalizeCells headCells = normalizeCells (expectedTupleHeadCells sizedFields specSized) ∧
          normalizeUnsafeCells tailCells = normalizeUnsafeCells u.pointee.unsafe_cells
        | _, _, _ => False) ∧
      (isPhantomPinned = true → pi.unpin = false)
    | .union fields _ isPhantomPinned =>
      pi.inhabited = true ∧
      pi.freeze = fields.all (·.pointee.freeze) ∧
      (match ty, pi.unsafe_cells with
      | .Union _ _ sz _, .Sized cells =>
        normalizeCells cells = normalizeCells (expectedUnionCells fields sz)
      | _, _ => False) ∧
      (isPhantomPinned = true → pi.unpin = false)
    | .enum variants _ isPhantomPinned _ =>
      pi.inhabited = variants.any (fun (_, fs) => fs.all (·.pointee.inhabited)) ∧
      pi.freeze = variants.all (fun (_, fs) => fs.all (·.pointee.freeze)) ∧
      (match ty, pi.unsafe_cells with
      | .Enum vmap _ disc sz _, .Sized cells =>
        normalizeCells cells = normalizeCells (expectedEnumCells vmap disc variants sz)
      | _, _ => False) ∧
      (isPhantomPinned = true → pi.unpin = false)) := by
  unfold checkPointeeRepr at hp
  cases hl : ty.layout? T with
  | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at hp
  | some lay =>
    simp only [hl, bind, Except.bind] at hp
    cases hne : (pi.layout != lay) with
    | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hp
    | false =>
      have hlay : pi.layout = lay := layoutStrategy_eq_of_beq (eq_of_bne_false _ _ hne)
      subst hlay
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp
      cases hwf : (pi.checkWf T prog).isOk with
      | false => simp [hwf, throw, throwThe, MonadExceptOf.throw] at hp
      | true =>
        have hpwf : pi.checkWf T prog = .ok () := wf_isOk_unit_iff.mp hwf
        simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        refine ⟨rfl, hpwf, ?_⟩
        cases spec with
        | «opaque» isUnsafeCell isPhantomPinned =>
          dsimp only at hp ⊢
          have hpp_of : ∀ (hrem : (if (isPhantomPinned && pi.unpin) = true then
              throw "PhantomPinned must have unpin = false" else pure ()) = Except.ok ()),
              isPhantomPinned = true → pi.unpin = false := by
            intro hrem hpp; subst hpp
            cases hun : pi.unpin with
            | false => rfl
            | true => simp [hun, throw, throwThe, MonadExceptOf.throw] at hrem
          cases isUnsafeCell
          · simp only [Bool.false_eq_true, ↓reduceIte] at hp
            cases hfr : pi.freeze with
            | false =>
              simp only [hfr, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp
              exact ⟨fun hc => Bool.noConfusion hc, fun _ hc => Bool.noConfusion hc, hpp_of hp⟩
            | true =>
              simp only [hfr, Bool.true_and] at hp
              cases hem : hasNoStaticUnsafeCells (normalizeUnsafeCells pi.unsafe_cells) with
              | false => simp [hem, throw, throwThe, MonadExceptOf.throw] at hp
              | true =>
                simp only [hem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                exact ⟨fun hc => Bool.noConfusion hc, fun _ _ => rfl, hpp_of hp⟩
          · simp only [↓reduceIte] at hp
            cases hfr : pi.freeze with
            | true => simp [hfr, throw, throwThe, MonadExceptOf.throw] at hp
            | false =>
              simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hp
              cases hnc : (normalizeUnsafeCells pi.unsafe_cells != allNormCellsForLayout pi.layout) with
              | true => simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp
              | false =>
                simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hp
                exact ⟨fun _ => ⟨rfl, normUnsafeCells_eq_of_beq (eq_of_bne_false _ _ hnc)⟩,
                  fun hc _ => Bool.noConfusion hc, hpp_of hp⟩
        | struct fields _ isUnsafeCell isPhantomPinned _ =>
          dsimp only at hp ⊢
          cases hinh : (pi.inhabited != fields.all (·.pointee.inhabited)) with
          | true => simp [hinh, throw, throwThe, MonadExceptOf.throw] at hp
          | false =>
            have hinh_eq : pi.inhabited = fields.all (·.pointee.inhabited) := by
              cases a : pi.inhabited <;> cases b : fields.all (·.pointee.inhabited) <;>
                first | rfl | (rw [a, b] at hinh; exact absurd hinh (by decide))
            simp only [hinh, Bool.false_eq_true, ↓reduceIte] at hp
            cases isUnsafeCell
            · simp only [Bool.false_eq_true, ↓reduceIte] at hp
              cases hfr : (pi.freeze != fields.all (·.pointee.freeze)) with
              | true => simp [hfr, throw, throwThe, MonadExceptOf.throw] at hp
              | false =>
                have hfr_eq : pi.freeze = fields.all (·.pointee.freeze) := by
                  cases a : pi.freeze <;> cases b : fields.all (·.pointee.freeze) <;>
                    first | rfl | (rw [a, b] at hfr; exact absurd hfr (by decide))
                simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hp
                refine ⟨hinh_eq, fun hc => Bool.noConfusion hc, fun _ => ⟨hfr_eq, ?_⟩, ?_⟩
                · cases ty with
                  | Tuple sizedFields head unsized =>
                    cases unsized with
                    | none =>
                      cases juc : pi.unsafe_cells with
                      | Sized cells =>
                        cases hsu : (splitStructFields fields).2 with
                        | none =>
                          simp only [juc, hsu] at hp
                          erw [forIn_expectedTupleHeadCells_aux] at hp
                          simp only [List.nil_append] at hp
                          split at hp
                          · simp [throw, throwThe, MonadExceptOf.throw] at hp
                          · rename_i hnc_ne
                            exact natPairList_eq_of_beq (eq_of_bne_false _ _ (Bool.eq_false_iff.mpr hnc_ne))
                        | some u => simp [juc, hsu, throw, throwThe, MonadExceptOf.throw] at hp
                      | _ => simp [juc, throw, throwThe, MonadExceptOf.throw] at hp
                    | some _ =>
                      cases juc : pi.unsafe_cells with
                      | Tuple headCells tailCells =>
                        cases hsu : (splitStructFields fields).2 with
                        | none => simp [juc, hsu, throw, throwThe, MonadExceptOf.throw] at hp
                        | some u =>
                          simp only [juc, hsu] at hp
                          erw [forIn_expectedTupleHeadCells_aux] at hp
                          simp only [List.nil_append] at hp
                          split at hp
                          · simp [throw, throwThe, MonadExceptOf.throw] at hp
                          · rename_i hnc1_ne
                            split at hp
                            · simp [throw, throwThe, MonadExceptOf.throw] at hp
                            · rename_i hnc2_ne
                              exact ⟨natPairList_eq_of_beq (eq_of_bne_false _ _ (Bool.eq_false_iff.mpr hnc1_ne)),
                                normUnsafeCells_eq_of_beq (eq_of_bne_false _ _ (Bool.eq_false_iff.mpr hnc2_ne))⟩
                      | _ => simp [juc, throw, throwThe, MonadExceptOf.throw] at hp
                  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hp
                · cases ty with
                  | Tuple sizedFields head unsized =>
                    cases unsized <;> cases juc : pi.unsafe_cells <;> cases hsu : (splitStructFields fields).2 <;>
                      simp [juc, hsu, throw, throwThe, MonadExceptOf.throw] at hp
                    · erw [forIn_expectedTupleHeadCells_aux] at hp
                      simp only [List.nil_append] at hp
                      split at hp
                      · intro hpp; subst hpp
                        cases hun : pi.unpin with
                        | false => rfl
                        | true => simp [hun] at hp
                      · cases hp
                    · erw [forIn_expectedTupleHeadCells_aux] at hp
                      simp only [List.nil_append] at hp
                      split at hp
                      · split at hp
                        · cases hp
                        · intro hpp; subst hpp
                          cases hun : pi.unpin with
                          | false => rfl
                          | true => simp [hun] at hp
                      · cases hp
                  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hp
            · simp only [↓reduceIte] at hp
              cases hfr : pi.freeze with
              | true => simp [hfr, throw, throwThe, MonadExceptOf.throw] at hp
              | false =>
                simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hp
                cases hnc : (normalizeUnsafeCells pi.unsafe_cells != allNormCellsForLayout pi.layout) with
                | true => simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp
                | false =>
                  simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hp
                  exact ⟨hinh_eq, fun _ => ⟨rfl, normUnsafeCells_eq_of_beq (eq_of_bne_false _ _ hnc)⟩,
                    fun hc => Bool.noConfusion hc, fun hpp => by
                      subst hpp
                      cases hun : pi.unpin with
                      | false => rfl
                      | true => simp [hun, throw, throwThe, MonadExceptOf.throw] at hp⟩
        | union fields _ isPhantomPinned =>
          dsimp only at hp ⊢
          cases hinh : pi.inhabited with
          | false => simp [hinh, throw, throwThe, MonadExceptOf.throw] at hp
          | true =>
            simp only [hinh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
            cases hfr : (pi.freeze != fields.all (·.pointee.freeze)) with
            | true => simp [hfr, throw, throwThe, MonadExceptOf.throw] at hp
            | false =>
              have hfr_eq : pi.freeze = fields.all (·.pointee.freeze) := by
                cases a : pi.freeze <;> cases b : fields.all (·.pointee.freeze) <;>
                  first | rfl | (rw [a, b] at hfr; exact absurd hfr (by decide))
              simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hp
              refine ⟨rfl, hfr_eq, ?_, ?_⟩
              · cases ty with
                | Union _ _ sz _ =>
                  cases juc : pi.unsafe_cells with
                  | Sized cells =>
                    simp only [juc] at hp
                    cases hnc : (normalizeCells cells != normalizeCells (expectedUnionCells fields sz)) with
                    | true =>
                      unfold expectedUnionCells at hnc
                      simp only [hnc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hp
                      cases hp
                    | false => exact natPairList_eq_of_beq (eq_of_bne_false _ _ hnc)
                  | _ => simp [juc, throw, throwThe, MonadExceptOf.throw] at hp
                | _ => simp [throw, throwThe, MonadExceptOf.throw] at hp
              · cases ty with
                | Union _ _ sz _ =>
                  cases juc : pi.unsafe_cells with
                  | Sized cells =>
                    simp only [juc] at hp
                    intro hpp; subst hpp
                    cases hun : pi.unpin with
                    | false => rfl
                    | true =>
                      simp [hun, throw, throwThe, MonadExceptOf.throw] at hp
                      split at hp <;> split at hp <;> cases hp
                  | _ => simp [juc, throw, throwThe, MonadExceptOf.throw] at hp
                | _ => simp [throw, throwThe, MonadExceptOf.throw] at hp
        | enum variants _ isPhantomPinned _ =>
          dsimp only at hp ⊢
          cases hinh : (pi.inhabited != variants.any fun x => x.2.all (·.pointee.inhabited)) with
          | true => simp [hinh, throw, throwThe, MonadExceptOf.throw] at hp
          | false =>
            have hinh_eq : pi.inhabited = variants.any fun x => x.2.all (·.pointee.inhabited) := by
              cases a : pi.inhabited <;> cases b : variants.any fun x => x.2.all (·.pointee.inhabited) <;>
                first | rfl | (rw [a, b] at hinh; exact absurd hinh (by decide))
            simp only [hinh, Bool.false_eq_true, ↓reduceIte] at hp
            cases hfr : (pi.freeze != variants.all fun x => x.2.all (·.pointee.freeze)) with
            | true => simp [hfr, throw, throwThe, MonadExceptOf.throw] at hp
            | false =>
              have hfr_eq : pi.freeze = variants.all fun x => x.2.all (·.pointee.freeze) := by
                cases a : pi.freeze <;> cases b : variants.all fun x => x.2.all (·.pointee.freeze) <;>
                  first | rfl | (rw [a, b] at hfr; exact absurd hfr (by decide))
              simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hp
              refine ⟨hinh_eq, hfr_eq, ?_, ?_⟩
              · cases ty with
                | Enum vmap _ disc sz _ =>
                  cases juc : pi.unsafe_cells with
                  | Sized cells =>
                    have hp' := hp
                    simp only [juc] at hp'
                    cases hnc : (normalizeCells cells != normalizeCells (expectedEnumCells vmap disc variants sz)) with
                    | false => exact natPairList_eq_of_beq (eq_of_bne_false _ _ hnc)
                    | true =>
                      exfalso
                      cases hdisc : disc with
                      | Invalid =>
                        simp only [hdisc, expectedEnumCells, bne_iff_ne, ne_eq] at hnc
                        simp only [hdisc] at hp'
                        simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                      | Branch _ _ _ _ =>
                        simp only [hdisc, expectedEnumCells, bne_iff_ne, ne_eq] at hnc
                        simp only [hdisc] at hp'
                        simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                      | Known d =>
                        simp only [hdisc, expectedEnumCells] at hnc
                        simp only [hdisc] at hp'
                        cases hv : vmap.get d with
                        | none =>
                          simp only [hv, bne_iff_ne, ne_eq] at hnc
                          simp only [hv] at hp'
                          simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                        | some v =>
                          cases hf : variants.find? (·.1 == d) with
                          | none =>
                            simp only [hv, hf, bne_iff_ne, ne_eq] at hnc
                            simp only [hv, hf] at hp'
                            simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                          | some p =>
                            rcases p with ⟨_, specFs⟩
                            simp only [hv, hf] at hnc hp'
                            cases htag : v.tagger.entries.isEmpty with
                            | false =>
                              simp only [htag, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hnc
                              simp only [htag] at hp'
                              simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                            | true =>
                              simp only [htag, ↓reduceIte] at hnc
                              simp only [htag] at hp'
                              cases htyv : v.ty with
                              | Tuple sizedFields _ unsized =>
                                cases unsized with
                                | some _ =>
                                  simp only [htyv, bne_iff_ne, ne_eq] at hnc
                                  simp only [htyv] at hp'
                                  simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                                | none =>
                                  simp only [htyv, expectedTupleHeadCells, bne_iff_ne, ne_eq] at hnc
                                  simp only [htyv] at hp'
                                  erw [forIn_Id_expectedTupleHeadCells_aux] at hp'
                                  simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                              | _ =>
                                simp only [htyv, bne_iff_ne, ne_eq] at hnc
                                simp only [htyv] at hp'
                                simp [hnc, throw, throwThe, MonadExceptOf.throw] at hp'
                  | _ => simp [juc, throw, throwThe, MonadExceptOf.throw] at hp
                | _ => simp [throw, throwThe, MonadExceptOf.throw] at hp
              · cases ty with
                | Enum vmap _ disc sz _ =>
                  cases juc : pi.unsafe_cells with
                  | Sized cells =>
                    simp only [juc] at hp
                    intro hpp; subst hpp
                    cases hun : pi.unpin with
                    | false => rfl
                    | true =>
                      simp [hun, throw, throwThe, MonadExceptOf.throw] at hp
                      exact False.elim (if_error_ne_ok hp)
                  | _ => simp [juc, throw, throwThe, MonadExceptOf.throw] at hp
                | _ => simp [throw, throwThe, MonadExceptOf.throw] at hp

theorem AdtHasRepr.layout_eq {T : Type} [Target T] {prog : Program} {spec : AdtReprSpec}
    {r : ResolvedTy} {c : Nat} (h : AdtHasRepr T prog spec r c) :
    r.ty.layout? T = some r.pointee.layout :=
  (checkPointeeRepr_header h.pointee_ok).1

theorem AdtHasRepr.pointee_wf {T : Type} [Target T] {prog : Program} {spec : AdtReprSpec}
    {r : ResolvedTy} {c : Nat} (h : AdtHasRepr T prog spec r c) :
    r.pointee.checkWf T prog = .ok () :=
  (checkPointeeRepr_header h.pointee_ok).2.1

theorem AdtHasRepr.inv_opaque {T : Type} [Target T] {prog : Program}
    {isUnsafeCell isPhantomPinned : Bool} {r : ResolvedTy} {c : Nat}
    (h : AdtHasRepr T prog (.opaque isUnsafeCell isPhantomPinned) r c) :
    r.ty.Wf T prog ∧
    r.ty.layout? T = some r.pointee.layout ∧
    r.pointee.checkWf T prog = .ok () ∧
    (isUnsafeCell = true → r.pointee.freeze = false ∧
      normalizeUnsafeCells r.pointee.unsafe_cells = allNormCellsForLayout r.pointee.layout) ∧
    (isUnsafeCell = false → r.pointee.freeze = true →
      hasNoStaticUnsafeCells (normalizeUnsafeCells r.pointee.unsafe_cells) = true) ∧
    (isPhantomPinned = true → r.pointee.unpin = false) := by
  have hh := checkPointeeRepr_header h.pointee_ok
  exact ⟨h.ty_wf, hh.1, hh.2.1, hh.2.2⟩

private theorem forIn_list_punit_all {α : Type} (xs : List α)
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (P : α → Prop)
    {u : PUnit} (h : forIn xs PUnit.unit f = .ok u)
    (hf : ∀ x ∈ xs, ∀ st, f x PUnit.unit = .ok st → st = .yield PUnit.unit ∧ P x) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    intro x hx
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hhd : f hd PUnit.unit with
    | error e => simp [hhd] at h
    | ok st =>
      obtain ⟨rfl, hp⟩ := hf hd (List.Mem.head _) st hhd
      simp only [hhd] at h
      cases hx with
      | head => exact hp
      | tail _ htl => exact ih h (fun y hy => hf y (List.Mem.tail _ hy)) x htl

private theorem forIn_list_map_append {α β : Type} (xs : List α)
    (step : α → Except String β)
    {f : α → List β → Except String (ForInStep (List β))}
    (acc0 res : List β) (h : forIn xs acc0 f = .ok res)
    (hf : ∀ x acc st, f x acc = .ok st → ∃ b, step x = .ok b ∧ st = .yield (acc ++ [b])) :
    ∃ mapped, res = acc0 ++ mapped ∧ mapped.length = xs.length ∧
      (∀ i (hi : i < xs.length) (hm : i < mapped.length), step (xs[i]) = .ok (mapped[i]'hm)) := by
  induction xs generalizing acc0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨[], by simp, rfl, fun i hi _ => ?_⟩
    simp at hi
  | cons hd tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hhd : f hd acc0 with
    | error e => simp [hhd] at h
    | ok st =>
      obtain ⟨b, hb, rfl⟩ := hf hd acc0 st hhd
      simp only [hhd] at h
      obtain ⟨mapped, hres, hlen, hfa⟩ := ih (acc0 ++ [b]) h
      refine ⟨b :: mapped, by rw [hres, List.append_assoc]; simp, by simp [hlen], fun i hi hm => ?_⟩
      cases i with
      | zero => exact hb
      | succ j => exact hfa j (by simp at hi; omega) (by simp at hm; omega)

private theorem splitStructFields_spec (fields : List ResolvedTy) :
    ((splitStructFields fields).2 = none → (splitStructFields fields).1 = fields) ∧
    (∀ u, (splitStructFields fields).2 = some u →
      fields = (splitStructFields fields).1 ++ [u] ∧
      (splitStructFields fields).1 = fields.take (splitStructFields fields).1.length) := by
  unfold splitStructFields
  cases hrev : fields.reverse with
  | nil =>
    have hf : fields = [] := List.reverse_eq_nil_iff.mp hrev
    subst hf; simp
  | cons last revInit =>
    have hf : fields = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    cases hsz : last.pointee.layout.isSized with
    | true => simp [hsz]
    | false =>
      simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, fun u hu => ?_⟩
      · intro hc; cases hc
      · cases hu
        refine ⟨hf, ?_⟩
        conv => rhs; rw [hf]
        simp

private theorem checkTupleFieldsMatch_spec {specFields : List ResolvedTy}
    {sizedFields : List (Offset × Ty)} {unsizedField : Option Ty}
    (h : checkTupleFieldsMatch specFields sizedFields unsizedField = .ok ()) :
    let (specSized, specUnsized) := splitStructFields specFields
    sizedFields.length = specSized.length ∧
    (∀ i (hi : i < sizedFields.length) (hs : i < specSized.length), (sizedFields[i]).2 = (specSized[i]'hs).ty) ∧
    (unsizedField = none → specUnsized = none) ∧
    (∀ uf, unsizedField = some uf → ∃ sTail, specUnsized = some sTail ∧ uf = sTail.ty) := by
  unfold checkTupleFieldsMatch at h
  dsimp only at h ⊢
  cases hlen : (sizedFields.length != (splitStructFields specFields).1.length) with
  | true => simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    have hlen_eq : sizedFields.length = (splitStructFields specFields).1.length := by
      cases hbeq : (sizedFields.length == (splitStructFields specFields).1.length)
      · simp [bne, hbeq] at hlen
      · exact Nat.eq_of_beq_eq_true hbeq
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    obtain ⟨_, hfor, hmatch⟩ := except_bind_ok h
    have hall := forIn_list_punit_all (sizedFields.zip (splitStructFields specFields).1)
      (fun ((_, layoutTy), specF) => layoutTy = specF.ty) hfor
      (fun ((_, layoutTy), specF) _ st hst => by
        dsimp only at hst
        cases hne : (layoutTy != specF.ty) with
        | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hst
        | false =>
          simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hst
          exact ⟨hst.symm, ty_eq_of_beq' (eq_of_bne_false _ _ hne)⟩)
    refine ⟨hlen_eq, fun i hi hs => ?_, ?_, ?_⟩
    · have hmem : ((sizedFields[i]), ((splitStructFields specFields).1[i]'hs)) ∈
          sizedFields.zip (splitStructFields specFields).1 := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
      exact hall _ hmem
    · intro hun; subst hun
      cases hsu : (splitStructFields specFields).2 with
      | none => rfl
      | some _ => simp [hsu, throw, throwThe, MonadExceptOf.throw] at hmatch
    · intro uf huf; subst huf
      cases hsu : (splitStructFields specFields).2 with
      | none => simp [hsu, throw, throwThe, MonadExceptOf.throw] at hmatch
      | some sTail =>
        simp only [hsu] at hmatch
        cases hne : (uf != sTail.ty) with
        | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hmatch
        | false => exact ⟨sTail, rfl, ty_eq_of_beq' (eq_of_bne_false _ _ hne)⟩

private theorem checkTupleReasonablyAligned_spec {T : Type} [Target T]
    {sizedFields : List (Offset × Ty)} {headAlign : Align}
    (h : checkTupleReasonablyAligned T sizedFields headAlign.bytes.toNat = .ok ()) :
    ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
      fty.layout? T = some (.Sized fsz fal) →
      fal ≤ headAlign ∧ fal.bytes ∣ off.bytes := by
  unfold checkTupleReasonablyAligned at h
  obtain ⟨_, hfor, _⟩ := except_bind_ok h
  have hall := forIn_list_punit_all sizedFields
    (fun (off, fty) => ∀ fsz fal, fty.layout? T = some (.Sized fsz fal) →
      fal ≤ headAlign ∧ fal.bytes ∣ off.bytes)
    hfor
    (fun (off, fty) _ st hst => by
      dsimp only at hst
      cases hsa : sizedLayoutOf? T fty with
      | none => simp [hsa, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
      | some p =>
        rcases p with ⟨fsz0, fal0⟩
        simp only [hsa] at hst
        cases hmod : (fal0 == 0 || off.bytes.toNat % fal0 != 0) with
        | true => simp [hmod, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hst
        | false =>
          simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hst
          cases hlt : decide (headAlign.bytes.toNat < fal0) with
          | true =>
            have hlt' : headAlign.bytes.toNat < fal0 := of_decide_eq_true hlt
            simp [hlt', throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
          | false =>
            have hle' : ¬ (headAlign.bytes.toNat < fal0) := of_decide_eq_false hlt
            simp only [hle', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hst
            refine ⟨hst.symm, fun fsz fal hlay => ?_⟩
            have hsa' := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
            rw [hsa] at hsa'; cases hsa'
            have hmod_zero : off.bytes.toNat % fal.bytesNat = 0 := by
              have h1 : (off.bytes.toNat % fal.bytesNat != 0) = false := by
                cases h2 : (off.bytes.toNat % fal.bytesNat != 0) <;> simp_all
              exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ h1)
            have hle : ¬ (headAlign.bytes.toNat < fal.bytesNat) := of_decide_eq_false hlt
            rw [align_bytesNat_eq] at hle
            exact ⟨align_le_iff_bytesNat_le.mpr (by omega), align_bytes_dvd_iff.mpr hmod_zero⟩)
  intro off fty fsz fal hmem hlay
  exact hall (off, fty) hmem fsz fal hlay

private theorem checkTupleTransparent_align {T : Type} [Target T]
    {reprOpts : ReprOptions} {sizedFields : List (Offset × Ty)}
    {head : TupleHeadLayout} {unsizedField : Option Ty}
    (h : checkTupleTransparent T reprOpts sizedFields head unsizedField = .ok ()) :
    ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
      fty.layout? T = some (.Sized fsz fal) →
      fal ≤ head.align ∧ fal.bytes ∣ off.bytes := by
  unfold checkTupleTransparent at h
  obtain ⟨_, _, hrest⟩ := except_bind_ok h
  let stepFn : (Offset × Ty) → List (Nat × Nat × Nat) → Except String (ForInStep (List (Nat × Nat × Nat))) :=
    fun (off, fty) nonZsts => do
      let some (fsz, fal) := sizedLayoutOf? T fty | throw s!"expected sized head field {repr fty}"
      if !(fsz == 0 && fal == 1) then
        pure (.yield (nonZsts ++ [(off.bytes.toNat, fsz, fal)]))
      else
        pure (.yield nonZsts)
  have hloop : ∀ (xs : List (Offset × Ty)) (acc res : List (Nat × Nat × Nat)),
      forIn xs acc stepFn = .ok res →
      ∀ off fty fsz fal, (off, fty) ∈ xs → fty.layout? T = some (.Sized fsz fal) →
        (fsz.bytesNat = 0 ∧ fal.bytesNat = 1) ∨ (off.bytes.toNat, fsz.bytesNat, fal.bytesNat) ∈ res := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ _ _ hm; cases hm
    | cons hd tl ih =>
      intro acc res hfor off fty fsz fal hm hlay
      rcases hd with ⟨o0, t0⟩
      simp only [List.forIn_cons, bind, Except.bind] at hfor
      obtain ⟨step, hstep, htail⟩ := except_bind_ok hfor
      dsimp only [stepFn] at hstep
      cases hsa : sizedLayoutOf? T t0 with
      | none => simp [hsa, throw, throwThe, MonadExceptOf.throw] at hstep
      | some p0 =>
        rcases p0 with ⟨fsz0, fal0⟩
        simp only [hsa] at hstep
        cases hcond : !(fsz0 == 0 && fal0 == 1) with
        | true =>
          simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hstep
          subst hstep
          have hmem_res : ∀ (ys : List (Offset × Ty)) (a r : List (Nat × Nat × Nat)) (x : Nat × Nat × Nat),
              forIn ys a stepFn = .ok r → x ∈ a → x ∈ r := by
            intro ys
            induction ys with
            | nil => intro a r x hr hx; simp [pure, Except.pure] at hr; subst hr; exact hx
            | cons yhd ytl yih =>
              intro a r x hr hx
              simp only [List.forIn_cons, bind, Except.bind] at hr
              obtain ⟨ys, hys, hyr⟩ := except_bind_ok hr
              dsimp only [stepFn] at hys
              cases hysa : sizedLayoutOf? T yhd.2 with
              | none => simp [hysa, throw, throwThe, MonadExceptOf.throw] at hys
              | some yp =>
                simp only [hysa] at hys
                split at hys <;> (simp only [pure, Except.pure, Except.ok.injEq] at hys; subst hys)
                · exact yih _ _ _ hyr (by simp [hx])
                · exact yih _ _ _ hyr hx
          cases hm with
          | head =>
            right
            have hsa' := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
            rw [hsa] at hsa'; cases hsa'
            exact hmem_res tl _ res _ htail (by simp)
          | tail _ htl => exact ih _ res htail off fty fsz fal htl hlay
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hstep
          subst hstep
          cases hm with
          | head =>
            left
            have hsa' := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
            rw [hsa] at hsa'; cases hsa'
            cases h1 : (fsz.bytesNat == 0 && fal.bytesNat == 1) with
            | true => simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1
            | false => simp [h1] at hcond
          | tail _ htl => exact ih _ res htail off fty fsz fal htl hlay
  obtain ⟨nonZsts, hfor, hfin⟩ := except_bind_ok hrest
  have hfor' : forIn sizedFields [] stepFn = .ok nonZsts := hfor
  intro off fty fsz fal hmem hlay
  rcases hloop sizedFields [] nonZsts hfor' off fty fsz fal hmem hlay with ⟨_, hfal1⟩ | hnz
  · refine ⟨align_le_iff_bytesNat_le.mpr ?_, align_bytes_dvd_iff.mpr ?_⟩
    · rw [hfal1]; exact align_bytesNat_pos head.align
    · rw [hfal1]; exact Nat.mod_one _
  · cases unsizedField with
    | none =>
      dsimp only at hfin
      cases hnz_eq : nonZsts with
      | nil => rw [hnz_eq] at hnz; cases hnz
      | cons a0 tl0 =>
        cases tl0 with
        | nil =>
          rcases a0 with ⟨o0, sz0, al0⟩
          rw [hnz_eq] at hfin hnz
          simp only [List.mem_singleton, Prod.mk.injEq] at hnz
          rcases hnz with ⟨rfl, rfl, rfl⟩
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hfin
          split at hfin
          · simp [throw, throwThe, MonadExceptOf.throw] at hfin
          · rename_i hok
            have ho : off.bytes.toNat = 0 := by
              cases h0 : (off.bytes.toNat != 0)
              · exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ h0)
              · exfalso; apply hok; left; left; exact bne_iff_ne.mp h0
            have hal : head.align.bytes.toNat = fal.bytesNat := by
              cases h1 : (head.align.bytes.toNat != fal.bytesNat)
              · exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ h1)
              · exfalso; apply hok; right; exact bne_iff_ne.mp h1
            rw [align_bytesNat_eq] at hal
            exact ⟨align_le_iff_bytesNat_le.mpr (by omega), align_bytes_dvd_iff.mpr (by simp [ho])⟩
        | cons _ _ =>
          rw [hnz_eq] at hfin; simp [throw, throwThe, MonadExceptOf.throw] at hfin
    | some _ =>
      dsimp only at hfin
      cases hnz_emp : nonZsts.isEmpty with
      | true => rw [List.isEmpty_iff.mp hnz_emp] at hnz; cases hnz
      | false => simp [hnz_emp, throw, throwThe, MonadExceptOf.throw] at hfin

private theorem checkTupleReprC_align {T : Type} [Target T]
    {alignModif : Option AlignmentModifier} {initOff : Nat}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    {unsizedField : Option Ty}
    (hnopack : ∀ p, alignModif ≠ some (.Pack p))
    (h : checkTupleReprC T alignModif initOff sizedFields head unsizedField = .ok ()) :
    ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
      fty.layout? T = some (.Sized fsz fal) →
      fal ≤ head.align ∧ fal.bytes ∣ off.bytes := by
  unfold checkTupleReprC at h
  have hcont : ∀ (minAlign : Nat) (fieldSAs : List (Nat × Nat)) (u : PUnit)
      {f1 : (Offset × Ty) → List (Nat × Nat) → Except String (ForInStep (List (Nat × Nat)))}
      {f2 : ((Offset × Ty) × Nat) → PUnit → Except String (ForInStep PUnit)},
      isPow2Nat minAlign = true →
      forIn sizedFields [] f1 = .ok fieldSAs →
      (∀ x acc st, f1 x acc = .ok st →
        ∃ sa, sizedLayoutOf? T x.2 = some sa ∧ st = .yield (acc ++ [sa])) →
      forIn (sizedFields.zip (reprCFields none initOff minAlign fieldSAs).1) PUnit.unit f2 = .ok u →
      (∀ p ∈ sizedFields.zip (reprCFields none initOff minAlign fieldSAs).1,
        ∀ st, f2 p PUnit.unit = .ok st → st = .yield PUnit.unit ∧ p.1.1.bytes.toNat = p.2) →
      head.align.bytes.toNat = (reprCFields none initOff minAlign fieldSAs).2.2 →
      ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
        fty.layout? T = some (.Sized fsz fal) →
        fal ≤ head.align ∧ fal.bytes ∣ off.bytes := by
    intro minAlign fieldSAs u f1 f2 hmin_pow hfsas hf1 hfor_offs hf2 hal_eq
    obtain ⟨mapped, hm_eq, hm_len, hm_step⟩ := forIn_list_map_append sizedFields
      (fun (_, fty) => match sizedLayoutOf? T fty with
        | some sa => .ok sa
        | none => .error s!"expected sized head field {repr fty}")
      [] fieldSAs hfsas
      (fun x acc st hst => by
        obtain ⟨sa, hsa, hst'⟩ := hf1 x acc st hst
        refine ⟨sa, ?_, hst'⟩
        dsimp only; rw [hsa])
    rw [List.nil_append] at hm_eq
    subst fieldSAs
    have hpow_sas : ∀ p ∈ mapped, isPow2Nat p.2 = true := by
      intro p hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      have hst := hm_step i (by omega) hi
      cases hsa : sizedLayoutOf? T (sizedFields[i]'(by omega)).2 with
      | none => simp [hsa] at hst
      | some sa =>
        simp only [hsa, Except.ok.injEq] at hst
        rw [← hst]
        obtain ⟨_, fal0, _, _, hal_eq'⟩ := sizedLayoutOf?_some_iff.mp hsa
        rw [hal_eq']; exact isPow2Nat_align fal0
    have hrc := reprCFields_spec initOff minAlign mapped hmin_pow hpow_sas
    dsimp only at hrc
    obtain ⟨hlen_offs, _, _, hfa_rc⟩ := hrc
    have hzip_eq := forIn_list_punit_all (sizedFields.zip (reprCFields none initOff minAlign mapped).1)
      (fun ((off, _), expOff) => off.bytes.toNat = expOff) hfor_offs hf2
    intro off fty fsz fal hmem hlay
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, heq_elem⟩ := hmem
    have hst := hm_step i hi (by omega)
    dsimp only at hst
    have hsa_i : sizedLayoutOf? T (sizedFields[i]'hi).2 = some (fsz.bytesNat, fal.bytesNat) := by
      rw [heq_elem]; exact sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
    rw [hsa_i, Except.ok.injEq] at hst
    have hrc_i := hfa_rc i (by omega) (by omega)
    rw [← hst] at hrc_i
    have hoff_mem : (sizedFields[i], (reprCFields none initOff minAlign mapped).1[i]'(by omega)) ∈
        sizedFields.zip (reprCFields none initOff minAlign mapped).1 := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
    have hoff_eq := hzip_eq _ hoff_mem
    rw [heq_elem] at hoff_eq
    dsimp only at hoff_eq
    rw [align_bytesNat_eq] at hal_eq
    refine ⟨align_le_iff_bytesNat_le.mpr (by omega), align_bytes_dvd_iff.mpr ?_⟩
    rw [hoff_eq]; exact hrc_i.2
  have hf1_spec : ∀ (x : Offset × Ty) (acc : List (Nat × Nat)) (st : ForInStep (List (Nat × Nat))),
      ((match sizedLayoutOf? T x.2 with
      | some sa => pure (ForInStep.yield (acc ++ [sa]))
      | _ => do
        throw s!"expected sized head field {repr x.2}"
        pure (ForInStep.yield acc)) : Except String (ForInStep (List (Nat × Nat)))) = .ok st →
      ∃ sa, sizedLayoutOf? T x.2 = some sa ∧ st = .yield (acc ++ [sa]) := by
    intro x acc st hst
    cases hsa : sizedLayoutOf? T x.2 with
    | none => simp [hsa, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
    | some sa =>
      simp only [hsa, pure, Except.pure, Except.ok.injEq] at hst
      exact ⟨sa, rfl, hst.symm⟩
  have hf2_spec : ∀ (p : (Offset × Ty) × Nat) (st : ForInStep PUnit),
      ((if p.1.1.bytes.toNat != p.2 then do
        throw s!"repr(C) field offset {p.1.1.bytes} != expected {p.2}"
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)) : Except String (ForInStep PUnit)) = .ok st →
      st = .yield PUnit.unit ∧ p.1.1.bytes.toNat = p.2 := by
    intro p st hst
    cases hne : (p.1.1.bytes.toNat != p.2) with
    | true => simp [hne, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
    | false =>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hst
      exact ⟨hst.symm, Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)⟩
  cases alignModif with
  | none =>
    dsimp only at h
    obtain ⟨x, hx, hbody⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hx
    subst hx
    obtain ⟨fieldSAs, hfsas, hrest⟩ := except_bind_ok hbody
    obtain ⟨u, hfor_offs, hal_rest⟩ := except_bind_ok hrest
    have hal_eq : head.align.bytes.toNat = (reprCFields none initOff 1 fieldSAs).2.2 := by
      cases hne : (head.align.bytes.toNat != (reprCFields none initOff 1 fieldSAs).2.2) with
      | true => simp [hne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hal_rest
      | false => exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)
    exact hcont 1 fieldSAs u isPow2Nat_one hfsas (fun x acc st hst => hf1_spec x acc st hst)
      hfor_offs (fun p _ st hst => hf2_spec p st hst) hal_eq
  | some m =>
    cases m with
    | Pack p => exact absurd rfl (hnopack p)
    | Align a =>
      dsimp only at h
      cases hva : isValidReprAlign a with
      | false => simp [hva, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨x, hx, hbody⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        subst hx
        obtain ⟨fieldSAs, hfsas, hrest⟩ := except_bind_ok hbody
        obtain ⟨u, hfor_offs, hal_rest⟩ := except_bind_ok hrest
        have hal_eq : head.align.bytes.toNat = (reprCFields none initOff a fieldSAs).2.2 := by
          cases hne : (head.align.bytes.toNat != (reprCFields none initOff a fieldSAs).2.2) with
          | true => simp [hne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hal_rest
          | false => exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)
        unfold isValidReprAlign at hva
        exact hcont a fieldSAs u (Bool.and_eq_true _ _ ▸ hva).1 hfsas
          (fun x acc st hst => hf1_spec x acc st hst)
          hfor_offs (fun p _ st hst => hf2_spec p st hst) hal_eq

private theorem checkTupleRepr_unpacked_align {T : Type} [Target T]
    {reprOpts : ReprOptions} {sizedFields : List (Offset × Ty)}
    {head : TupleHeadLayout} {unsizedField : Option Ty} {isUnit : Bool}
    (hnopack : ∀ p, reprOpts.alignModif ≠ some (.Pack p))
    (h : checkTupleRepr T reprOpts sizedFields head unsizedField isUnit = .ok ()) :
    ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
      fty.layout? T = some (.Sized fsz fal) →
      fal ≤ head.align ∧ fal.bytes ∣ off.bytes := by
  unfold checkTupleRepr at h
  cases hed : reprOpts.explicitDiscrType.isSome with
  | true => simp [hed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hed, Bool.false_eq_true, ↓reduceIte] at h
    cases htr : reprOpts.transparent with
    | true =>
      simp only [htr, ↓reduceIte] at h
      exact checkTupleTransparent_align h
    | false =>
      simp only [htr, Bool.false_eq_true, ↓reduceIte] at h
      cases halg : reprOpts.reprAlgo with
      | Rust =>
        simp only [halg] at h
        cases ham : reprOpts.alignModif with
        | none =>
          simp only [ham] at h
          obtain ⟨_, hca, _⟩ := except_bind_ok h
          exact checkTupleReasonablyAligned_spec hca
        | some m =>
          cases m with
          | Pack p => exact absurd ham (hnopack p)
          | Align a =>
            simp only [ham] at h
            cases hva : isValidReprAlign a with
            | false => simp [hva, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            | true =>
              simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, hca, _⟩ := except_bind_ok h
              exact checkTupleReasonablyAligned_spec hca
      | Simd =>
        simp only [halg] at h
        cases hus : unsizedField.isSome with
        | true => simp [hus, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | false =>
          simp only [hus, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, hca, _⟩ := except_bind_ok h
          exact checkTupleReasonablyAligned_spec hca
      | C =>
        simp only [halg] at h
        exact checkTupleReprC_align hnopack h

theorem AdtHasRepr.inv_struct {T : Type} [Target T] {prog : Program}
    {rFields : List ResolvedTy} {reprOpts : ReprOptions}
    {isUnsafeCell isPhantomPinned isUnit : Bool} {r : ResolvedTy} {c : Nat}
    (h : AdtHasRepr T prog (.struct rFields reprOpts isUnsafeCell isPhantomPinned isUnit) r c) :
    ∃ sizedFields head unsizedField,
      r.ty = .Tuple sizedFields head unsizedField ∧
      r.ty.Wf T prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.checkWf T prog = .ok () ∧
      (unsizedField = none →
        sizedFields.length = rFields.length ∧
        ∀ i (hi : i < rFields.length) (hs : i < sizedFields.length),
          (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) ∧
      (∀ uf, unsizedField = some uf →
        ∃ hlt : sizedFields.length < rFields.length,
          sizedFields.length + 1 = rFields.length ∧
          (∀ i (hi : i < sizedFields.length),
            sizedFields[i].2 = (rFields[i]'(by omega)).ty) ∧
          uf = (rFields[sizedFields.length]'hlt).ty) ∧
      ((∀ p, reprOpts.alignModif ≠ some (.Pack p)) →
        ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
          fty.layout? T = some (.Sized fsz fal) →
          fal ≤ head.align ∧ fal.bytes ∣ off.bytes) ∧
      r.pointee.inhabited = rFields.all (·.pointee.inhabited) ∧
      (isUnsafeCell = true → r.pointee.freeze = false ∧
        normalizeUnsafeCells r.pointee.unsafe_cells = allNormCellsForLayout r.pointee.layout) ∧
      (isUnsafeCell = false → r.pointee.freeze = rFields.all (·.pointee.freeze)) ∧
      (isUnsafeCell = false → unsizedField = none →
        ∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
          normalizeCells cells = normalizeCells (expectedTupleHeadCells sizedFields rFields)) ∧
      (isUnsafeCell = false → ∀ uf, unsizedField = some uf →
        ∃ (hlt : sizedFields.length < rFields.length), ∃ headCells tailCells,
          r.pointee.unsafe_cells = .Tuple headCells tailCells ∧
          normalizeCells headCells = normalizeCells (expectedTupleHeadCells sizedFields (rFields.take sizedFields.length)) ∧
          normalizeUnsafeCells tailCells = normalizeUnsafeCells (rFields[sizedFields.length]'hlt).pointee.unsafe_cells) ∧
      (isPhantomPinned = true → r.pointee.unpin = false) := by
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  cases hty : r.ty with
  | Tuple sizedFields head unsizedField =>
    rw [hty] at hk
    obtain ⟨_, hmatch, hrepr⟩ := except_bind_ok hk
    have hm := checkTupleFieldsMatch_spec hmatch
    dsimp only at hm
    obtain ⟨hlen, hfields, hnone, hsome⟩ := hm
    have hsp := splitStructFields_spec rFields
    have hpt := h.pointee_ok
    rw [hty] at hpt
    have hp := checkPointeeRepr_header hpt
    obtain ⟨hlay, hpwf, hinh, hucT, hucF, hpp⟩ := hp
    have htwf : (Ty.Tuple sizedFields head unsizedField).Wf T prog := by rw [← hty]; exact h.ty_wf
    refine ⟨sizedFields, head, unsizedField, rfl, htwf, hlay, hpwf, ?_, ?_, ?_,
      hinh, hucT, fun hf => (hucF hf).1, ?_, ?_, hpp⟩
    · intro hun
      have hsu := hnone hun
      have hsz := hsp.1 hsu
      have hlen' : sizedFields.length = rFields.length := by rw [hlen, hsz]
      refine ⟨hlen', fun i hi hs => ?_⟩
      have hs' : i < (splitStructFields rFields).1.length := by rw [← hlen]; exact hs
      have hfi := hfields i hs hs'
      have heq_f : (splitStructFields rFields).1[i]'hs' = rFields[i]'hi := by
        have hget := congrArg (fun xs => xs[i]?) hsz
        rw [List.getElem?_eq_getElem hs', List.getElem?_eq_getElem hi] at hget
        exact Option.some.inj hget
      rw [hfi, heq_f]
    · intro uf huf
      obtain ⟨sTail, hsu, huf_eq⟩ := hsome uf huf
      obtain ⟨hcat, _⟩ := hsp.2 sTail hsu
      have hcat_len : rFields.length = (splitStructFields rFields).1.length + 1 := by
        have := congrArg List.length hcat
        simpa using this
      have hlen' : sizedFields.length + 1 = rFields.length := by omega
      have hlt : sizedFields.length < rFields.length := by omega
      refine ⟨hlt, hlen', fun i hi => ?_, ?_⟩
      · have hs' : i < (splitStructFields rFields).1.length := by omega
        have hfi := hfields i hi hs'
        have heq_f : (splitStructFields rFields).1[i]'hs' = rFields[i]'(by omega) := by
          have hget := congrArg (fun xs => xs[i]?) hcat
          rw [List.getElem?_eq_getElem (by omega : i < rFields.length), List.getElem?_append_left hs',
            List.getElem?_eq_getElem hs'] at hget
          exact Option.some.inj hget.symm
        rw [hfi, heq_f]
      · have helem : sTail = rFields[sizedFields.length]'hlt := by
          have hget := congrArg (fun xs => xs[sizedFields.length]?) hcat
          rw [List.getElem?_eq_getElem hlt, List.getElem?_append_right (by omega)] at hget
          have hsub : sizedFields.length - (splitStructFields rFields).1.length = 0 := by omega
          rw [hsub] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          exact hget.symm
        rw [huf_eq, helem]
    · intro hnopack
      exact checkTupleRepr_unpacked_align hnopack hrepr
    · intro hf hun; subst hun
      have hsu := hnone rfl
      have hsz := hsp.1 hsu
      have huc := (hucF hf).2
      unfold splitStructFields at hsu hsz
      rw [hsu] at huc
      cases juc : r.pointee.unsafe_cells with
      | Sized cells =>
        rw [juc] at huc; dsimp only at huc
        rw [hsz] at huc
        exact ⟨cells, rfl, huc⟩
      | _ => rw [juc] at huc; exact False.elim huc
    · intro hf uf huf; subst huf
      obtain ⟨sTail, hsu, _⟩ := hsome uf rfl
      obtain ⟨hcat, htake⟩ := hsp.2 sTail hsu
      have hcat_len : rFields.length = (splitStructFields rFields).1.length + 1 := by
        have := congrArg List.length hcat
        simpa using this
      have hlt : sizedFields.length < rFields.length := by omega
      have huc := (hucF hf).2
      unfold splitStructFields at hsu
      rw [hsu] at huc
      cases juc : r.pointee.unsafe_cells with
      | Tuple headCells tailCells =>
        rw [juc] at huc; dsimp only at huc
        change normalizeCells headCells =
          normalizeCells (expectedTupleHeadCells sizedFields (splitStructFields rFields).1) ∧
          normalizeUnsafeCells tailCells = normalizeUnsafeCells sTail.pointee.unsafe_cells at huc
        refine ⟨hlt, headCells, tailCells, rfl, ?_, ?_⟩
        · rw [hlen, ← htake]; exact huc.1
        · have helem : sTail = rFields[sizedFields.length]'hlt := by
            have hget := congrArg (fun xs => xs[sizedFields.length]?) hcat
            rw [List.getElem?_eq_getElem hlt, List.getElem?_append_right (by omega)] at hget
            have hsub : sizedFields.length - (splitStructFields rFields).1.length = 0 := by omega
            rw [hsub] at hget
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            exact hget.symm
          rw [← helem]; exact huc.2
      | _ => rw [juc] at huc; exact False.elim huc
  | _ => simp [hty, throw, throwThe, MonadExceptOf.throw] at hk

theorem AdtHasRepr.inv_struct_field_align {T : Type} [Target T] {prog : Program}
    {rFields : List ResolvedTy} {reprOpts : ReprOptions}
    {isUnsafeCell isPhantomPinned isUnit : Bool} {r : ResolvedTy} {c : Nat}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {unsizedField : Option Ty}
    (h : AdtHasRepr T prog (.struct rFields reprOpts isUnsafeCell isPhantomPinned isUnit) r c)
    (hty : r.ty = .Tuple sizedFields head unsizedField)
    (hnopack : ∀ p, reprOpts.alignModif ≠ some (.Pack p)) :
    ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
      fty.layout? T = some (.Sized fsz fal) →
      fal ≤ head.align ∧ fal.bytes ∣ off.bytes := by
  obtain ⟨sf, hd, uf, hty', _, _, _, _, _, halign, _⟩ := AdtHasRepr.inv_struct h
  rw [hty] at hty'; cases hty'
  exact halign hnopack

private theorem size_eq_zero_of_bytes_toNat_eq_zero {s : Size} (h : s.bytes.toNat = 0) :
    s = Size.ZERO := by
  rcases s with ⟨n⟩
  change (Int.ofNat n).toNat = 0 at h
  simp only [Int.ofNat_eq_natCast, Int.toNat_natCast] at h
  subst h; rfl

private theorem forIn_list_state_all {α σ : Type} (xs : List α) (P : α → Prop)
    {s0 res : σ} {f : α → σ → Except String (ForInStep σ)}
    (h : forIn xs s0 f = .ok res)
    (hf : ∀ x ∈ xs, ∀ s st, f x s = .ok st → (∃ s', st = .yield s') ∧ P x) :
    ∀ x ∈ xs, P x := by
  induction xs generalizing s0 with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    intro x hx
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hhd : f hd s0 with
    | error e => simp [hhd] at h
    | ok st =>
      obtain ⟨⟨s1, rfl⟩, hp⟩ := hf hd (List.Mem.head _) s0 st hhd
      simp only [hhd] at h
      cases hx with
      | head => exact hp
      | tail _ htl => exact ih h (fun y hy => hf y (List.Mem.tail _ hy)) x htl

theorem AdtHasRepr.inv_union {T : Type} [Target T] {prog : Program}
    {rFields : List ResolvedTy} {reprOpts : ReprOptions} {isPhantomPinned : Bool}
    {r : ResolvedTy} {c : Nat}
    (h : AdtHasRepr T prog (.union rFields reprOpts isPhantomPinned) r c) :
    ∃ uFields chunks size align,
      r.ty = .Union uFields chunks size align ∧
      r.ty.Wf T prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.layout = .Sized size align ∧
      r.pointee.checkWf T prog = .ok () ∧
      uFields.length = rFields.length ∧
      (∀ i (hi : i < rFields.length) (hu : i < uFields.length),
        (uFields[i]'hu).1 = Size.ZERO ∧ (uFields[i]'hu).2 = (rFields[i]'hi).ty) ∧
      r.pointee.inhabited = true ∧
      r.pointee.freeze = rFields.all (·.pointee.freeze) ∧
      (∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
        normalizeCells cells = normalizeCells (expectedUnionCells rFields size)) ∧
      (isPhantomPinned = true → r.pointee.unpin = false) := by
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  cases hty : r.ty with
  | Union uFields chunks size align =>
    rw [hty] at hk
    unfold checkUnionRepr at hk
    cases hed : reprOpts.explicitDiscrType.isSome with
    | true => simp [hed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hk
    | false =>
      simp only [hed, Bool.false_eq_true, ↓reduceIte] at hk
      cases hlen : (uFields.length != rFields.length) with
      | true => simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hk
      | false =>
        have hlen_eq : uFields.length = rFields.length := by
          cases hbeq : (uFields.length == rFields.length)
          · simp [bne, hbeq] at hlen
          · exact Nat.eq_of_beq_eq_true hbeq
        simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨_, hfor, _⟩ := except_bind_ok hk
        have hall := forIn_list_state_all (uFields.zip rFields)
          (fun ((off, fty), sf) => off = Size.ZERO ∧ fty = sf.ty) hfor
          (fun ((off, fty), sf) _ s st hst => by
            dsimp only at hst
            cases hoff : (off.bytes.toNat != 0) with
            | true => simp [hoff, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hst
            | false =>
              simp only [hoff, Bool.false_eq_true, ↓reduceIte] at hst
              cases hty' : (fty != sf.ty) with
              | true => simp [hty', throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hst
              | false =>
                simp only [hty', Bool.false_eq_true, ↓reduceIte] at hst
                cases hsa : sizedLayoutOf? T fty with
                | none => simp [hsa, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
                | some sa =>
                  simp only [hsa] at hst
                  split at hst <;> (simp only [pure, Except.pure, Except.ok.injEq] at hst; subst hst)
                  · exact ⟨⟨_, rfl⟩, size_eq_zero_of_bytes_toNat_eq_zero (Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hoff)),
                      ty_eq_of_beq' (eq_of_bne_false _ _ hty')⟩
                  · exact ⟨⟨_, rfl⟩, size_eq_zero_of_bytes_toNat_eq_zero (Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hoff)),
                      ty_eq_of_beq' (eq_of_bne_false _ _ hty')⟩)
        have hpt := h.pointee_ok
        rw [hty] at hpt
        have hp := checkPointeeRepr_header hpt
        obtain ⟨hlay, hpwf, hinh, hfrz, huc, hpp⟩ := hp
        have htwf : (Ty.Union uFields chunks size align).Wf T prog := by rw [← hty]; exact h.ty_wf
        have hlay_eq : r.pointee.layout = .Sized size align := by
          simp only [Ty.layout?] at hlay
          exact Option.some.inj hlay.symm
        refine ⟨uFields, chunks, size, align, rfl, htwf, hlay, hlay_eq, hpwf, hlen_eq, ?_,
          hinh, hfrz, ?_, hpp⟩
        · intro i hi hu
          have hmem : (uFields[i], rFields[i]) ∈ uFields.zip rFields := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
          exact hall _ hmem
        · cases juc : r.pointee.unsafe_cells with
          | Sized cells =>
            rw [juc] at huc; dsimp only at huc
            exact ⟨cells, rfl, huc⟩
          | _ => rw [juc] at huc; exact False.elim huc
  | _ => simp [hty, throw, throwThe, MonadExceptOf.throw] at hk

private theorem isPow2Nat_max {a b : Nat} (ha : isPow2Nat a = true) (hb : isPow2Nat b = true) :
    isPow2Nat (max a b) = true := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left (by omega)]; exact ha

private theorem checkEnumRepr_vars_spec_aux
    {specVariants : List (Int × List ResolvedTy)} {variants : SpecMap Int Variant}
    {size : Size} {align : Align}
    {acc0 mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {f : (Int × List ResolvedTy) →
      List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout) →
      Except String (ForInStep (List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)))}
    (hfor : forIn specVariants acc0 f = .ok mapped)
    (hf : ∀ x acc st, f x acc = .ok st →
      ∃ var vSized vHead, variants.get x.1 = some var ∧
        var.ty = .Tuple vSized vHead none ∧
        checkTupleFieldsMatch x.2 vSized none = .ok () ∧
        vHead.«end» = size ∧ vHead.align = align ∧
        st = .yield (acc ++ [(x.1, x.2, var, vSized, vHead)])) :
    ∃ res, mapped = acc0 ++ res ∧ res.length = specVariants.length ∧
    (∀ i (hi : i < specVariants.length) (hm : i < res.length),
      let (d, rFs) := specVariants[i]
      let (d', rFs', var, vSized, vHead) := res[i]'hm
      d' = d ∧ rFs' = rFs ∧
      variants.get d = some var ∧
      var.ty = .Tuple vSized vHead none ∧
      vHead.«end» = size ∧ vHead.align = align ∧
      vSized.length = rFs.length ∧
      (∀ j (hj : j < rFs.length) (hs : j < vSized.length), (vSized[j]'hs).2 = (rFs[j]'hj).ty)) := by
  induction specVariants generalizing acc0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst mapped
    exact ⟨[], by simp, rfl, fun i hi => by simp at hi⟩
  | cons hd tl ih =>
    rcases hd with ⟨d, rFs⟩
    simp only [List.forIn_cons, bind, Except.bind] at hfor
    cases hhd : f (d, rFs) acc0 with
    | error e => simp [hhd] at hfor
    | ok st =>
      obtain ⟨var, vSized, vHead, hget, hvt, hmatch, hend, hal, rfl⟩ := hf (d, rFs) acc0 st hhd
      simp only [hhd] at hfor
      obtain ⟨res, hmap, hlen, hrest⟩ := ih hfor
      refine ⟨(d, rFs, var, vSized, vHead) :: res, by rw [hmap, List.append_assoc]; rfl, by simp [hlen],
        fun i hi hm => ?_⟩
      cases i with
      | zero =>
        have hm_spec := checkTupleFieldsMatch_spec hmatch
        dsimp only at hm_spec
        obtain ⟨hlen_f, hfs, hnone, _⟩ := hm_spec
        have hsz := (splitStructFields_spec rFs).1 (hnone rfl)
        have hsz_len : (splitStructFields rFs).1.length = rFs.length := congrArg List.length hsz
        refine ⟨rfl, rfl, hget, hvt, hend, hal, by rw [hlen_f, hsz], fun j hj hs => ?_⟩
        have hs' : j < (splitStructFields rFs).1.length := by omega
        have hfi := hfs j hs hs'
        have hget_f : (splitStructFields rFs).1[j]'hs' = rFs[j]'hj := by
          have h0 := congrArg (fun xs => xs[j]?) hsz
          rw [List.getElem?_eq_getElem hs', List.getElem?_eq_getElem hj] at h0
          exact Option.some.inj h0
        rw [hfi, hget_f]
      | succ j => exact hrest j (by simp at hi; omega) (by simp at hm; omega)

private theorem checkEnumRepr_vars_spec
    {specVariants : List (Int × List ResolvedTy)} {variants : SpecMap Int Variant}
    {size : Size} {align : Align}
    {mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {f : (Int × List ResolvedTy) →
      List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout) →
      Except String (ForInStep (List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)))}
    (hfor : forIn specVariants [] f = .ok mapped)
    (hf : ∀ x acc st, f x acc = .ok st →
      ∃ var vSized vHead, variants.get x.1 = some var ∧
        var.ty = .Tuple vSized vHead none ∧
        checkTupleFieldsMatch x.2 vSized none = .ok () ∧
        vHead.«end» = size ∧ vHead.align = align ∧
        st = .yield (acc ++ [(x.1, x.2, var, vSized, vHead)])) :
    mapped.length = specVariants.length ∧
    (∀ i (hi : i < specVariants.length) (hm : i < mapped.length),
      let (d, rFs) := specVariants[i]
      let (d', rFs', var, vSized, vHead) := mapped[i]'hm
      d' = d ∧ rFs' = rFs ∧
      variants.get d = some var ∧
      var.ty = .Tuple vSized vHead none ∧
      vHead.«end» = size ∧ vHead.align = align ∧
      vSized.length = rFs.length ∧
      (∀ j (hj : j < rFs.length) (hs : j < vSized.length), (vSized[j]'hs).2 = (rFs[j]'hj).ty)) := by
  obtain ⟨res, hmap, hlen, hspec⟩ := checkEnumRepr_vars_spec_aux hfor hf
  rw [List.nil_append] at hmap
  subst mapped
  exact ⟨hlen, hspec⟩

private theorem checkEnumRepr_reprPrim_align {T : Type} [Target T]
    {mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {tagTy : IntType} {tagSz : Nat} {tagAl : Align} {accAl0 maxEnd0 : Nat} {finalState : Nat × Nat}
    (hacc0 : isPow2Nat accAl0 = true)
    (hfor : forIn (m := Except String) mapped (accAl0, maxEnd0)
      (fun (disc, vFields, var, vSized, _) (accAl, maxEnd) => do
        let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
        let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
          else var.tagger.entries.isEmpty
        if !tagOk then
          throw s!"repr(prim) variant {disc} tagger mismatch"
        let mut fsas : List (Nat × Nat) := []
        for (_, fty) in vSized do
          let some sa := sizedLayoutOf? T fty
            | throw s!"expected sized variant field {repr fty}"
          fsas := fsas ++ [sa]
        let (expOffs, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
        for ((off, _), expOff) in vSized.zip expOffs do
          if off.bytes.toNat != expOff then
            throw s!"repr(prim) variant {disc} field offset {off.bytes} != expected {expOff}"
        pure (.yield (max accAl varAl, max maxEnd cursor))) = .ok finalState) :
    accAl0 ≤ finalState.1 ∧
    ∀ elem ∈ mapped,
      ∀ off fty fsz fal, (off, fty) ∈ elem.2.2.2.1 →
        fty.layout? T = some (.Sized fsz fal) →
        fal.bytesNat ≤ finalState.1 ∧ fal.bytesNat ∣ off.bytes.toNat := by
  induction mapped generalizing accAl0 maxEnd0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor
    exact ⟨Nat.le_refl _, fun elem hm => by cases hm⟩
  | cons hd tl ih =>
    rcases hd with ⟨disc, vFields, var, vSized, vHead⟩
    simp only [List.forIn_cons, bind, Except.bind] at hfor
    obtain ⟨st, hhd, htl⟩ := except_bind_ok hfor
    have hhd' : ((do
        let mut fsas : List (Nat × Nat) := []
        for (_, fty) in vSized do
          let some sa := sizedLayoutOf? T fty
            | throw s!"expected sized variant field {repr fty}"
          fsas := fsas ++ [sa]
        let (expOffs, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
        for ((off, _), expOff) in vSized.zip expOffs do
          if off.bytes.toNat != expOff then
            throw s!"repr(prim) variant {disc} field offset {off.bytes} != expected {expOff}"
        pure (ForInStep.yield (max accAl0 varAl, max maxEnd0 cursor))) : Except String _) = .ok st := by
      split at hhd
      · split at hhd
        · simp [throw, throwThe, MonadExceptOf.throw] at hhd
        · exact hhd
      · split at hhd
        · simp [throw, throwThe, MonadExceptOf.throw] at hhd
        · exact hhd
    focus
      obtain ⟨fsas, hfsas, hrest⟩ := except_bind_ok hhd'
      obtain ⟨mapped_sas, hm_eq, hm_len, hm_step⟩ := forIn_list_map_append vSized
        (fun (_, fty) => match sizedLayoutOf? T fty with
          | some sa => .ok sa
          | none => .error s!"expected sized variant field {repr fty}")
        [] fsas hfsas
        (fun (_, fty) acc st0 hst0 => by
          dsimp only at hst0
          cases hsa : sizedLayoutOf? T fty with
          | none => simp [hsa, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst0
          | some sa =>
            simp only [hsa, pure, Except.pure, Except.ok.injEq] at hst0
            refine ⟨sa, ?_, hst0.symm⟩
            dsimp only; rw [hsa])
      rw [List.nil_append] at hm_eq
      subst fsas
      have hpow_sas : ∀ p ∈ mapped_sas, isPow2Nat p.2 = true := by
        intro p hp
        rw [List.mem_iff_getElem] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        have hst := hm_step i (by omega) hi
        cases hsa : sizedLayoutOf? T (vSized[i]'(by omega)).2 with
        | none => simp [hsa] at hst
        | some sa =>
          simp only [hsa, Except.ok.injEq] at hst
          rw [← hst]
          obtain ⟨_, fal0, _, _, hal_eq'⟩ := sizedLayoutOf?_some_iff.mp hsa
          rw [hal_eq']; exact isPow2Nat_align fal0
      have htag_pow : isPow2Nat tagAl.bytes.toNat = true := by
        rw [align_bytesNat_eq]; exact isPow2Nat_align tagAl
      have hrc := reprCFields_spec tagSz tagAl.bytes.toNat mapped_sas htag_pow hpow_sas
      dsimp only at hrc
      obtain ⟨hlen_offs, _, hvar_pow, hfa_rc⟩ := hrc
      obtain ⟨_, hfor_offs, hfin⟩ := except_bind_ok hrest
      simp only [pure, Except.pure, Except.ok.injEq] at hfin
      subst hfin
      have hzip_eq := forIn_list_punit_all (vSized.zip (reprCFields none tagSz tagAl.bytes.toNat mapped_sas).1)
        (fun ((off, _), expOff) => off.bytes.toNat = expOff) hfor_offs
        (fun ((off, _), expOff) _ st0 hst0 => by
          dsimp only at hst0
          cases hne : (off.bytes.toNat != expOff) with
          | true => simp [hne, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst0
          | false =>
            simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hst0
            exact ⟨hst0.symm, Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)⟩)
      obtain ⟨hacc_le, htl_res⟩ := ih (isPow2Nat_max hacc0 hvar_pow) htl
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hacc_le, fun elem hmem => ?_⟩
      cases hmem with
      | head =>
        intro off fty fsz fal hm_off hlay
        dsimp only at hm_off
        rw [List.mem_iff_getElem] at hm_off
        obtain ⟨i, hi, heq_elem⟩ := hm_off
        have hst := hm_step i hi (by omega)
        dsimp only at hst
        have hsa_i : sizedLayoutOf? T (vSized[i]'hi).2 = some (fsz.bytesNat, fal.bytesNat) := by
          rw [heq_elem]; exact sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
        rw [hsa_i, Except.ok.injEq] at hst
        have hrc_i := hfa_rc i (by omega) (by omega)
        rw [← hst] at hrc_i
        have hoff_mem : (vSized[i], (reprCFields none tagSz tagAl.bytes.toNat mapped_sas).1[i]'(by omega)) ∈
            vSized.zip (reprCFields none tagSz tagAl.bytes.toNat mapped_sas).1 := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
        have hoff_eq := hzip_eq _ hoff_mem
        rw [heq_elem] at hoff_eq
        dsimp only at hoff_eq
        refine ⟨Nat.le_trans hrc_i.1 (Nat.le_trans (Nat.le_max_right _ _) hacc_le), ?_⟩
        rw [hoff_eq]; exact Nat.dvd_of_mod_eq_zero hrc_i.2
      | tail _ htl_mem => exact htl_res elem htl_mem

private theorem checkEnumRepr_reprC_align {T : Type} [Target T]
    {mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {pa0 mps0 : Nat} {vl0 : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × List Nat × Nat)}
    {res : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × List Nat × Nat) × Nat × Nat}
    (hpa0 : isPow2Nat pa0 = true)
    (hfor : forIn (m := Except String) mapped (vl0, pa0, mps0)
      (fun (disc, vFields, var, vSized, _) (varLayouts, payloadAlign, maxPayloadSize) => do
        let mut fsas : List (Nat × Nat) := []
        for (_, fty) in vSized do
          let some sa := sizedLayoutOf? T fty
            | throw s!"expected sized variant field {repr fty}"
          fsas := fsas ++ [sa]
        let (relOffs, cursor, varAl) := reprCFields none 0 1 fsas
        let varSz := alignUp cursor varAl
        pure (.yield (varLayouts ++ [(disc, vFields, var, vSized, relOffs, varAl)],
          max payloadAlign varAl, max maxPayloadSize varSz))) = .ok res) :
    pa0 ≤ res.2.1 ∧ isPow2Nat res.2.1 = true ∧
    (∃ extra, res.1 = vl0 ++ extra ∧ extra.length = mapped.length ∧
      ∀ i (hi : i < mapped.length) (he : i < extra.length),
        let (disc, _, _, vSized, _) := mapped[i]
        let (disc', _, _, vSized', relOffs, varAl) := extra[i]'he
        disc' = disc ∧ vSized' = vSized ∧ relOffs.length = vSized.length ∧
        isPow2Nat varAl = true ∧ varAl ≤ res.2.1 ∧
        ∀ j (hj : j < vSized.length) (hr : j < relOffs.length) fsz fal,
          (vSized[j]'hj).2.layout? T = some (.Sized fsz fal) →
          fal.bytesNat ≤ varAl ∧ (relOffs[j]'hr) % fal.bytesNat = 0) := by
  induction mapped generalizing vl0 pa0 mps0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor
    refine ⟨Nat.le_refl _, hpa0, [], by simp, rfl, fun i hi => by simp at hi⟩
  | cons hd tl ih =>
    rcases hd with ⟨disc, vFields, var, vSized, vHead⟩
    simp only [List.forIn_cons, bind, Except.bind] at hfor
    obtain ⟨st, hhd, htl⟩ := except_bind_ok hfor
    obtain ⟨fsas, hfsas, hfin⟩ := except_bind_ok hhd
    obtain ⟨mapped_sas, hm_eq, hm_len, hm_step⟩ := forIn_list_map_append vSized
      (fun (_, fty) => match sizedLayoutOf? T fty with
        | some sa => .ok sa
        | none => .error s!"expected sized variant field {repr fty}")
      [] fsas hfsas
      (fun (_, fty) acc st0 hst0 => by
        dsimp only at hst0
        cases hsa : sizedLayoutOf? T fty with
        | none => simp [hsa, throw, throwThe, MonadExceptOf.throw] at hst0
        | some sa =>
          simp only [hsa, pure, Except.pure, Except.ok.injEq] at hst0
          refine ⟨sa, ?_, hst0.symm⟩
          dsimp only; rw [hsa])
    rw [List.nil_append] at hm_eq
    subst fsas
    have hpow_sas : ∀ p ∈ mapped_sas, isPow2Nat p.2 = true := by
      intro p hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      have hst := hm_step i (by omega) hi
      cases hsa : sizedLayoutOf? T (vSized[i]'(by omega)).2 with
      | none => simp [hsa] at hst
      | some sa =>
        simp only [hsa, Except.ok.injEq] at hst
        rw [← hst]
        obtain ⟨_, fal0, _, _, hal_eq'⟩ := sizedLayoutOf?_some_iff.mp hsa
        rw [hal_eq']; exact isPow2Nat_align fal0
    have hrc := reprCFields_spec 0 1 mapped_sas isPow2Nat_one hpow_sas
    dsimp only at hrc
    obtain ⟨hlen_offs, _, hvar_pow, hfa_rc⟩ := hrc
    simp only [pure, Except.pure, Except.ok.injEq] at hfin
    subst hfin
    obtain ⟨hpa_le, hpow_res, extra, hres1, hex_len, hex_spec⟩ := ih (isPow2Nat_max hpa0 hvar_pow) htl
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hpa_le, hpow_res,
      (disc, vFields, var, vSized, (reprCFields none 0 1 mapped_sas).1, (reprCFields none 0 1 mapped_sas).2.2) :: extra,
      by rw [hres1, List.append_assoc]; rfl, by simp [hex_len], fun i hi he => ?_⟩
    cases i with
    | zero =>
      refine ⟨rfl, rfl, by rw [hlen_offs, hm_len], hvar_pow, Nat.le_trans (Nat.le_max_right _ _) hpa_le, ?_⟩
      intro j hj hr fsz fal hlay
      have hst := hm_step j hj (by omega)
      dsimp only at hst
      have hsa_j : sizedLayoutOf? T (vSized[j]'hj).2 = some (fsz.bytesNat, fal.bytesNat) :=
        sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
      rw [hsa_j, Except.ok.injEq] at hst
      have hrc_j := hfa_rc j (by omega) (by omega)
      rw [← hst] at hrc_j
      exact hrc_j
    | succ k =>
      exact hex_spec k (by simp at hi; omega) (by simp at he; omega)

private theorem checkEnumRepr_rust_none_finish {T : Type} [Target T]
    {mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {align : Align} {u : PUnit}
    {f : (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout) → PUnit →
      Except String (ForInStep PUnit)}
    (hfor : forIn mapped PUnit.unit f = .ok u)
    (hf : ∀ x ∈ mapped, ∀ st0, f x PUnit.unit = .ok st0 →
      st0 = .yield PUnit.unit ∧ checkTupleReasonablyAligned T x.2.2.2.1 align.bytes.toNat = .ok ()) :
    ∀ elem ∈ mapped,
      ∀ off fty fsz fal, (off, fty) ∈ elem.2.2.2.1 →
        fty.layout? T = some (.Sized fsz fal) →
        fal ≤ align ∧ fal.bytes ∣ off.bytes := by
  have hall := forIn_list_punit_all mapped
    (fun (_, _, _, vSized, _) => ∀ off fty fsz fal, (off, fty) ∈ vSized →
      fty.layout? T = some (.Sized fsz fal) → fal ≤ align ∧ fal.bytes ∣ off.bytes)
    hfor
    (fun x hx st0 hst0 => by
      obtain ⟨hst', hc⟩ := hf x hx st0 hst0
      exact ⟨hst', checkTupleReasonablyAligned_spec hc⟩)
  intro elem hm_el off fty fsz fal hm_off hlay
  exact hall elem hm_el off fty fsz fal hm_off hlay

private theorem checkEnumRepr_c_finish {T : Type} [Target T]
    {specVariants : List (Int × List ResolvedTy)}
    {mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {size : Size} {align : Align} {minAlign : Nat} {tagTy : IntType} {tagAl : Align}
    (hm_len : mapped.length = specVariants.length)
    (hm_spec : ∀ i (hi : i < specVariants.length) (hm : i < mapped.length),
      let (d, rFs) := specVariants[i]
      let (d', rFs', _, vSized, _) := mapped[i]'hm
      d' = d ∧ rFs' = rFs ∧ vSized.length = rFs.length)
    (hbody5 : (do
      let allFieldless := mapped.all fun (_, vf, _, _, _) => vf.isEmpty
      if allFieldless then
        for (disc, _, var, _, _) in mapped do
          if var.tagger.entries != [(Size.ZERO, (tagTy, disc))] then
            throw s!"fieldless repr(C) variant {disc} tagger mismatch"
        let expAl := max minAlign tagAl.bytes.toNat
        let expSz := alignUp tagTy.size.bytes.toNat expAl
        if align.bytes.toNat != expAl || size.bytes.toNat != expSz then
          throw s!"fieldless repr(C) enum (sz={size.bytes.toNat}, al={align.bytes.toNat}) != expected (sz={expSz}, al={expAl})"
      else
        let mut varLayouts : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × List Nat × Nat) := []
        let mut payloadAlign := 1
        let mut maxPayloadSize := 0
        for (disc, vFields, var, vSized, _) in mapped do
          let mut fsas : List (Nat × Nat) := []
          for (_, fty) in vSized do
            let some sa := sizedLayoutOf? T fty
              | throw s!"expected sized variant field {repr fty}"
            fsas := fsas ++ [sa]
          let (relOffs, cursor, varAl) := reprCFields none 0 1 fsas
          let varSz := alignUp cursor varAl
          payloadAlign := max payloadAlign varAl
          maxPayloadSize := max maxPayloadSize varSz
          varLayouts := varLayouts ++ [(disc, vFields, var, vSized, relOffs, varAl)]
        let payloadOff := alignUp tagTy.size.bytes.toNat payloadAlign
        let expAl := max minAlign (max tagAl.bytes.toNat payloadAlign)
        let expSz := alignUp (payloadOff + maxPayloadSize) expAl
        for (disc, vFields, var, vSized, relOffs, _) in varLayouts do
          let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
          let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
            else var.tagger.entries.isEmpty
          if !tagOk then
            throw s!"repr(C) variant {disc} tagger mismatch"
          for ((off, _), relOff) in vSized.zip relOffs do
            if off.bytes.toNat != payloadOff + relOff then
              throw s!"repr(C) variant {disc} field offset {off.bytes} != expected {payloadOff + relOff}"
        if align.bytes.toNat != expAl || size.bytes.toNat != expSz then
          throw s!"repr(C) enum (sz={size.bytes.toNat}, al={align.bytes.toNat}) != expected (sz={expSz}, al={expAl})" : Except String Unit) = .ok ()) :
    ∀ elem ∈ mapped,
      ∀ off fty fsz fal, (off, fty) ∈ elem.2.2.2.1 →
        fty.layout? T = some (.Sized fsz fal) →
        fal ≤ align ∧ fal.bytes ∣ off.bytes := by
  dsimp only at hbody5
  cases hafl : mapped.all (fun (_, vf, _, _, _) => vf.isEmpty) with
  | true =>
    simp only [hafl, ↓reduceIte] at hbody5
    have hall_emp := List.all_eq_true.mp hafl
    intro elem hm_el off fty fsz fal hm_off hlay
    rw [List.mem_iff_getElem] at hm_el
    obtain ⟨i, hi, rfl⟩ := hm_el
    have h0 := hm_spec i (by omega) hi
    dsimp only at h0
    have hemp_i := hall_emp _ (List.getElem_mem hi)
    dsimp only at hemp_i
    have hlen0 : (mapped[i]'hi).2.2.2.1.length = 0 := by
      rw [h0.2.2, ← h0.2.1, List.isEmpty_iff.mp hemp_i]; rfl
    rw [List.mem_iff_getElem] at hm_off
    obtain ⟨j, hj, _⟩ := hm_off
    omega
  | false =>
    simp only [hafl, Bool.false_eq_true, ↓reduceIte] at hbody5
    obtain ⟨res, hfor_c, hrest_c⟩ := except_bind_ok hbody5
    obtain ⟨_, hfor_check, hchk_sz⟩ := except_bind_ok hrest_c
    have hal_eq : align.bytes.toNat = max minAlign (max tagAl.bytes.toNat res.2.1) := by
      cases hne : (align.bytes.toNat != max minAlign (max tagAl.bytes.toNat res.2.1) ||
          size.bytes.toNat != alignUp (alignUp tagTy.size.bytes.toNat res.2.1 + res.2.2)
            (max minAlign (max tagAl.bytes.toNat res.2.1))) with
      | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hchk_sz
      | false => exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ (Bool.or_eq_false_iff.mp hne).1)
    have hc := checkEnumRepr_reprC_align isPow2Nat_one hfor_c
    obtain ⟨hpa_ge, hpa_pow, extra, hres1, hex_len, hex_spec⟩ := hc
    rw [List.nil_append] at hres1
    rw [hres1] at hfor_check
    have hcheck_all := forIn_list_punit_all extra
      (fun (_, _, _, vSized, relOffs, _) =>
        ∀ j (hj : j < vSized.length) (hr : j < relOffs.length),
          (vSized[j]'hj).1.bytes.toNat = alignUp tagTy.size.bytes.toNat res.2.1 + relOffs[j]'hr)
      hfor_check
      (fun (disc, vFields, var, vSized, relOffs, varAl) _ st0 hst0 => by
        dsimp only at hst0
        have hst0' : ((do
            for ((off, _), relOff) in vSized.zip relOffs do
              if off.bytes.toNat != alignUp tagTy.size.bytes.toNat res.2.1 + relOff then
                throw s!"repr(C) variant {disc} field offset {off.bytes} != expected {alignUp tagTy.size.bytes.toNat res.2.1 + relOff}"
            pure (ForInStep.yield PUnit.unit)) : Except String _) = .ok st0 := by
          split at hst0
          · split at hst0
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hst0
            · exact hst0
          · split at hst0
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hst0
            · exact hst0
        focus
          obtain ⟨_, hfor_rel, hright⟩ := except_bind_ok hst0'
          have hrel_all := forIn_list_punit_all (vSized.zip relOffs)
            (fun ((off, _), relOff) => off.bytes.toNat = alignUp tagTy.size.bytes.toNat res.2.1 + relOff)
            hfor_rel
            (fun ((off, _), relOff) _ st1 hst1 => by
              dsimp only at hst1
              cases hne : (off.bytes.toNat != alignUp tagTy.size.bytes.toNat res.2.1 + relOff) with
              | true => simp [hne, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst1
              | false =>
                simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hst1
                exact ⟨hst1.symm, Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)⟩)
          simp only [pure, Except.pure, Except.ok.injEq] at hright
          refine ⟨hright.symm, fun j hj hr => ?_⟩
          have hmem_z : (vSized[j], relOffs[j]) ∈ vSized.zip relOffs := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [List.length_zip]; omega, by simp⟩
          exact hrel_all _ hmem_z)
    intro elem hm_el off fty fsz fal hm_off hlay
    rw [List.mem_iff_getElem] at hm_el
    obtain ⟨i, hi, rfl⟩ := hm_el
    have hex_i := hex_spec i hi (by omega)
    rcases hm_i : mapped[i] with ⟨d_i, rFs_i, var_i, vSized_i, vHead_i⟩
    rcases hex_eq : extra[i]'(by omega) with ⟨d', rFs', var', vSized', relOffs', varAl'⟩
    rw [hm_i, hex_eq] at hex_i
    obtain ⟨_, hv_eq, hrel_len, _, hvar_le, hrel_spec⟩ := hex_i
    rw [hm_i] at hm_off
    dsimp only at hm_off
    rw [List.mem_iff_getElem] at hm_off
    obtain ⟨j, hj, heq_oj⟩ := hm_off
    have hlay_j : (vSized_i[j]'hj).2.layout? T = some (.Sized fsz fal) := by
      rw [heq_oj]; exact hlay
    have hrel_j := hrel_spec j hj (by omega) fsz fal hlay_j
    have hchk_i := hcheck_all (extra[i]'(by omega)) (List.getElem_mem (by omega))
    rw [hex_eq] at hchk_i
    dsimp only at hchk_i
    have hj' : j < vSized'.length := by rw [hv_eq]; exact hj
    have hoff_j := hchk_i j hj' (by omega)
    have heq_o1 : (vSized'[j]'hj').1 = off := by
      have h0 := congrArg (fun xs => xs[j]?) hv_eq
      rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj, heq_oj] at h0
      exact congrArg Prod.fst (Option.some.inj h0)
    rw [heq_o1] at hoff_j
    have hle_res : fal.bytesNat ≤ res.2.1 := Nat.le_trans hrel_j.1 hvar_le
    have hle_al : fal.bytesNat ≤ align.bytesNat := by
      rw [align_bytesNat_eq] at hal_eq
      rw [hal_eq]
      exact Nat.le_trans hle_res (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hdvd_pa : fal.bytesNat ∣ alignUp tagTy.size.bytes.toNat res.2.1 := by
      have hd1 := align_dvd_of_pow2_le hpa_pow hle_res
      have hd2 := Nat.dvd_of_mod_eq_zero (alignUp_mod_zero tagTy.size.bytes.toNat res.2.1 (isPow2Nat_pos hpa_pow))
      exact Nat.dvd_trans hd1 hd2
    have hdvd_rel : fal.bytesNat ∣ relOffs'[j]'(by omega) := Nat.dvd_trans (Nat.dvd_refl _) (Nat.dvd_of_mod_eq_zero hrel_j.2)
    have hdvd_off : fal.bytesNat ∣ off.bytes.toNat := by
      rw [hoff_j]; exact Nat.dvd_add hdvd_pa hdvd_rel
    exact ⟨align_le_iff_bytesNat_le.mpr hle_al, align_bytes_dvd_iff.mpr (Nat.mod_eq_zero_of_dvd hdvd_off)⟩

private theorem checkEnumRepr_strip_single_disc_guard
    {discTy : IntType} {expDisc? : Option IntType}
    {k : Except String Unit}
    (h : (do
      if let some expDisc := expDisc? then
        if discTy != expDisc then
          throw s!"enum discriminant type {repr discTy} != expected {repr expDisc}"
      k) = .ok ()) :
    k = .ok () := by
  cases hed : expDisc? with
  | none => rw [hed] at h; exact h
  | some ed =>
    rw [hed] at h; dsimp only at h
    cases hd : (discTy != ed) with
    | true => simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false => simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; exact h

private theorem checkEnumRepr_strip_explicit_disc_guard
    {discTy : IntType} {explicit? : Option IntType}
    {k : Except String Unit}
    (h : (do
      if let some expDisc := explicit? then
        if discTy != expDisc then
          throw s!"enum discriminant type {repr discTy} != explicit {repr expDisc}"
      k) = .ok ()) :
    k = .ok () := by
  cases hed : explicit? with
  | none => rw [hed] at h; exact h
  | some ed =>
    rw [hed] at h; dsimp only at h
    cases hd : (discTy != ed) with
    | true => simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false => simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; exact h

private theorem checkEnumRepr_c_none_tag {cEnumMinBytes : Nat}
    {mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {k : IntType → Except String Unit}
    (h : (do
      let discs : List Int := mapped.map Prod.fst
      let expC ← cEnumTagTy? cEnumMinBytes discs
      let tagSrc? := mapped.find? fun (x : Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout) =>
        x.2.1.all (fun sf => tyLayoutInhabited sf.ty) || !x.2.2.1.tagger.entries.isEmpty
      let tagTy ← match tagSrc? with
        | some (_, _, firstVar, _, _) =>
          match firstVar.tagger.entries with
          | [(off, (actualTag, _))] =>
            if off != Size.ZERO || actualTag.size != expC.size || !discs.all actualTag.canRepresent then
              throw s!"repr(C) tag type {repr actualTag} incompatible with expected C enum size {expC.size.bytes} for discriminants {discs}"
            pure actualTag
          | _ => throw "repr(C) variant missing single tagger entry at offset 0"
        | none => pure expC
      k tagTy : Except String Unit) = .ok ()) :
    ∃ tagTy, k tagTy = .ok () := by
  dsimp only at h
  obtain ⟨expC, _, h1⟩ := except_bind_ok h
  cases hfind : mapped.find? (fun (x : Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout) =>
      x.2.1.all (fun sf => tyLayoutInhabited sf.ty) || !x.2.2.1.tagger.entries.isEmpty) with
  | none =>
    rw [hfind] at h1
    obtain ⟨t, ht, hk⟩ := except_bind_ok h1
    simp only [pure, Except.pure, Except.ok.injEq] at ht
    subst t; exact ⟨expC, hk⟩
  | some p =>
    rcases p with ⟨_, _, firstVar, _, _⟩
    rw [hfind] at h1
    cases hent : firstVar.tagger.entries with
    | nil => simp [hent, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
    | cons e0 rest =>
      cases rest with
      | cons _ _ => simp [hent, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      | nil =>
        rcases e0 with ⟨off, ⟨actualTag, _⟩⟩
        dsimp only at h1
        rw [hent] at h1
        dsimp only at h1
        cases hchk : (off != Size.ZERO || actualTag.size != expC.size || !(mapped.map Prod.fst).all actualTag.canRepresent) with
        | true => rw [hchk] at h1; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
        | false =>
          rw [hchk] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨t, ht, hk⟩ := except_bind_ok h1
          simp only [pure, Except.pure, Except.ok.injEq] at ht
          subst t; exact ⟨actualTag, hk⟩

private theorem checkEnumRepr_non_trans_align {T : Type} [Target T]
    {specVariants : List (Int × List ResolvedTy)}
    {mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)}
    {reprOpts : ReprOptions} {discTy : IntType}
    {size : Size} {align : Align} {cEnumMinBytes minAlign : Nat}
    {inhabCond : Bool} {restRustNone : Except String Unit}
    (hmin_pow : isPow2Nat minAlign = true)
    (hm_len : mapped.length = specVariants.length)
    (hm_spec : ∀ i (hi : i < specVariants.length) (hm : i < mapped.length),
      let (d, rFs) := specVariants[i]
      let (d', rFs', _var, vSized, _vHead) := mapped[i]'hm
      d' = d ∧ rFs' = rFs ∧
      vSized.length = rFs.length ∧
      (∀ j (hj : j < rFs.length) (hs : j < vSized.length), (vSized[j]'hs).2 = (rFs[j]'hj).ty))
    (hbody : (do
      let sz := size.bytes.toNat
      let al := align.bytes.toNat
      if mapped.isEmpty && minAlign > 1 then
        throw s!"zero-variant enum cannot have repr(align({minAlign}))"
      else if inhabCond then
        if sz != 0 || al != 1 then
          throw s!"uninhabited all-1-ZST repr(Rust) enum must have size=0, align=1 (got size={sz}, align={al})"
      else if al < minAlign then
        throw s!"enum align {al} < repr(align({minAlign}))"
      if let some expDisc := reprOpts.explicitDiscrType then
        if discTy != expDisc then
          throw s!"enum discriminant type {repr discTy} != explicit {repr expDisc}"
      match reprOpts.reprAlgo with
      | .Simd => throw "out-of-scope: simd: repr(simd) is not supported on enums"
      | .Rust =>
        match reprOpts.explicitDiscrType with
        | none =>
          for (_, _, _, vSized, _) in mapped do
            checkTupleReasonablyAligned T vSized al
          restRustNone
        | some tagTy =>
          if mapped.isEmpty then
            throw "zero-variant enum cannot have a primitive representation"
          else
            let some tagAl := tagTy.align? T
              | throw s!"invalid explicit discriminant alignment for {repr tagTy}"
            let tagSz := tagTy.size.bytes.toNat
            let mut accAl := max minAlign tagAl.bytes.toNat
            let mut maxEnd := tagSz
            for (disc, vFields, var, vSized, _) in mapped do
              let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
              let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
                else var.tagger.entries.isEmpty
              if !tagOk then
                throw s!"repr(prim) variant {disc} tagger mismatch"
              let mut fsas : List (Nat × Nat) := []
              for (_, fty) in vSized do
                let some sa := sizedLayoutOf? T fty
                  | throw s!"expected sized variant field {repr fty}"
                fsas := fsas ++ [sa]
              let (expOffs, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
              for ((off, _), expOff) in vSized.zip expOffs do
                if off.bytes.toNat != expOff then
                  throw s!"repr(prim) variant {disc} field offset {off.bytes} != expected {expOff}"
              accAl := max accAl varAl
              maxEnd := max maxEnd cursor
            let expSz := alignUp maxEnd accAl
            if al != accAl || sz != expSz then
              throw s!"repr(prim) enum (sz={sz}, al={al}) != expected (sz={expSz}, al={accAl})"
      | .C =>
        if mapped.isEmpty then
          throw "zero-variant enum cannot have repr(C)"
        else
          let discs := mapped.map (·.1)
          let tagTy ← match reprOpts.explicitDiscrType with
            | some expTag => pure expTag
            | none =>
              let expC ← cEnumTagTy? cEnumMinBytes discs
              let tagSrc? := mapped.find? fun (_, vf, var, _, _) =>
                vf.all (fun sf => tyLayoutInhabited sf.ty) || !var.tagger.entries.isEmpty
              match tagSrc? with
              | some (_, _, firstVar, _, _) =>
                match firstVar.tagger.entries with
                | [(off, (actualTag, _))] =>
                  if off != Size.ZERO || actualTag.size != expC.size || !discs.all actualTag.canRepresent then
                    throw s!"repr(C) tag type {repr actualTag} incompatible with expected C enum size {expC.size.bytes} for discriminants {discs}"
                  pure actualTag
                | _ => throw "repr(C) variant missing single tagger entry at offset 0"
              | none => pure expC
          let some tagAl := tagTy.align? T
            | throw s!"invalid repr(C) tag alignment for {repr tagTy}"
          let tagSz := tagTy.size.bytes.toNat
          let allFieldless := mapped.all fun (_, vf, _, _, _) => vf.isEmpty
          if allFieldless then
            for (disc, _, var, _, _) in mapped do
              if var.tagger.entries != [(Size.ZERO, (tagTy, disc))] then
                throw s!"fieldless repr(C) variant {disc} tagger mismatch"
            let expAl := max minAlign tagAl.bytes.toNat
            let expSz := alignUp tagSz expAl
            if al != expAl || sz != expSz then
              throw s!"fieldless repr(C) enum (sz={sz}, al={al}) != expected (sz={expSz}, al={expAl})"
          else
            let mut varLayouts : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × List Nat × Nat) := []
            let mut payloadAlign := 1
            let mut maxPayloadSize := 0
            for (disc, vFields, var, vSized, _) in mapped do
              let mut fsas : List (Nat × Nat) := []
              for (_, fty) in vSized do
                let some sa := sizedLayoutOf? T fty
                  | throw s!"expected sized variant field {repr fty}"
                fsas := fsas ++ [sa]
              let (relOffs, cursor, varAl) := reprCFields none 0 1 fsas
              let varSz := alignUp cursor varAl
              payloadAlign := max payloadAlign varAl
              maxPayloadSize := max maxPayloadSize varSz
              varLayouts := varLayouts ++ [(disc, vFields, var, vSized, relOffs, varAl)]
            let payloadOff := alignUp tagSz payloadAlign
            let expAl := max minAlign (max tagAl.bytes.toNat payloadAlign)
            let expSz := alignUp (payloadOff + maxPayloadSize) expAl
            for (disc, vFields, var, vSized, relOffs, _) in varLayouts do
              let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
              let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
                else var.tagger.entries.isEmpty
              if !tagOk then
                throw s!"repr(C) variant {disc} tagger mismatch"
              for ((off, _), relOff) in vSized.zip relOffs do
                if off.bytes.toNat != payloadOff + relOff then
                  throw s!"repr(C) variant {disc} field offset {off.bytes} != expected {payloadOff + relOff}"
            if al != expAl || sz != expSz then
              throw s!"repr(C) enum (sz={sz}, al={al}) != expected (sz={expSz}, al={expAl})" : Except String Unit) = .ok ()) :
    ∀ elem ∈ mapped,
      ∀ off fty fsz fal, (off, fty) ∈ elem.2.2.2.1 →
        fty.layout? T = some (.Sized fsz fal) →
        fal ≤ align ∧ fal.bytes ∣ off.bytes := by
  dsimp only at hbody
  have hbody' : (do
      if let some expDisc := reprOpts.explicitDiscrType then
        if discTy != expDisc then
          throw s!"enum discriminant type {repr discTy} != explicit {repr expDisc}"
      match reprOpts.reprAlgo with
      | .Simd => throw "out-of-scope: simd: repr(simd) is not supported on enums"
      | .Rust =>
        match reprOpts.explicitDiscrType with
        | none =>
          for (_, _, _, vSized, _) in mapped do
            checkTupleReasonablyAligned T vSized align.bytes.toNat
          restRustNone
        | some tagTy =>
          if mapped.isEmpty then
            throw "zero-variant enum cannot have a primitive representation"
          else
            let some tagAl := tagTy.align? T
              | throw s!"invalid explicit discriminant alignment for {repr tagTy}"
            let tagSz := tagTy.size.bytes.toNat
            let mut accAl := max minAlign tagAl.bytes.toNat
            let mut maxEnd := tagSz
            for (disc, vFields, var, vSized, _) in mapped do
              let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
              let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
                else var.tagger.entries.isEmpty
              if !tagOk then
                throw s!"repr(prim) variant {disc} tagger mismatch"
              let mut fsas : List (Nat × Nat) := []
              for (_, fty) in vSized do
                let some sa := sizedLayoutOf? T fty
                  | throw s!"expected sized variant field {repr fty}"
                fsas := fsas ++ [sa]
              let (expOffs, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
              for ((off, _), expOff) in vSized.zip expOffs do
                if off.bytes.toNat != expOff then
                  throw s!"repr(prim) variant {disc} field offset {off.bytes} != expected {expOff}"
              accAl := max accAl varAl
              maxEnd := max maxEnd cursor
            let expSz := alignUp maxEnd accAl
            if align.bytes.toNat != accAl || size.bytes.toNat != expSz then
              throw s!"repr(prim) enum (sz={size.bytes.toNat}, al={align.bytes.toNat}) != expected (sz={expSz}, al={accAl})"
      | .C =>
        if mapped.isEmpty then
          throw "zero-variant enum cannot have repr(C)"
        else
          let discs := mapped.map (·.1)
          let tagTy ← match reprOpts.explicitDiscrType with
            | some expTag => pure expTag
            | none =>
              let expC ← cEnumTagTy? cEnumMinBytes discs
              let tagSrc? := mapped.find? fun (_, vf, var, _, _) =>
                vf.all (fun sf => tyLayoutInhabited sf.ty) || !var.tagger.entries.isEmpty
              match tagSrc? with
              | some (_, _, firstVar, _, _) =>
                match firstVar.tagger.entries with
                | [(off, (actualTag, _))] =>
                  if off != Size.ZERO || actualTag.size != expC.size || !discs.all actualTag.canRepresent then
                    throw s!"repr(C) tag type {repr actualTag} incompatible with expected C enum size {expC.size.bytes} for discriminants {discs}"
                  pure actualTag
                | _ => throw "repr(C) variant missing single tagger entry at offset 0"
              | none => pure expC
          let some tagAl := tagTy.align? T
            | throw s!"invalid repr(C) tag alignment for {repr tagTy}"
          let tagSz := tagTy.size.bytes.toNat
          let allFieldless := mapped.all fun (_, vf, _, _, _) => vf.isEmpty
          if allFieldless then
            for (disc, _, var, _, _) in mapped do
              if var.tagger.entries != [(Size.ZERO, (tagTy, disc))] then
                throw s!"fieldless repr(C) variant {disc} tagger mismatch"
            let expAl := max minAlign tagAl.bytes.toNat
            let expSz := alignUp tagSz expAl
            if align.bytes.toNat != expAl || size.bytes.toNat != expSz then
              throw s!"fieldless repr(C) enum (sz={size.bytes.toNat}, al={align.bytes.toNat}) != expected (sz={expSz}, al={expAl})"
          else
            let mut varLayouts : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × List Nat × Nat) := []
            let mut payloadAlign := 1
            let mut maxPayloadSize := 0
            for (disc, vFields, var, vSized, _) in mapped do
              let mut fsas : List (Nat × Nat) := []
              for (_, fty) in vSized do
                let some sa := sizedLayoutOf? T fty
                  | throw s!"expected sized variant field {repr fty}"
                fsas := fsas ++ [sa]
              let (relOffs, cursor, varAl) := reprCFields none 0 1 fsas
              let varSz := alignUp cursor varAl
              payloadAlign := max payloadAlign varAl
              maxPayloadSize := max maxPayloadSize varSz
              varLayouts := varLayouts ++ [(disc, vFields, var, vSized, relOffs, varAl)]
            let payloadOff := alignUp tagSz payloadAlign
            let expAl := max minAlign (max tagAl.bytes.toNat payloadAlign)
            let expSz := alignUp (payloadOff + maxPayloadSize) expAl
            for (disc, vFields, var, vSized, relOffs, _) in varLayouts do
              let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
              let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
                else var.tagger.entries.isEmpty
              if !tagOk then
                throw s!"repr(C) variant {disc} tagger mismatch"
              for ((off, _), relOff) in vSized.zip relOffs do
                if off.bytes.toNat != payloadOff + relOff then
                  throw s!"repr(C) variant {disc} field offset {off.bytes} != expected {payloadOff + relOff}"
            if align.bytes.toNat != expAl || size.bytes.toNat != expSz then
              throw s!"repr(C) enum (sz={size.bytes.toNat}, al={align.bytes.toNat}) != expected (sz={expSz}, al={expAl})" : Except String Unit) = .ok () := by
    cases h1 : (mapped.isEmpty && decide (minAlign > 1)) with
    | true => simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hbody
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbody
      cases h2 : inhabCond with
      | true =>
        simp only [h2, ↓reduceIte] at hbody
        cases h3 : (size.bytes.toNat != 0 || align.bytes.toNat != 1) with
        | true => simp [h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hbody
        | false => simp only [h3, Bool.false_eq_true, ↓reduceIte] at hbody; exact hbody
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hbody
        cases hlt : decide (align.bytes.toNat < minAlign) with
        | true =>
          have hlt' := of_decide_eq_true hlt
          simp [hlt', throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hbody
        | false =>
          have hle' := of_decide_eq_false hlt
          simp only [hle', ↓reduceIte] at hbody
          exact hbody
  have hbody4 := checkEnumRepr_strip_explicit_disc_guard hbody'
  cases halg : reprOpts.reprAlgo with
  | Simd => rw [halg] at hbody4; simp [throw, throwThe, MonadExceptOf.throw] at hbody4
  | Rust =>
    rw [halg] at hbody4
    cases hed2 : reprOpts.explicitDiscrType with
    | none =>
      rw [hed2] at hbody4
      obtain ⟨u, hfor_ra, _⟩ := except_bind_ok hbody4
      exact checkEnumRepr_rust_none_finish hfor_ra (fun x _ st0 hst0 => by
        cases hc : checkTupleReasonablyAligned T x.2.2.2.1 align.bytes.toNat with
        | error _ => simp [hc, Functor.map, Except.map] at hst0
        | ok u =>
          cases u
          simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hst0
          exact ⟨hst0.symm, rfl⟩)
    | some ed2 =>
      rw [hed2] at hbody4
      cases hemp : mapped.isEmpty with
      | true => simp [hemp, throw, throwThe, MonadExceptOf.throw] at hbody4
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hbody4
        cases hta : ed2.align? T with
        | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at hbody4
        | some tagAl =>
          rw [hta] at hbody4
          obtain ⟨finalState, hfor_p, hchk⟩ := except_bind_ok hbody4
          have hal_eq : align.bytes.toNat = finalState.1 := by
            cases hne : (align.bytes.toNat != finalState.1 || size.bytes.toNat != alignUp finalState.2 finalState.1) with
            | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hchk
            | false => exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ (Bool.or_eq_false_iff.mp hne).1)
          have hmin_max : isPow2Nat (max minAlign tagAl.bytes.toNat) = true :=
            isPow2Nat_max hmin_pow (isPow2Nat_align tagAl)
          have hpa := checkEnumRepr_reprPrim_align hmin_max hfor_p
          intro elem hm_el off fty fsz fal hm_off hlay
          obtain ⟨hle, hdvd⟩ := hpa.2 elem hm_el off fty fsz fal hm_off hlay
          rw [← hal_eq, align_bytesNat_eq] at hle
          exact ⟨align_le_iff_bytesNat_le.mpr hle, align_bytes_dvd_iff.mpr (Nat.mod_eq_zero_of_dvd hdvd)⟩
  | C =>
    rw [halg] at hbody4
    cases hemp : mapped.isEmpty with
    | true => simp [hemp, throw, throwThe, MonadExceptOf.throw] at hbody4
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hbody4
      cases hedc : reprOpts.explicitDiscrType with
      | some expTag =>
        rw [hedc] at hbody4
        obtain ⟨tagTy, _, hbody5⟩ := except_bind_ok hbody4
        cases hta : tagTy.align? T with
        | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at hbody5
        | some tagAl =>
          rw [hta] at hbody5
          exact checkEnumRepr_c_finish hm_len
            (fun i hi hm => by have h0 := hm_spec i hi hm; exact ⟨h0.1, h0.2.1, h0.2.2.1⟩) hbody5
      | none =>
        rw [hedc] at hbody4
        obtain ⟨tagTy, hbody5⟩ := checkEnumRepr_c_none_tag hbody4
        cases hta : tagTy.align? T with
        | none => simp [hta, throw, throwThe, MonadExceptOf.throw] at hbody5
        | some tagAl =>
          rw [hta] at hbody5
          exact checkEnumRepr_c_finish hm_len
            (fun i hi hm => by have h0 := hm_spec i hi hm; exact ⟨h0.1, h0.2.1, h0.2.2.1⟩) hbody5

private theorem checkEnumRepr_strip_inhab_guard {c : Bool} {k : Except String Unit}
    (h : (if (!c) = true then do throw "enum discriminator can reach an uninhabited variant"; k else k) = .ok ()) :
    k = .ok () := by
  cases c with
  | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true => exact h

private theorem checkEnumRepr_align {T : Type} [Target T]
    {specVariants : List (Int × List ResolvedTy)}
    {reprOpts : ReprOptions} {variants : SpecMap Int Variant} {discTy : IntType}
    {discriminator : Discriminator}
    {size : Size} {align : Align} {cEnumMinBytes : Nat} {expDisc? : Option IntType}
    (h : checkEnumRepr T specVariants reprOpts variants discTy discriminator size align cEnumMinBytes expDisc? = .ok ()) :
    ∃ mapped : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout),
      mapped.length = specVariants.length ∧
      (∀ i (hi : i < specVariants.length) (hm : i < mapped.length),
        let (d, rFs) := specVariants[i]
        let (d', rFs', var, vSized, vHead) := mapped[i]'hm
        d' = d ∧ rFs' = rFs ∧
        variants.get d = some var ∧
        var.ty = .Tuple vSized vHead none ∧
        vHead.«end» = size ∧ vHead.align = align ∧
        vSized.length = rFs.length ∧
        (∀ j (hj : j < rFs.length) (hs : j < vSized.length), (vSized[j]'hs).2 = (rFs[j]'hj).ty)) ∧
      (∀ elem ∈ mapped,
        ∀ off fty fsz fal, (off, fty) ∈ elem.2.2.2.1 →
          fty.layout? T = some (.Sized fsz fal) →
          fal ≤ align ∧ fal.bytes ∣ off.bytes) := by
  unfold checkEnumRepr at h
  cases hlen : (variants.entries.length != specVariants.length) with
  | true => simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨mapped, hfor, hrest⟩ := except_bind_ok h
    obtain ⟨hm_len, hm_spec⟩ := checkEnumRepr_vars_spec hfor (fun x acc st hst => by
      cases hget : variants.get x.1 with
      | none => simp [hget, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
      | some var =>
        rw [hget] at hst; dsimp only at hst
        cases hvt : var.ty with
        | Tuple vSized vHead unsized =>
          cases unsized with
          | some _ => simp [hvt, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
          | none =>
            rw [hvt] at hst
            obtain ⟨_, hm0, hrem⟩ := except_bind_ok hst
            cases hne : (vHead.«end» != size || vHead.align != align) with
            | true => simp [hne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrem
            | false =>
              simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrem
              have hb_or := Bool.or_eq_false_iff.mp hne
              exact ⟨var, vSized, vHead, rfl, hvt, hm0,
                size_eq_of_beq (eq_of_bne_false _ _ hb_or.1),
                align_eq_of_beq (eq_of_bne_false _ _ hb_or.2), hrem.symm⟩
        | _ => simp [hvt, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst)
    refine ⟨mapped, hm_len, hm_spec, ?_⟩
    have hm_spec_small : ∀ i (hi : i < specVariants.length) (hm : i < mapped.length),
        let (d, rFs) := specVariants[i]
        let (d', rFs', _var, vSized, _vHead) := mapped[i]'hm
        d' = d ∧ rFs' = rFs ∧ vSized.length = rFs.length ∧
        (∀ j (hj : j < rFs.length) (hs : j < vSized.length), (vSized[j]'hs).2 = (rFs[j]'hj).ty) := by
      intro i hi hm
      have h0 := hm_spec i hi hm
      exact ⟨h0.1, h0.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
    have hrest := checkEnumRepr_strip_inhab_guard hrest
    have hrest := checkEnumRepr_strip_single_disc_guard hrest
    cases htr : reprOpts.transparent with
    | true =>
      simp only [htr, ↓reduceIte] at hrest
      obtain ⟨_, _, hmat⟩ := except_bind_ok hrest
      cases hmv : mapped with
      | nil => rw [hmv] at hmat; simp [throw, throwThe, MonadExceptOf.throw] at hmat
      | cons hd tl =>
        cases tl with
        | cons _ _ => rw [hmv] at hmat; simp [throw, throwThe, MonadExceptOf.throw] at hmat
        | nil =>
          rcases hd with ⟨d0, rFs0, var0, vSized0, vHead0⟩
          rw [hmv] at hmat
          dsimp only at hmat
          have hmat' : (if (!var0.tagger.entries.isEmpty) = true then do
                throw "repr(transparent) enum variant must have empty tagger"
                checkTupleTransparent T reprOpts vSized0 vHead0 none
              else checkTupleTransparent T reprOpts vSized0 vHead0 none) = .ok () := by
            split at hmat
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hmat
            · exact hmat
          cases htag : var0.tagger.entries.isEmpty with
          | false => simp [htag, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hmat'
          | true =>
            simp only [htag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmat'
            have hhal : vHead0.align = align := by
              have hm_spec' := hm_spec
              rw [hmv] at hm_spec'
              exact (hm_spec' 0 (by rw [← hm_len, hmv]; simp) (by simp)).2.2.2.2.2.1
            have hta := checkTupleTransparent_align hmat'
            intro elem hm_el off fty fsz fal hm_off hlay
            rw [List.mem_singleton] at hm_el
            subst hm_el
            rw [← hhal]
            exact hta off fty fsz fal hm_off hlay
    | false =>
      simp only [htr, Bool.false_eq_true, ↓reduceIte] at hrest
      cases hm : reprOpts.alignModif with
      | none =>
        rw [hm] at hrest
        obtain ⟨minAl, hmin, hbody⟩ := except_bind_ok hrest
        simp only [pure, Except.pure, Except.ok.injEq] at hmin
        subst minAl
        exact checkEnumRepr_non_trans_align isPow2Nat_one hm_len hm_spec_small hbody
      | some m =>
        cases m with
        | Pack _ => rw [hm] at hrest; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
        | Align a =>
          rw [hm] at hrest
          cases hva : isValidReprAlign a with
          | false => simp [hva, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
          | true =>
            simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
            obtain ⟨minAl, hmin, hbody⟩ := except_bind_ok hrest
            simp only [pure, Except.pure, Except.ok.injEq] at hmin
            subst minAl
            have ha_pow : isPow2Nat a = true := by
              unfold isValidReprAlign at hva; exact (Bool.and_eq_true _ _ ▸ hva).1
            exact checkEnumRepr_non_trans_align ha_pow hm_len hm_spec_small hbody

theorem AdtHasRepr.inv_enum {T : Type} [Target T] {prog : Program}
    {rVariants : List (Int × List ResolvedTy)} {reprOpts : ReprOptions}
    {isPhantomPinned : Bool} {expDisc? : Option IntType} {r : ResolvedTy} {c : Nat}
    (h : AdtHasRepr T prog (.enum rVariants reprOpts isPhantomPinned expDisc?) r c) :
    ∃ vmap discTy disc size align,
      r.ty = .Enum vmap discTy disc size align ∧
      r.ty.Wf T prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.layout = .Sized size align ∧
      r.pointee.checkWf T prog = .ok () ∧
      vmap.entries.length = rVariants.length ∧
      (∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ var vSized vHead,
          vmap.get d = some var ∧
          var.ty = .Tuple vSized vHead none ∧
          vHead.«end» = size ∧ vHead.align = align ∧
          vSized.length = rFs.length ∧
          (∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) ∧
          (∀ off fty fsz fal, (off, fty) ∈ vSized →
            fty.layout? T = some (.Sized fsz fal) →
            fal ≤ align ∧ fal.bytes ∣ off.bytes)) ∧
      r.pointee.inhabited = rVariants.any (fun (_, fs) => fs.all (·.pointee.inhabited)) ∧
      r.pointee.freeze = rVariants.all (fun (_, fs) => fs.all (·.pointee.freeze)) ∧
      (∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
        normalizeCells cells = normalizeCells (expectedEnumCells vmap disc rVariants size)) ∧
      (isPhantomPinned = true → r.pointee.unpin = false) := by
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  cases hty : r.ty with
  | Enum vmap discTy disc size align =>
    rw [hty] at hk
    have hlen_eq : vmap.entries.length = rVariants.length := by
      unfold checkEnumRepr at hk
      cases hne : (vmap.entries.length != rVariants.length) with
      | true => simp [hne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hk
      | false =>
        cases hbeq : (vmap.entries.length == rVariants.length)
        · simp [bne, hbeq] at hne
        · exact Nat.eq_of_beq_eq_true hbeq
    obtain ⟨mapped, hm_len, hm_spec, hm_align⟩ := checkEnumRepr_align hk
    have hpt := h.pointee_ok
    rw [hty] at hpt
    have hp := checkPointeeRepr_header hpt
    obtain ⟨hlay, hpwf, hinh, hfrz, huc, hpp⟩ := hp
    have htwf : (Ty.Enum vmap discTy disc size align).Wf T prog := by rw [← hty]; exact h.ty_wf
    have hlay_eq : r.pointee.layout = .Sized size align := by
      simp only [Ty.layout?] at hlay
      exact Option.some.inj hlay.symm
    refine ⟨vmap, discTy, disc, size, align, rfl, htwf, hlay, hlay_eq, hpwf, hlen_eq, ?_,
      hinh, hfrz, ?_, hpp⟩
    · intro d rFs hd_mem
      rw [List.mem_iff_getElem] at hd_mem
      obtain ⟨i, hi, heq_dr⟩ := hd_mem
      have hspec_i := hm_spec i hi (by omega)
      rcases hm_i : mapped[i]'(by omega) with ⟨d', rFs', var, vSized, vHead⟩
      rw [heq_dr, hm_i] at hspec_i
      obtain ⟨rfl, rfl, hget, hvt, hend, hal, hsz_len, hfs⟩ := hspec_i
      refine ⟨var, vSized, vHead, hget, hvt, hend, hal, hsz_len, hfs, ?_⟩
      have hal_i := hm_align (mapped[i]'(by omega)) (List.getElem_mem (by omega))
      rw [hm_i] at hal_i
      exact hal_i
    · cases juc : r.pointee.unsafe_cells with
      | Sized cells =>
        rw [juc] at huc; dsimp only at huc
        exact ⟨cells, rfl, huc⟩
      | _ => rw [juc] at huc; exact False.elim huc
  | _ => simp [hty, throw, throwThe, MonadExceptOf.throw] at hk

private theorem int_compare_eq_iff (a b : Int) : (compare a b == .eq) = true ↔ a = b := by
  simp only [beq_iff_eq, compare, compareOfLessAndEq]
  split
  · constructor <;> intro h <;> simp_all
  · split
    · constructor <;> intro <;> simp_all
    · constructor <;> intro h <;> simp_all

private theorem nodup_map_fst_unique {α β : Type} {xs : List (α × β)}
    (hnd : (xs.map Prod.fst).Nodup) {p1 p2 : α × β}
    (h1 : p1 ∈ xs) (h2 : p2 ∈ xs) (heq : p1.1 = p2.1) : p1 = p2 := by
  induction xs with
  | nil => cases h1
  | cons hd tl ih =>
    have hndc := List.nodup_cons.mp hnd
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ h2' =>
        exfalso; apply hndc.1
        rw [heq]; exact List.mem_map.mpr ⟨p2, h2', rfl⟩
    | tail _ h1' =>
      cases h2 with
      | head =>
        exfalso; apply hndc.1
        rw [← heq]; exact List.mem_map.mpr ⟨p1, h1', rfl⟩
      | tail _ h2' => exact ih hndc.2 h1' h2'

private theorem list_nodup_subset_eq_length {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hlen : l2.length = l1.length) (hsub : ∀ x ∈ l1, x ∈ l2) :
    (∀ y ∈ l2, y ∈ l1) ∧ l2.Nodup := by
  induction l1 generalizing l2 with
  | nil =>
    simp only [List.length_nil] at hlen
    have hl2 : l2 = [] := List.length_eq_zero_iff.mp hlen
    subst hl2
    exact ⟨fun _ hy => (by cases hy), List.nodup_nil⟩
  | cons a t1 ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have ha_mem : a ∈ l2 := hsub a (List.Mem.head _)
    obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp ha_mem
    have hlen' : (pre ++ suf).length = t1.length := by simp at hlen ⊢; omega
    have hsub' : ∀ x ∈ t1, x ∈ pre ++ suf := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd_cons.1 (heq ▸ hx)
      have hmem := hsub x (List.Mem.tail _ hx)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with h1 | rfl | h3
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h3
    obtain ⟨hy_sub, hnd'⟩ := ih hnd_cons.2 hlen' hsub'
    have ha_not : a ∉ pre ++ suf := fun hmem => hnd_cons.1 (hy_sub a hmem)
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with h1 | rfl | h3
      · exact List.Mem.tail _ (hy_sub y (by simp [h1]))
      · exact List.Mem.head _
      · exact List.Mem.tail _ (hy_sub y (by simp [h3]))
    · have hnd_pre_suf := List.nodup_append.mp hnd'
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨hnd_pre_suf.1, ⟨fun hmem => ha_not (by simp [hmem]), hnd_pre_suf.2.1⟩, fun x hx y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | h3
      · intro heq; subst heq; exact ha_not (by simp [hx])
      · exact hnd_pre_suf.2.2 x hx y h3

theorem AdtHasRepr.inv_enum_variant_of_mem {T : Type} [Target T] {prog : Program}
    {rVariants : List (Int × List ResolvedTy)} {reprOpts : ReprOptions}
    {isPhantomPinned : Bool} {expDisc? : Option IntType} {r : ResolvedTy} {c : Nat}
    {vmap : SpecMap Int Variant} {discTy : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    (h : AdtHasRepr T prog (.enum rVariants reprOpts isPhantomPinned expDisc?) r c)
    (hty : r.ty = .Enum vmap discTy disc size align)
    (hnodup : (rVariants.map Prod.fst).Nodup)
    {d : Int} {var : Variant} (hmem : (d, var) ∈ vmap.entries) :
    ∃ rFs, (d, rFs) ∈ rVariants ∧ vmap.get d = some var := by
  obtain ⟨vmap', _, _, _, _, hty', _, _, _, _, hlen, hfwd, _⟩ := AdtHasRepr.inv_enum h
  rw [hty] at hty'; cases hty'
  have hsub : ∀ x ∈ rVariants.map Prod.fst, x ∈ vmap.entries.map Prod.fst := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨⟨d0, rFs0⟩, hd0, rfl⟩ := hx
    obtain ⟨var0, _, _, hget0, _⟩ := hfwd d0 rFs0 hd0
    unfold SpecMap.get at hget0
    cases hfind : vmap.entries.find? (fun (ek, _) => compare ek d0 == .eq) with
    | none => simp [hfind] at hget0
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      dsimp only at hpred
      have heq_p : p.1 = d0 := (int_compare_eq_iff p.1 d0).mp hpred
      rw [List.mem_map]
      exact ⟨p, hp_mem, heq_p⟩
  obtain ⟨hy_sub, hnd_vmap⟩ := list_nodup_subset_eq_length hnodup (by simpa using hlen) hsub
  have hd_in : d ∈ rVariants.map Prod.fst := hy_sub d (List.mem_map.mpr ⟨(d, var), hmem, rfl⟩)
  rw [List.mem_map] at hd_in
  obtain ⟨⟨d0, rFs⟩, hrFs, heq_d⟩ := hd_in
  dsimp only at heq_d; subst d0
  refine ⟨rFs, hrFs, ?_⟩
  unfold SpecMap.get
  cases hfind : vmap.entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind (d, var) hmem
    dsimp only at hnone
    have hcmp : (compare d d == .eq) = true := (int_compare_eq_iff d d).mpr rfl
    exact absurd hcmp hnone
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    dsimp only at hpred
    have heq_p : p.1 = d := (int_compare_eq_iff p.1 d).mp hpred
    have heq_pv := nodup_map_fst_unique hnd_vmap hp_mem hmem heq_p
    rw [heq_pv]

end AdtInversion

end LLBC.Poly
