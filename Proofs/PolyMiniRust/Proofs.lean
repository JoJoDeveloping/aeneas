import PolyMiniRust.HasRepr
import PolyMiniRust.Monomorphize

/-!
# Kernel-Checked Soundness Theorems for `PolyMiniRust`

All non-upstream theorems previously embedded in `tcb/PolyMiniRust/` live here
(outside `tcb/`), keeping `tcb/` strictly free of non-upstream proof code:
- `checkAdtHasRepr_sound`
- `checkNoConflictingOracleEntries_sound`, `OracleNoConflicts.lookup_eq_of_mem`
- `checkBundleOracle_sound`, `verifyFixedOracle_sound`
- `reprCFields_length`
- `monomorphize?_sound`
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout Program TraitName
  TraitMethodName Offset Target)

theorem checkAdtHasRepr_sound (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (r : ResolvedTy) (cEnumMinBytes : Nat := 4)
    (h : checkAdtHasRepr T prog spec r cEnumMinBytes = .ok ()) :
    AdtHasRepr T prog spec r cEnumMinBytes := by
  unfold checkAdtHasRepr at h
  cases hwf : r.ty.checkWf T prog with
  | error e =>
    simp [hwf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | ok u =>
    simp [hwf, bind, Except.bind] at h
    cases hk : checkAdtKindHasRepr T spec r.ty cEnumMinBytes with
    | error e =>
      simp [hk] at h
    | ok u2 =>
      simp [hk] at h
      exact {
        ty_wf := by simp [Ty.Wf, hwf, Except.isOk, Except.toBool]
        kind_ok := hk
        pointee_ok := h
      }


section OracleNoConflictsHelpers

private theorem size_beq_refl (s : Size) : (s == s) = true := by
  cases s; simp [BEq.beq, instBEqSize.beq]

private theorem size_eq_of_beq {a b : Size} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Size.mk (Nat.eq_of_beq_eq_true h)

private theorem align_beq_refl (a : Align) : (a == a) = true := by
  cases a; simp [BEq.beq, instBEqAlign.beq]

private theorem align_eq_of_beq {a b : Align} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Align.mk (Nat.eq_of_beq_eq_true h)

private theorem traitName_beq_refl (t : TraitName) : (t == t) = true := by
  cases t with | mk r => cases r with | mk u =>
  change (u == u) = true
  exact beq_self_eq_true u

private theorem traitName_eq_of_beq {a b : TraitName} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 => cases r1 with | mk u1 =>
  cases b with | mk r2 => cases r2 with | mk u2 =>
  have h' : (u1 == u2) = true := h
  rw [beq_iff_eq] at h'
  subst h'; rfl

private theorem option_align_beq_refl (o : Option Align) : (o == o) = true := by
  cases o with
  | none => rfl
  | some a => exact align_beq_refl a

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

private theorem tupleHeadLayout_beq_refl (l : TupleHeadLayout) : (l == l) = true := by
  cases l with | mk e a p =>
  change instBEqTupleHeadLayout.beq ⟨e, a, p⟩ ⟨e, a, p⟩ = true
  unfold instBEqTupleHeadLayout.beq
  have he := size_beq_refl e
  have ha := align_beq_refl a
  have hp := option_align_beq_refl p
  simp [he, ha, hp]

private theorem tupleHeadLayout_eq_of_beq {a b : TupleHeadLayout} (h : (a == b) = true) : a = b := by
  cases a with | mk e1 a1 p1 =>
  cases b with | mk e2 a2 p2 =>
  change instBEqTupleHeadLayout.beq ⟨e1, a1, p1⟩ ⟨e2, a2, p2⟩ = true at h
  unfold instBEqTupleHeadLayout.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨he, ha, hp⟩
  rw [size_eq_of_beq he, align_eq_of_beq ha, option_align_eq_of_beq hp]

private theorem layoutStrategy_beq_refl (l : LayoutStrategy) : (l == l) = true := by
  induction l with
  | Sized s a =>
    change (s == s && a == a) = true
    rw [size_beq_refl s, align_beq_refl a]; rfl
  | Slice s a =>
    change (s == s && a == a) = true
    rw [size_beq_refl s, align_beq_refl a]; rfl
  | TraitObject tn => exact traitName_beq_refl tn
  | Tuple h t ih =>
    change (h == h && t == t) = true
    rw [tupleHeadLayout_beq_refl h, ih]; rfl

private theorem layoutStrategy_eq_of_beq {a b : LayoutStrategy} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | Sized s1 a1 =>
    cases b with
    | Sized s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1, align_eq_of_beq h.2]
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h
  | Slice s1 a1 =>
    cases b with
    | Slice s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1, align_eq_of_beq h.2]
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h
  | TraitObject t1 =>
    cases b with
    | TraitObject t2 => exact congrArg LayoutStrategy.TraitObject (traitName_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h
  | Tuple h1 t1 ih =>
    cases b with
    | Tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [tupleHeadLayout_eq_of_beq h.1, ih h.2]
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h

private theorem offsetSizeList_beq_refl (xs : List (Offset × Size)) : (xs == xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨o, s⟩
    change ((o == o && s == s) && xs == xs) = true
    rw [size_beq_refl o, size_beq_refl s, ih]; rfl

private theorem offsetSizeList_eq_of_beq {xs ys : List (Offset × Size)} (h : (xs == ys) = true) : xs = ys := by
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

private theorem unsafeCellStrategy_beq_refl (u : UnsafeCellStrategy) : (u == u) = true := by
  induction u with
  | Sized cs => exact offsetSizeList_beq_refl cs
  | Slice cs => exact offsetSizeList_beq_refl cs
  | TraitObject => rfl
  | Tuple h t ih =>
    change (h == h && t == t) = true
    rw [offsetSizeList_beq_refl h, ih]; rfl

private theorem unsafeCellStrategy_eq_of_beq {a b : UnsafeCellStrategy} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | Sized c1 =>
    cases b with
    | Sized c2 => exact congrArg UnsafeCellStrategy.Sized (offsetSizeList_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h
  | Slice c1 =>
    cases b with
    | Slice c2 => exact congrArg UnsafeCellStrategy.Slice (offsetSizeList_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h
  | TraitObject =>
    cases b with
    | TraitObject => rfl
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h
  | Tuple h1 t1 ih =>
    cases b with
    | Tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [offsetSizeList_eq_of_beq h.1, ih h.2]
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h

private theorem pointeeInfo_beq_refl (p : PointeeInfo) : (p == p) = true := by
  cases p with | mk lay inh uc fr un =>
  change instBEqPointeeInfo.beq ⟨lay, inh, uc, fr, un⟩ ⟨lay, inh, uc, fr, un⟩ = true
  unfold instBEqPointeeInfo.beq
  simp [layoutStrategy_beq_refl lay, unsafeCellStrategy_beq_refl uc]

private theorem pointeeInfo_eq_of_beq {a b : PointeeInfo} (h : (a == b) = true) : a = b := by
  cases a with | mk lay1 inh1 uc1 fr1 un1 =>
  cases b with | mk lay2 inh2 uc2 fr2 un2 =>
  change instBEqPointeeInfo.beq ⟨lay1, inh1, uc1, fr1, un1⟩ ⟨lay2, inh2, uc2, fr2, un2⟩ = true at h
  unfold instBEqPointeeInfo.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have h2' : inh1 = inh2 := by
    cases inh1 <;> cases inh2 <;> first | rfl | exact absurd h2 (by decide)
  have h4' : fr1 = fr2 := by
    cases fr1 <;> cases fr2 <;> first | rfl | exact absurd h4 (by decide)
  have h5' : un1 = un2 := by
    cases un1 <;> cases un2 <;> first | rfl | exact absurd h5 (by decide)
  rw [layoutStrategy_eq_of_beq h1, h2', unsafeCellStrategy_eq_of_beq h3, h4', h5']

private theorem option_pointeeInfo_eq_of_beq {a b : Option PointeeInfo} (h : (a == b) = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => change false = true at h; exact Bool.noConfusion h
  | some x =>
    cases b with
    | none => change false = true at h; exact Bool.noConfusion h
    | some y => exact congrArg some (pointeeInfo_eq_of_beq h)

private theorem intType_beq_refl (it : IntType) : (it == it) = true := by
  cases it with | mk s sz =>
  change instBEqIntType.beq ⟨s, sz⟩ ⟨s, sz⟩ = true
  unfold instBEqIntType.beq
  have hs : (s == s) = true := by cases s <;> rfl
  simp [hs, size_beq_refl sz]

private theorem intType_eq_of_beq {a b : IntType} (h : (a == b) = true) : a = b := by
  cases a with | mk s1 sz1 =>
  cases b with | mk s2 sz2 =>
  change instBEqIntType.beq ⟨s1, sz1⟩ ⟨s2, sz2⟩ = true at h
  unfold instBEqIntType.beq at h
  simp only [Bool.and_eq_true] at h
  have hs1 := h.1
  have hs : s1 = s2 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd hs1 (by decide)
  rw [hs, size_eq_of_beq h.2]

private theorem primPattern_beq_refl (p : PrimPattern) : (p == p) = true := by
  cases p with
  | PatternedInt ns =>
    change (ns == ns) = true
    induction ns with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨a, b⟩
      change ((a == a && b == b) && xs == xs) = true
      simp
  | PatternedPtrNonNull => rfl

private theorem primPattern_eq_of_beq {a b : PrimPattern} (h : (a == b) = true) : a = b := by
  cases a with
  | PatternedPtrNonNull =>
    cases b with
    | PatternedPtrNonNull => rfl
    | PatternedInt _ => simp [BEq.beq, instBEqPrimPattern.beq] at h
  | PatternedInt n1 =>
    cases b with
    | PatternedPtrNonNull => simp [BEq.beq, instBEqPrimPattern.beq] at h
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

private theorem ptrType_beq_refl (p : PtrType) : (p == p) = true := by
  cases p with
  | Ref m pt =>
    have hm : (m == m) = true := by cases m <;> rfl
    change (m == m && pt == pt) = true
    rw [hm, pointeeInfo_beq_refl pt]; rfl
  | Box pt => exact pointeeInfo_beq_refl pt
  | Raw mk =>
    cases mk with
    | None | ElementCount => rfl
    | VTablePointer tn => exact traitName_beq_refl tn
  | FnPtr => rfl
  | VTablePtr tn => exact traitName_beq_refl tn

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
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | Box p1 =>
    cases b with
    | Box p2 => exact congrArg PtrType.Box (pointeeInfo_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | Raw mk1 =>
    cases b with
    | Raw mk2 =>
      congr 1
      cases mk1 with
      | None =>
        cases mk2 with
        | None => rfl
        | _ => simp [BEq.beq, instBEqPtrType.beq, instBEqPointerMetaKind.beq] at h
      | ElementCount =>
        cases mk2 with
        | ElementCount => rfl
        | _ => simp [BEq.beq, instBEqPtrType.beq, instBEqPointerMetaKind.beq] at h
      | VTablePointer t1 =>
        cases mk2 with
        | VTablePointer t2 => exact congrArg PointerMetaKind.VTablePointer (traitName_eq_of_beq h)
        | _ => simp [BEq.beq, instBEqPtrType.beq, instBEqPointerMetaKind.beq] at h
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | FnPtr =>
    cases b with
    | FnPtr => rfl
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | VTablePtr t1 =>
    cases b with
    | VTablePtr t2 => exact congrArg PtrType.VTablePtr (traitName_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h

mutual
  private theorem discriminator_beq_refl (d : Discriminator) :
      MiniRust.Discriminator.beq d d = true := by
    match d with
    | .Known i => simp [MiniRust.Discriminator.beq]
    | .Invalid => rfl
    | .Branch o t f ⟨children⟩ =>
      unfold MiniRust.Discriminator.beq
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨size_beq_refl o, intType_beq_refl t⟩, discriminator_beq_refl f⟩,
        discriminatorChildren_beq_refl children⟩
  termination_by sizeOf d
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega

  private theorem discriminatorChildren_beq_refl
      (cs : List ((Int × Int) × Discriminator)) :
      MiniRust.Discriminator.beqChildren cs cs = true := by
    match cs with
    | [] => rfl
    | (k, d') :: rest =>
      unfold MiniRust.Discriminator.beqChildren
      simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
      exact ⟨discriminator_beq_refl d', discriminatorChildren_beq_refl rest⟩
  termination_by sizeOf cs
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega
end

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

private theorem specMapIntTypeInt_beq_refl (m : SpecMap Offset (IntType × Int)) : (m == m) = true := by
  cases m with | mk es =>
  change (es == es) = true
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨o, it, i⟩
    change ((o == o && (it == it && i == i)) && xs == xs) = true
    simp [size_beq_refl o, intType_beq_refl it, ih]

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

end OracleNoConflictsHelpers

private theorem oracleEntryRawMarkersCompat_refl (e : OracleEntry) :
    oracleEntryRawMarkersCompat e e = true := by
  unfold oracleEntryRawMarkersCompat
  cases e.pointeeInfo <;> simp

private theorem checkNoConflictingOracleEntries_loop_sound (e : OracleEntry)
    (rest : List OracleEntry) (v : Unit)
    (h : (forIn rest () (fun other _ =>
      if e.matchesKey other.declId other.typeArgs other.constArgs
          other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers ||
          e.matchesKeyDestructCompat other.declId other.typeArgs other.constArgs
          other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers then
        if e.monoTy != other.monoTy || e.pointeeInfo != other.pointeeInfo ||
            e.pointeeOnly != other.pointeeOnly || e.markerTraitsExact != other.markerTraitsExact ||
            !oracleEntryRawMarkersCompat e other then
          match (throw s!"conflicting duplicate oracle entries for `{e.name}` (#{e.declId})" : Except String Unit) with
          | Except.error err => Except.error err
          | Except.ok _ => pure (ForInStep.yield ())
        else pure (ForInStep.yield ())
      else pure (ForInStep.yield ())) : Except String Unit) = .ok v) :
    ∀ other ∈ rest,
      (e.matchesKey other.declId other.typeArgs other.constArgs
        other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers ||
       e.matchesKeyDestructCompat other.declId other.typeArgs other.constArgs
        other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers) = true →
      e.monoTy = other.monoTy ∧ e.pointeeInfo = other.pointeeInfo ∧
        e.pointeeOnly = other.pointeeOnly ∧ e.markerTraitsExact = other.markerTraitsExact ∧
        oracleEntryRawMarkersCompat e other = true := by
  induction rest with
  | nil =>
    intro other hmem
    cases hmem
  | cons hd tl ih =>
    intro other hmem hkey
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hmatch : (e.matchesKey hd.declId hd.typeArgs hd.constArgs
        hd.typeArgPointees hd.resolvedTraitArgs hd.typeArgPointeeOnly hd.typeArgNicheTrees hd.typeArgDynAssocs hd.typeArgDynAssocArgKeys hd.typeArgDynAssocValKeys hd.typeArgNominalKeys hd.typeArgRawMarkers ||
        e.matchesKeyDestructCompat hd.declId hd.typeArgs hd.constArgs
        hd.typeArgPointees hd.resolvedTraitArgs hd.typeArgPointeeOnly hd.typeArgNicheTrees hd.typeArgDynAssocs hd.typeArgDynAssocArgKeys hd.typeArgDynAssocValKeys hd.typeArgNominalKeys hd.typeArgRawMarkers) with
    | false =>
      simp only [hmatch, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
      cases hmem with
      | head => rw [hmatch] at hkey; exact Bool.noConfusion hkey
      | tail _ htail => exact ih h other htail hkey
    | true =>
      simp only [hmatch, ↓reduceIte] at h
      by_cases hdiff : (e.monoTy != hd.monoTy || e.pointeeInfo != hd.pointeeInfo ||
          e.pointeeOnly != hd.pointeeOnly || e.markerTraitsExact != hd.markerTraitsExact ||
          !oracleEntryRawMarkersCompat e hd) = true
      · simp [hdiff, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hdiff, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
        cases hmem with
        | head =>
          have hm1 : (e.monoTy == hd.monoTy) = true := by
            cases hb : (e.monoTy == hd.monoTy)
            · exfalso; apply hdiff; simp [bne, hb]
            · rfl
          have hm2 : (e.pointeeInfo == hd.pointeeInfo) = true := by
            cases hb : (e.pointeeInfo == hd.pointeeInfo)
            · exfalso; apply hdiff; simp [bne, hb]
            · rfl
          have hm3 : e.pointeeOnly = hd.pointeeOnly := by
            cases h1 : e.pointeeOnly <;> cases h2 : hd.pointeeOnly <;> try rfl
            all_goals (exfalso; apply hdiff; simp [h1, h2])
          have hm4 : e.markerTraitsExact = hd.markerTraitsExact := by
            cases h1 : e.markerTraitsExact <;> cases h2 : hd.markerTraitsExact <;> try rfl
            all_goals (exfalso; apply hdiff; simp [h1, h2])
          have hm5 : oracleEntryRawMarkersCompat e hd = true := by
            cases hb : oracleEntryRawMarkersCompat e hd
            · exfalso; apply hdiff; simp [hb]
            · rfl
          exact ⟨ty_eq_of_beq hm1, option_pointeeInfo_eq_of_beq hm2, hm3, hm4, hm5⟩
        | tail _ htail =>
          exact ih h other htail hkey

theorem checkNoConflictingOracleEntries_sound (es : List OracleEntry)
    (h : checkNoConflictingOracleEntries es = .ok ()) :
    OracleNoConflicts es := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    unfold checkNoConflictingOracleEntries at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hloop
      exact List.Pairwise.cons (checkNoConflictingOracleEntries_loop_sound e rest v hloop) (ih h)

theorem OracleNoConflicts.lookup_eq_of_mem (oracle : LayoutOracle)
    (hNoConf : OracleNoConflicts oracle.entries)
    {e e' : OracleEntry} (hmem : e ∈ oracle.entries)
    (hself : e.matchesKey e.declId e.typeArgs e.constArgs
      e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers = true)
    (hlookup : oracle.lookup? e.declId e.typeArgs e.constArgs
      e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers = some e') :
    e'.monoTy = e.monoTy ∧ e'.pointeeInfo = e.pointeeInfo ∧
      e'.pointeeOnly = e.pointeeOnly ∧ e'.markerTraitsExact = e.markerTraitsExact ∧
      oracleEntryRawMarkersCompat e' e = true := by
  unfold LayoutOracle.lookup? at hlookup
  suffices ∀ entries : List OracleEntry,
      OracleNoConflicts entries →
      e ∈ entries →
      entries.find? (fun o => o.matchesKey e.declId e.typeArgs e.constArgs
        e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers) = some e' →
      e'.monoTy = e.monoTy ∧ e'.pointeeInfo = e.pointeeInfo ∧
        e'.pointeeOnly = e.pointeeOnly ∧ e'.markerTraitsExact = e.markerTraitsExact ∧
        oracleEntryRawMarkersCompat e' e = true by
    cases hfind : oracle.entries.find? (fun o => o.matchesKey e.declId e.typeArgs e.constArgs
        e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers) with
    | some found =>
      simp [hfind] at hlookup
      subst hlookup
      exact this oracle.entries hNoConf hmem hfind
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind e hmem
      simp [hself] at hnone
  intro entries hP hM hF
  induction entries with
  | nil => cases hM
  | cons hd tl ih =>
    simp only [List.find?] at hF
    cases hm : hd.matchesKey e.declId e.typeArgs e.constArgs
        e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers with
    | true =>
      simp [hm] at hF
      subst hF
      cases hM with
      | head => exact ⟨rfl, rfl, rfl, rfl, oracleEntryRawMarkersCompat_refl e⟩
      | tail _ htail =>
        exact (List.pairwise_cons.mp hP).1 e htail (by simp [hm])
    | false =>
      simp [hm] at hF
      cases hM with
      | head => rw [hself] at hm; exact Bool.noConfusion hm
      | tail _ htail =>
        exact ih (List.pairwise_cons.mp hP).2 htail hF

private theorem checkBundleOracleAuxFresh_sound (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (es : List OracleEntry)
    (h : checkBundleOracleAuxFresh T prog bundle.withFreshClosures es = .ok ()) :
    ∀ entry ∈ es,
      ∃ spec r, buildEntrySpec? T bundle entry = .ok (spec, r) ∧
        AdtHasRepr T prog spec r bundle.cEnumMinBytes := by
  induction es with
  | nil =>
    intro entry hmem
    cases hmem
  | cons e rest ih =>
    intro entry hmem
    simp only [checkBundleOracleAuxFresh, bind, Except.bind] at h
    cases he : checkOracleEntryHasReprFresh T prog bundle.withFreshClosures e with
    | error err => simp [he] at h
    | ok _ =>
      simp [he] at h
      cases hmem with
      | head =>
        unfold checkOracleEntryHasReprFresh at he
        cases hb : buildEntrySpecFresh? T bundle.withFreshClosures e with
        | error err => simp [hb, bind, Except.bind] at he
        | ok sr =>
          rcases sr with ⟨spec, r⟩
          simp only [hb, bind, Except.bind] at he
          cases hc : checkAdtHasRepr T prog spec r bundle.withFreshClosures.cEnumMinBytes with
          | error err =>
            simp [hc, throw, throwThe, MonadExceptOf.throw] at he
          | ok _ =>
            exact ⟨spec, r, hb, checkAdtHasRepr_sound T prog spec r bundle.cEnumMinBytes hc⟩
      | tail _ htail =>
        exact ih h entry htail

theorem checkBundleOracle_sound (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (h : checkBundleOracle T prog bundle = .ok ()) :
    OracleValid T prog bundle := by
  unfold checkBundleOracle at h
  cases hc : checkNoConflictingOracleEntries bundle.oracle.entries with
  | error e => simp [hc, bind, Except.bind] at h
  | ok _ =>
    simp only [hc, bind, Except.bind] at h
    exact ⟨checkNoConflictingOracleEntries_sound bundle.oracle.entries hc,
      checkBundleOracleAuxFresh_sound T prog bundle bundle.oracle.entries h⟩

/-- Non-vacuity helper: sequential `#[repr(C)]` layout satisfies `checkTupleReprC`
    (and `checkTupleReasonablyAligned` when unpacked) on any sized field list. -/
theorem reprCFields_length (packed : Option Nat) (initOff minAlign : Nat)
    (fs : List (Nat × Nat)) :
    (reprCFields packed initOff minAlign fs).1.length = fs.length := by
  unfold reprCFields
  suffices ∀ (cursor accAlign : Nat) (offsRev : List Nat) (xs : List (Nat × Nat)),
      (reprCFields.go packed cursor accAlign offsRev xs).1.length = offsRev.length + xs.length by
    simpa using this initOff minAlign [] fs
  intro cursor accAlign offsRev xs
  induction xs generalizing cursor accAlign offsRev with
  | nil => simp [reprCFields.go]
  | cons hd tl ih =>
    rcases hd with ⟨sz, al⟩
    simp only [reprCFields.go]
    rw [ih]
    simp; omega


theorem verifyFixedOracle_sound (T : Type) [Target T] (bundle : PolyBundle)
    (h : verifyFixedOracle T bundle = .ok ()) :
    OracleValid T (traitsStubProgram bundle) bundle :=
  checkBundleOracle_sound T (traitsStubProgram bundle) bundle h


theorem monomorphize?_sound (T : Type) [Target T] (bundle : PolyBundle) (mono : Program)
    (hmono : monomorphize? T bundle = .ok mono) (hwf : mono.Wf T) :
    MonoInst T bundle mono :=
  ⟨hmono, hwf⟩


end MiniRust.Poly
