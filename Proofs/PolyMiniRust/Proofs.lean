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
- `checkProgramWfFuel_sound` (fast kernel-reducible `Program.Wf` checker)
- `checkAdtHasReprFuel_sound`, `checkBundleOracleFuel_sound`, `verifyFixedOracleFuel_sound`,
  `OracleValid.of_traits_eq`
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


/-! ## Fast Kernel-Reducible `Program.Wf` Checker

`MiniRust.Ty.isInhabited`, `MiniRust.Ty.usedBytes`, `MiniRust.Ty.validScalars`,
`MiniRust.checkDiscrComplete`, and `MiniRust.checkDiscrTagsLeDefined` in
`MiniRustSpec.Lang.EnumWfCheck` use `Prod.Lex` well-founded recursion (`WellFounded.fix`),
which does not reduce in Lean's C++ kernel (`decide +kernel`), while `MiniRust.mergeSorted`
and `MiniRust.Ty.beq` use `WellFounded.Nat.fix`.

Below we provide fuel-bounded, structurally recursive (`Nat.rec` / `List.rec`) counterparts
together with kernel-checked soundness theorems culminating in `checkProgramWfFuel_sound`.
-/
section FastProgramWf

open MiniRust (WfM throwWf ensureWfPure Interval ScalarEnv ValueExpr PlaceExpr ArgumentExpr
  Statement Terminator BasicBlock BbKind BbName LocalName Function Constant Relocation)

private theorem wfM_ok_of_isOk {x : WfM Unit} (h : x.isOk = true) : x = .ok () := by
  cases x with
  | error _ => simp [Except.isOk, Except.toBool] at h
  | ok u => cases u; rfl

private theorem ensureWfPure_ok {b : Bool} {msg : String} (h : b = true) :
    ensureWfPure b msg = .ok () := by
  simp [ensureWfPure, h]

private theorem bne_false_of_beq_true {α : Type} [BEq α] {a b : α} (h : (a == b) = true) :
    (a != b) = false := by
  simp [bne, h]

private theorem forIn_wfM_unit_ok {α : Type} (xs : List α)
    (step : α → PUnit → WfM (ForInStep PUnit))
    (h : ∀ x ∈ xs, step x PUnit.unit = .ok (.yield PUnit.unit)) :
    (forIn xs PUnit.unit step : WfM PUnit) = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, h x (.head rest), bind, Except.bind]
    exact ih (fun y hy => h y (.tail x hy))

private theorem forIn_wfM_ok {α σ : Type} (xs : List α) (init : σ)
    (step : α → σ → WfM (ForInStep σ)) (next : σ → α → Option σ)
    (final : σ)
    (hFold : xs.foldlM next init = some final)
    (hStep : ∀ x s s', x ∈ xs → next s x = some s' → step x s = .ok (.yield s')) :
    (forIn xs init step : WfM σ) = .ok final := by
  induction xs generalizing init with
  | nil =>
    simp [List.foldlM] at hFold
    subst hFold; rfl
  | cons x rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hFold
    cases hn : next init x with
    | none => simp [hn] at hFold
    | some s1 =>
      simp only [hn] at hFold
      simp only [List.forIn_cons, hStep x init s1 (.head rest) hn, bind, Except.bind]
      exact ih s1 hFold (fun y s s' hy => hStep y s s' (.tail x hy))

private theorem forIn_wfM_map_ok {α β σ : Type} (g : α → β) (xs : List α) (init : σ)
    (step : β → σ → WfM (ForInStep σ)) (next : σ → α → Option σ)
    (final : σ)
    (hFold : xs.foldlM next init = some final)
    (hStep : ∀ x s s', x ∈ xs → next s x = some s' → step (g x) s = .ok (.yield s')) :
    (forIn (xs.map g) init step : WfM σ) = .ok final := by
  induction xs generalizing init with
  | nil =>
    simp [List.foldlM] at hFold
    subst hFold; rfl
  | cons x rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hFold
    cases hn : next init x with
    | none => simp [hn] at hFold
    | some s1 =>
      simp only [hn] at hFold
      simp only [List.map_cons, List.forIn_cons, hStep x init s1 (.head rest) hn, bind, Except.bind]
      exact ih s1 hFold (fun y s s' hy => hStep y s s' (.tail x hy))

/-! ### Structural Interval Merging (`mergeSortedFuel` & `mergeSortedFast`) -/

def mergeSortedFuel : Nat → List Interval → Option (List Interval)
  | 0, _ => none
  | _ + 1, [] => some []
  | _ + 1, [a] => some [a]
  | fuel + 1, (s1, e1) :: (s2, e2) :: rest =>
    if s1 ≤ s2 && s2 ≤ e1 then
      mergeSortedFuel fuel ((s1, max e1 e2) :: rest)
    else
      (mergeSortedFuel fuel ((s2, e2) :: rest)).map ((s1, e1) :: ·)

theorem mergeSortedFuel_sound (fuel : Nat) (xs res : List Interval)
    (h : mergeSortedFuel fuel xs = some res) :
    res = MiniRust.mergeSorted xs := by
  induction fuel generalizing xs res with
  | zero => simp [mergeSortedFuel] at h
  | succ fuel ih =>
    match xs with
    | [] =>
      simp [mergeSortedFuel] at h
      subst h; unfold MiniRust.mergeSorted; rfl
    | [a] =>
      simp [mergeSortedFuel] at h
      subst h; unfold MiniRust.mergeSorted; rfl
    | (s1, e1) :: (s2, e2) :: rest =>
      simp only [mergeSortedFuel] at h
      conv => rhs; unfold MiniRust.mergeSorted
      split at h
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        exact ih _ _ h
      · rename_i hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨tailRes, htail, rfl⟩
        rw [ih _ _ htail]

def mergeSortedAux : Interval → List Interval → List Interval
  | (s1, e1), [] => [(s1, e1)]
  | (s1, e1), (s2, e2) :: rest =>
    if s1 ≤ s2 && s2 ≤ e1 then
      mergeSortedAux (s1, max e1 e2) rest
    else
      (s1, e1) :: mergeSortedAux (s2, e2) rest

def mergeSortedFast : List Interval → List Interval
  | [] => []
  | a :: rest => mergeSortedAux a rest

private theorem mergeSortedAux_eq (cur : Interval) (rest : List Interval) :
    mergeSortedAux cur rest = MiniRust.mergeSorted (cur :: rest) := by
  induction rest generalizing cur with
  | nil =>
    rcases cur with ⟨s1, e1⟩
    unfold mergeSortedAux MiniRust.mergeSorted
    rfl
  | cons hd tl ih =>
    rcases cur with ⟨s1, e1⟩
    rcases hd with ⟨s2, e2⟩
    unfold mergeSortedAux
    conv => rhs; unfold MiniRust.mergeSorted
    split
    · exact ih (s1, max e1 e2)
    · rw [ih (s2, e2)]

theorem mergeSortedFast_eq (xs : List Interval) :
    mergeSortedFast xs = MiniRust.mergeSorted xs := by
  cases xs with
  | nil => unfold mergeSortedFast MiniRust.mergeSorted; rfl
  | cons a rest => exact mergeSortedAux_eq a rest

def normIvsFast (ivs : List Interval) : List Interval :=
  mergeSortedFast (MiniRust.sortIvs (ivs.filter (fun (s, e) => decide (s < e))))

def mergeIvsFast (a b : List Interval) : List Interval :=
  normIvsFast (a ++ b)

def interIvsFast (a b : List Interval) : List Interval :=
  normIvsFast (a.flatMap (fun iv => MiniRust.interOne iv b))

def subtractIvsFast (ivs subs : List Interval) : List Interval :=
  normIvsFast (subs.foldl (fun acc sub => acc.flatMap (fun iv => MiniRust.subtractOne iv sub)) ivs)

@[inline] def ivsSubsetFast (a b : List Interval) : Bool :=
  (subtractIvsFast a b).isEmpty

def toUnsignedIvsFast (ity : IntType) (ivs : List Interval) : List Interval :=
  if ity.size.raw == 0 then []
  else
    normIvsFast
      ((interIvsFast ivs [MiniRust.intTypeBounds ity]).flatMap
        (MiniRust.splitToUnsigned (MiniRust.intMod ity.size)))

def variantValidScalarsFast (baseScalars : ScalarEnv) (vtagger : SpecMap Offset (IntType × Int)) :
    ScalarEnv :=
  let kept := baseScalars.filter fun ((o, s), _) =>
    !(vtagger.entries.any fun (ot, (it, _)) => MiniRust.rangesOverlap o s ot it.size)
  let tags := vtagger.entries.filterMap fun (ot, (it, v)) =>
    if 0 < it.size.raw then some ((ot, it.size), toUnsignedIvsFast it [(v, v + 1)]) else none
  kept ++ tags

def intersectScalarEnvsFast (e1 e2 : ScalarEnv) : ScalarEnv :=
  e1.filterMap fun (k, ivs1) =>
    (MiniRust.lookupScalar e2 k).map fun ivs2 => (k, mergeIvsFast ivs1 ivs2)

def mergeScalarEnvListFast : List ScalarEnv → ScalarEnv
  | [] => []
  | [e] => e
  | e :: es => intersectScalarEnvsFast e (mergeScalarEnvListFast es)

@[simp] private theorem normIvsFast_eq (ivs : List Interval) :
    normIvsFast ivs = MiniRust.normIvs ivs := by
  simp [normIvsFast, MiniRust.normIvs, mergeSortedFast_eq]

@[simp] private theorem mergeIvsFast_eq (a b : List Interval) :
    mergeIvsFast a b = MiniRust.mergeIvs a b := by
  simp [mergeIvsFast, MiniRust.mergeIvs]

@[simp] private theorem interIvsFast_eq (a b : List Interval) :
    interIvsFast a b = MiniRust.interIvs a b := by
  simp [interIvsFast, MiniRust.interIvs]

@[simp] private theorem subtractIvsFast_eq (a b : List Interval) :
    subtractIvsFast a b = MiniRust.subtractIvs a b := by
  simp [subtractIvsFast, MiniRust.subtractIvs]

@[simp] private theorem ivsSubsetFast_eq (a b : List Interval) :
    ivsSubsetFast a b = MiniRust.ivsSubset a b := by
  simp [ivsSubsetFast, MiniRust.ivsSubset]

@[simp] private theorem toUnsignedIvsFast_eq (ity : IntType) (ivs : List Interval) :
    toUnsignedIvsFast ity ivs = MiniRust.toUnsignedIvs ity ivs := by
  simp [toUnsignedIvsFast, MiniRust.toUnsignedIvs]

@[simp] private theorem variantValidScalarsFast_eq
    (b : ScalarEnv) (vt : SpecMap Offset (IntType × Int)) :
    variantValidScalarsFast b vt = MiniRust.variantValidScalars b vt := by
  simp [variantValidScalarsFast, MiniRust.variantValidScalars]

@[simp] private theorem intersectScalarEnvsFast_eq (e1 e2 : ScalarEnv) :
    intersectScalarEnvsFast e1 e2 = MiniRust.intersectScalarEnvs e1 e2 := by
  simp [intersectScalarEnvsFast, MiniRust.intersectScalarEnvs]

@[simp] private theorem mergeScalarEnvListFast_eq (es : List ScalarEnv) :
    mergeScalarEnvListFast es = MiniRust.mergeScalarEnvList es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp [mergeScalarEnvListFast, MiniRust.mergeScalarEnvList, ih]

/-! ### Fuel-Bounded Structural `Ty` Equality -/

def tyFieldsBeqFuel (rec : Ty → Ty → Bool) : List (Offset × Ty) → List (Offset × Ty) → Bool
  | [], [] => true
  | (o1, t1) :: r1, (o2, t2) :: r2 => o1 == o2 && rec t1 t2 && tyFieldsBeqFuel rec r1 r2
  | _, _ => false

def tyOptBeqFuel (rec : Ty → Ty → Bool) : Option Ty → Option Ty → Bool
  | none, none => true
  | some t1, some t2 => rec t1 t2
  | _, _ => false

def tyVariantEntriesBeqFuel (rec : Ty → Ty → Bool) :
    List (Int × Variant) → List (Int × Variant) → Bool
  | [], [] => true
  | (d1, ⟨t1, tag1⟩) :: r1, (d2, ⟨t2, tag2⟩) :: r2 =>
    d1 == d2 && (rec t1 t2 && tag1 == tag2) && tyVariantEntriesBeqFuel rec r1 r2
  | _, _ => false

def tyBeqFuel : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match a, b with
    | .Int x, .Int y => x == y
    | .Bool, .Bool => true
    | .Ptr x, .Ptr y => x == y
    | .PatternedPrim t1 p1, .PatternedPrim t2 p2 => tyBeqFuel fuel t1 t2 && p1 == p2
    | .Tuple f1 l1 u1, .Tuple f2 l2 u2 =>
      tyFieldsBeqFuel (tyBeqFuel fuel) f1 f2 && l1 == l2 && tyOptBeqFuel (tyBeqFuel fuel) u1 u2
    | .Array e1 c1, .Array e2 c2 => tyBeqFuel fuel e1 e2 && c1 == c2
    | .Slice e1, .Slice e2 => tyBeqFuel fuel e1 e2
    | .Union f1 c1 s1 a1, .Union f2 c2 s2 a2 =>
      tyFieldsBeqFuel (tyBeqFuel fuel) f1 f2 && c1 == c2 && s1 == s2 && a1 == a2
    | .Enum ⟨v1⟩ dt1 disc1 s1 a1, .Enum ⟨v2⟩ dt2 disc2 s2 a2 =>
      tyVariantEntriesBeqFuel (tyBeqFuel fuel) v1 v2 &&
      dt1 == dt2 && disc1 == disc2 && s1 == s2 && a1 == a2
    | .TraitObject n1, .TraitObject n2 => n1 == n2
    | _, _ => false

private theorem tyFieldsBeqFuel_sound (rec : Ty → Ty → Bool)
    (hrec : ∀ a b, rec a b = true → MiniRust.Ty.beq a b = true)
    (f1 f2 : List (Offset × Ty)) (h : tyFieldsBeqFuel rec f1 f2 = true) :
    MiniRust.Ty.beqFields f1 f2 = true := by
  induction f1 generalizing f2 with
  | nil =>
    cases f2 with
    | nil => unfold MiniRust.Ty.beqFields; rfl
    | cons _ _ => simp [tyFieldsBeqFuel] at h
  | cons p1 r1 ih =>
    cases f2 with
    | nil => simp [tyFieldsBeqFuel] at h
    | cons p2 r2 =>
      rcases p1 with ⟨o1, t1⟩; rcases p2 with ⟨o2, t2⟩
      simp only [tyFieldsBeqFuel, Bool.and_eq_true] at h
      unfold MiniRust.Ty.beqFields
      simp [h.1.1, hrec t1 t2 h.1.2, ih r2 h.2]

private theorem tyOptBeqFuel_sound (rec : Ty → Ty → Bool)
    (hrec : ∀ a b, rec a b = true → MiniRust.Ty.beq a b = true)
    (u1 u2 : Option Ty) (h : tyOptBeqFuel rec u1 u2 = true) :
    MiniRust.Ty.beqOpt u1 u2 = true := by
  cases u1 <;> cases u2 <;> simp [tyOptBeqFuel] at h
  · unfold MiniRust.Ty.beqOpt; rfl
  · rename_i t1 t2; unfold MiniRust.Ty.beqOpt; exact hrec t1 t2 h

private theorem tyVariantEntriesBeqFuel_sound (rec : Ty → Ty → Bool)
    (hrec : ∀ a b, rec a b = true → MiniRust.Ty.beq a b = true)
    (v1 v2 : List (Int × Variant)) (h : tyVariantEntriesBeqFuel rec v1 v2 = true) :
    MiniRust.Ty.beqVariantEntries v1 v2 = true := by
  induction v1 generalizing v2 with
  | nil =>
    cases v2 with
    | nil => unfold MiniRust.Ty.beqVariantEntries; rfl
    | cons _ _ => simp [tyVariantEntriesBeqFuel] at h
  | cons p1 r1 ih =>
    cases v2 with
    | nil => simp [tyVariantEntriesBeqFuel] at h
    | cons p2 r2 =>
      rcases p1 with ⟨d1, ⟨t1, tag1⟩⟩; rcases p2 with ⟨d2, ⟨t2, tag2⟩⟩
      simp only [tyVariantEntriesBeqFuel, Bool.and_eq_true] at h
      unfold MiniRust.Ty.beqVariantEntries MiniRust.Variant.beq
      simp [h.1.1, hrec t1 t2 h.1.2.1, h.1.2.2, ih r2 h.2]

private theorem tyBeqFuel_sound (fuel : Nat) (a b : Ty) (h : tyBeqFuel fuel a b = true) :
    (a == b) = true := by
  change MiniRust.Ty.beq a b = true
  induction fuel generalizing a b with
  | zero => simp [tyBeqFuel] at h
  | succ fuel ih =>
    cases a <;> cases b <;> try (simp [tyBeqFuel] at h; done)
    · simp only [tyBeqFuel] at h; unfold MiniRust.Ty.beq; exact h
    · unfold MiniRust.Ty.beq; rfl
    · simp only [tyBeqFuel] at h; unfold MiniRust.Ty.beq; exact h
    · simp only [tyBeqFuel, Bool.and_eq_true] at h; unfold MiniRust.Ty.beq; simp [ih _ _ h.1, h.2]
    · simp only [tyBeqFuel, Bool.and_eq_true] at h; unfold MiniRust.Ty.beq
      simp [tyFieldsBeqFuel_sound _ ih _ _ h.1.1, h.1.2, tyOptBeqFuel_sound _ ih _ _ h.2]
    · simp only [tyBeqFuel, Bool.and_eq_true] at h; unfold MiniRust.Ty.beq; simp [ih _ _ h.1, h.2]
    · simp only [tyBeqFuel] at h; unfold MiniRust.Ty.beq; exact ih _ _ h
    · simp only [tyBeqFuel, Bool.and_eq_true] at h; unfold MiniRust.Ty.beq
      simp [tyFieldsBeqFuel_sound _ ih _ _ h.1.1.1, h.1.1.2, h.1.2, h.2]
    · rename_i v1 _ _ _ _ v2 _ _ _ _
      cases v1; cases v2
      simp only [tyBeqFuel, Bool.and_eq_true] at h; unfold MiniRust.Ty.beq
      simp [tyVariantEntriesBeqFuel_sound _ ih _ _ h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
    · simp only [tyBeqFuel] at h; unfold MiniRust.Ty.beq; exact h

/-! ### Fuel-Bounded `EnumWfCheck` Helpers -/

def tupleFieldsInhabitedFuel? (rec : Ty → Option Bool) : List (Offset × Ty) → Option Bool
  | [] => some true
  | (_, t) :: fs =>
    match rec t with
    | none => none
    | some false => some false
    | some true => tupleFieldsInhabitedFuel? rec fs

def enumVariantsInhabitedFuel? (rec : Ty → Option Bool) : List (Int × Variant) → Option Bool
  | [] => some false
  | (_, ⟨vty, _⟩) :: vs =>
    match rec vty with
    | none => none
    | some true => some true
    | some false => enumVariantsInhabitedFuel? rec vs

def tyIsInhabitedFuel? : Nat → Ty → Option Bool
  | 0, _ => none
  | fuel + 1, ty =>
    match ty with
    | .Bool | .Int _ | .Union _ _ _ _ => some true
    | .Ptr p =>
      some (match p.safePointee with
        | some pi => pi.inhabited
        | none => true)
    | .PatternedPrim inner pat =>
      match tyIsInhabitedFuel? fuel inner with
      | none => none
      | some false => some false
      | some true =>
        some (match inner, pat with
          | .Int int_ty, .PatternedInt niches =>
            !(subtractIvsFast [MiniRust.intTypeBounds int_ty] niches).isEmpty
          | .Ptr _, .PatternedPtrNonNull => true
          | .PatternedPrim _ _, _ => true
          | _, _ => false)
    | .Tuple flds _ unsized =>
      if unsized.isNone then
        tupleFieldsInhabitedFuel? (tyIsInhabitedFuel? fuel) flds
      else
        some false
    | .Array elem cnt =>
      if cnt == 0 then some true else tyIsInhabitedFuel? fuel elem
    | .Enum ⟨entries⟩ _ _ _ _ =>
      enumVariantsInhabitedFuel? (tyIsInhabitedFuel? fuel) entries
    | .Slice _ | .TraitObject _ => some false

private theorem tupleFieldsInhabitedFuel?_sound (rec : Ty → Option Bool)
    (hrec : ∀ t b, rec t = some b → b = t.isInhabited)
    (fs : List (Offset × Ty)) (res : Bool)
    (h : tupleFieldsInhabitedFuel? rec fs = some res) :
    res = MiniRust.tupleFieldsInhabited fs := by
  induction fs generalizing res with
  | nil =>
    simp [tupleFieldsInhabitedFuel?] at h
    subst h; unfold MiniRust.tupleFieldsInhabited; rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, t⟩
    simp only [tupleFieldsInhabitedFuel?] at h
    unfold MiniRust.tupleFieldsInhabited
    cases ht : rec t with
    | none => simp [ht] at h
    | some b =>
      have hb := hrec t b ht
      cases b <;> simp [ht] at h
      · subst h; simp [← hb]
      · simp [← hb, ih res h]

private theorem enumVariantsInhabitedFuel?_sound (rec : Ty → Option Bool)
    (hrec : ∀ t b, rec t = some b → b = t.isInhabited)
    (vs : List (Int × Variant)) (res : Bool)
    (h : enumVariantsInhabitedFuel? rec vs = some res) :
    res = MiniRust.enumVariantsInhabited vs := by
  induction vs generalizing res with
  | nil =>
    simp [enumVariantsInhabitedFuel?] at h
    subst h; unfold MiniRust.enumVariantsInhabited; rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, ⟨vty, tag⟩⟩
    simp only [enumVariantsInhabitedFuel?] at h
    unfold MiniRust.enumVariantsInhabited
    cases ht : rec vty with
    | none => simp [ht] at h
    | some b =>
      have hb := hrec vty b ht
      cases b <;> simp [ht] at h
      · simp [← hb, ih res h]
      · subst h; simp [← hb]

theorem tyIsInhabitedFuel?_sound (fuel : Nat) (ty : Ty) (res : Bool)
    (h : tyIsInhabitedFuel? fuel ty = some res) :
    res = ty.isInhabited := by
  induction fuel generalizing ty res with
  | zero => simp [tyIsInhabitedFuel?] at h
  | succ fuel ih =>
    cases ty with
    | Bool | Int _ | Union _ _ _ _ | Slice _ | TraitObject _ | Ptr _ =>
      simp only [tyIsInhabitedFuel?, Option.some.injEq] at h
      subst h; unfold Ty.isInhabited; rfl
    | PatternedPrim inner pat =>
      simp only [tyIsInhabitedFuel?] at h
      conv => rhs; unfold Ty.isInhabited
      cases hi : tyIsInhabitedFuel? fuel inner with
      | none => simp [hi] at h
      | some b =>
        have hb := ih inner b hi
        cases b <;> simp [hi] at h <;> subst h
        · simp [← hb]
        · simp [← hb]; cases inner <;> cases pat <;> rfl
    | Tuple flds _ unsized =>
      simp only [tyIsInhabitedFuel?] at h
      unfold Ty.isInhabited
      cases hu : unsized.isNone <;> simp [hu] at h
      · subst h; rfl
      · simpa using tupleFieldsInhabitedFuel?_sound _ ih flds res h
    | Array elem cnt =>
      simp only [tyIsInhabitedFuel?] at h
      conv => rhs; unfold Ty.isInhabited
      cases hc : (cnt == 0) <;> simp [hc] at h
      · simpa using ih elem res h
      · subst h; rfl
    | Enum variants _ _ _ _ =>
      cases variants with | mk entries =>
      simp only [tyIsInhabitedFuel?] at h
      unfold Ty.isInhabited
      exact enumVariantsInhabitedFuel?_sound _ ih entries res h

def tupleFieldsUsedBytesFuel? (rec : Ty → Option (List (Offset × Size))) :
    List (Offset × Ty) → Option (List (Offset × Size))
  | [] => some []
  | (off, fty) :: fs =>
    match rec fty, tupleFieldsUsedBytesFuel? rec fs with
    | some fb, some rb => some (MiniRust.shiftUsedBytes off fb ++ rb)
    | _, _ => none

def enumVariantsUsedBytesFuel?
    (inh : Ty → Option Bool) (rec : Ty → Option (List (Offset × Size))) :
    List (Int × Variant) → Option (List (Offset × Size))
  | [] => some []
  | (_, ⟨vty, vtagger⟩) :: vs =>
    match inh vty with
    | none => none
    | some true =>
      match rec vty, enumVariantsUsedBytesFuel? inh rec vs with
      | some vb, some rb =>
        some ((vb ++
          (vtagger.entries.filter (fun (_, (ity, _)) => 0 < ity.size.raw)).map
            (fun (off, (ity, _)) => (off, ity.size))) ++ rb)
      | _, _ => none
    | some false =>
      enumVariantsUsedBytesFuel? inh rec vs

def tyUsedBytesFuel? (T : Type) [Target T] : Nat → Ty → Option (List (Offset × Size))
  | 0, _ => none
  | fuel + 1, ty =>
    match ty with
    | .Bool => some [(Size.ZERO, Size.fromBytesConst 1)]
    | .Int ity => some (if 0 < ity.size.raw then [(Size.ZERO, ity.size)] else [])
    | .Ptr ptr_type =>
      let psz := Target.ptrSize T
      some (if 0 < psz.raw then
        if ptr_type.metaKind == .None then [(Size.ZERO, psz)]
        else [(Size.ZERO, psz), (psz, psz)]
      else [])
    | .PatternedPrim inner _ => tyUsedBytesFuel? T fuel inner
    | .Tuple flds _ unsized =>
      if unsized.isNone then
        tupleFieldsUsedBytesFuel? (tyUsedBytesFuel? T fuel) flds
      else
        some []
    | .Array elem count =>
      match tyUsedBytesFuel? T fuel elem with
      | none => none
      | some ebytes =>
        some (if ebytes.isEmpty || count ≤ 0 then []
          else match elem.layout? T with
            | some (.Sized esz _) =>
              (List.range count.toNat).flatMap (fun i => MiniRust.shiftUsedBytes ⟨i * esz.raw⟩ ebytes)
            | _ => [])
    | .Union _ chunks _ _ => some (chunks.filter (fun (_, csz) => 0 < csz.raw))
    | .Enum ⟨entries⟩ _ _ _ _ =>
      enumVariantsUsedBytesFuel? (tyIsInhabitedFuel? fuel) (tyUsedBytesFuel? T fuel) entries
    | .Slice _ | .TraitObject _ => some []

private theorem tupleFieldsUsedBytesFuel?_sound (T : Type) [Target T]
    (rec : Ty → Option (List (Offset × Size)))
    (hrec : ∀ t bs, rec t = some bs → bs = t.usedBytes T)
    (fs : List (Offset × Ty)) (res : List (Offset × Size))
    (h : tupleFieldsUsedBytesFuel? rec fs = some res) :
    res = MiniRust.tupleFieldsUsedBytes T fs := by
  induction fs generalizing res with
  | nil =>
    simp [tupleFieldsUsedBytesFuel?] at h
    subst h; unfold MiniRust.tupleFieldsUsedBytes; rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, fty⟩
    simp only [tupleFieldsUsedBytesFuel?] at h
    unfold MiniRust.tupleFieldsUsedBytes
    cases h1 : rec fty <;> cases h2 : tupleFieldsUsedBytesFuel? rec tl <;> simp [h1, h2] at h
    rename_i fb rb; subst h; rw [hrec fty fb h1, ih rb h2]

private theorem enumVariantsUsedBytesFuel?_sound (T : Type) [Target T]
    (inh : Ty → Option Bool) (hinh : ∀ t b, inh t = some b → b = t.isInhabited)
    (rec : Ty → Option (List (Offset × Size))) (hrec : ∀ t bs, rec t = some bs → bs = t.usedBytes T)
    (vs : List (Int × Variant)) (res : List (Offset × Size))
    (h : enumVariantsUsedBytesFuel? inh rec vs = some res) :
    res = MiniRust.enumVariantsUsedBytes T vs := by
  induction vs generalizing res with
  | nil =>
    simp [enumVariantsUsedBytesFuel?] at h
    subst h; unfold MiniRust.enumVariantsUsedBytes; rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, ⟨vty, vtagger⟩⟩
    simp only [enumVariantsUsedBytesFuel?] at h
    unfold MiniRust.enumVariantsUsedBytes
    cases hi : inh vty with
    | none => simp [hi] at h
    | some b =>
      have hb := hinh vty b hi
      cases b <;> simp only [hi] at h
      · simp [← hb, ih res h]
      · cases h1 : rec vty <;> cases h2 : enumVariantsUsedBytesFuel? inh rec tl <;> simp [h1, h2] at h
        rename_i vb rb; subst h; simp [← hb, hrec vty vb h1, ih rb h2]

theorem tyUsedBytesFuel?_sound (T : Type) [Target T] (fuel : Nat) (ty : Ty)
    (res : List (Offset × Size)) (h : tyUsedBytesFuel? T fuel ty = some res) :
    res = ty.usedBytes T := by
  induction fuel generalizing ty res with
  | zero => simp [tyUsedBytesFuel?] at h
  | succ fuel ih =>
    cases ty with
    | Bool | Int _ | Ptr _ | Union _ _ _ _ | Slice _ | TraitObject _ =>
      simp only [tyUsedBytesFuel?, Option.some.injEq] at h
      subst h; unfold Ty.usedBytes; rfl
    | PatternedPrim inner _ =>
      simp only [tyUsedBytesFuel?] at h
      conv => rhs; unfold Ty.usedBytes
      exact ih inner res h
    | Tuple flds _ unsized =>
      simp only [tyUsedBytesFuel?] at h
      unfold Ty.usedBytes
      cases hu : unsized.isNone <;> simp [hu] at h
      · subst h; rfl
      · exact tupleFieldsUsedBytesFuel?_sound T _ ih flds res h
    | Array elem count =>
      simp only [tyUsedBytesFuel?] at h
      conv => rhs; unfold Ty.usedBytes
      cases he : tyUsedBytesFuel? T fuel elem with
      | none => simp [he] at h
      | some ebytes =>
        simp only [he, Option.some.injEq] at h
        subst h; rw [← ih elem ebytes he]
        cases elem.layout? T with
        | none => rfl
        | some l => cases l <;> rfl
    | Enum variants _ _ _ _ =>
      cases variants with | mk entries =>
      simp only [tyUsedBytesFuel?] at h
      unfold Ty.usedBytes
      exact enumVariantsUsedBytesFuel?_sound T _ (tyIsInhabitedFuel?_sound fuel) _ ih entries res h

def tupleFieldsValidScalarsFuel? (rec : Ty → Option ScalarEnv) :
    List (Offset × Ty) → Option ScalarEnv
  | [] => some []
  | (off, fty) :: fs =>
    match rec fty, tupleFieldsValidScalarsFuel? rec fs with
    | some fs1, some fs2 => some (MiniRust.shiftScalars off fs1 ++ fs2)
    | _, _ => none

def enumVariantsValidScalarsFuel?
    (inh : Ty → Option Bool) (rec : Ty → Option ScalarEnv) :
    List (Int × Variant) → Option (List ScalarEnv)
  | [] => some []
  | (_, ⟨vty, vtagger⟩) :: vs =>
    match inh vty with
    | none => none
    | some true =>
      match rec vty, enumVariantsValidScalarsFuel? inh rec vs with
      | some vs1, some rest => some (variantValidScalarsFast vs1 vtagger :: rest)
      | _, _ => none
    | some false =>
      enumVariantsValidScalarsFuel? inh rec vs

def tyValidScalarsFuel? (T : Type) [Target T] : Nat → Ty → Option ScalarEnv
  | 0, _ => none
  | fuel + 1, ty =>
    match ty with
    | .Bool => some [((Size.ZERO, Size.fromBytesConst 1), [(0, 2)])]
    | .Int ity =>
      some (if 0 < ity.size.raw then [((Size.ZERO, ity.size), [(0, MiniRust.intMod ity.size)])] else [])
    | .Ptr ptr_type =>
      let psz := Target.ptrSize T
      some (if 0 < psz.raw then
        let thinIvs :=
          if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, MiniRust.intMod psz)]
          else [(0, MiniRust.intMod psz)]
        if ptr_type.metaKind == .None then [((Size.ZERO, psz), thinIvs)]
        else [((Size.ZERO, psz), thinIvs), ((psz, psz), [(0, MiniRust.intMod psz)])]
      else [])
    | .PatternedPrim inner pat =>
      match inner, pat with
      | .Int ity, .PatternedInt niches =>
        some (if 0 < ity.size.raw then
          [((Size.ZERO, ity.size),
            toUnsignedIvsFast ity (subtractIvsFast [MiniRust.intTypeBounds ity] niches))]
        else [])
      | .Ptr a, .PatternedPtrNonNull =>
        let psz := Target.ptrSize T
        if 0 < psz.raw then
          match tyValidScalarsFuel? T fuel (.Ptr a) with
          | none => none
          | some ptrScalars =>
            some (((Size.ZERO, psz), [(1, MiniRust.intMod psz)]) ::
              ptrScalars.filter (fun (k, _) => k != (Size.ZERO, psz)))
        else some []
      | inner', _ => tyValidScalarsFuel? T fuel inner'
    | .Tuple flds _ unsized =>
      if unsized.isNone then
        tupleFieldsValidScalarsFuel? (tyValidScalarsFuel? T fuel) flds
      else
        some []
    | .Array elem count =>
      match tyValidScalarsFuel? T fuel elem with
      | none => none
      | some escalars =>
        some (if escalars.isEmpty || count ≤ 0 then []
          else match elem.layout? T with
            | some (.Sized esz _) =>
              (List.range count.toNat).flatMap (fun i => MiniRust.shiftScalars ⟨i * esz.raw⟩ escalars)
            | _ => [])
    | .Union _ _ _ _ | .Slice _ | .TraitObject _ => some []
    | .Enum ⟨entries⟩ _ _ _ _ =>
      match enumVariantsValidScalarsFuel? (tyIsInhabitedFuel? fuel) (tyValidScalarsFuel? T fuel) entries with
      | none => none
      | some envs => some (mergeScalarEnvListFast envs)

private theorem tupleFieldsValidScalarsFuel?_sound (T : Type) [Target T]
    (rec : Ty → Option ScalarEnv) (hrec : ∀ t vs, rec t = some vs → vs = t.validScalars T)
    (fs : List (Offset × Ty)) (res : ScalarEnv) (h : tupleFieldsValidScalarsFuel? rec fs = some res) :
    res = MiniRust.tupleFieldsValidScalars T fs := by
  induction fs generalizing res with
  | nil =>
    simp [tupleFieldsValidScalarsFuel?] at h
    subst h; unfold MiniRust.tupleFieldsValidScalars; rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, fty⟩
    simp only [tupleFieldsValidScalarsFuel?] at h
    unfold MiniRust.tupleFieldsValidScalars
    cases h1 : rec fty <;> cases h2 : tupleFieldsValidScalarsFuel? rec tl <;> simp [h1, h2] at h
    rename_i fs1 fs2; subst h; rw [hrec fty fs1 h1, ih fs2 h2]

private theorem enumVariantsValidScalarsFuel?_sound (T : Type) [Target T]
    (inh : Ty → Option Bool) (hinh : ∀ t b, inh t = some b → b = t.isInhabited)
    (rec : Ty → Option ScalarEnv) (hrec : ∀ t vs, rec t = some vs → vs = t.validScalars T)
    (vs : List (Int × Variant)) (res : List ScalarEnv)
    (h : enumVariantsValidScalarsFuel? inh rec vs = some res) :
    res = MiniRust.enumVariantsValidScalars T vs := by
  induction vs generalizing res with
  | nil =>
    simp [enumVariantsValidScalarsFuel?] at h
    subst h; unfold MiniRust.enumVariantsValidScalars; rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, ⟨vty, vtagger⟩⟩
    simp only [enumVariantsValidScalarsFuel?] at h
    unfold MiniRust.enumVariantsValidScalars
    cases hi : inh vty with
    | none => simp [hi] at h
    | some b =>
      have hb := hinh vty b hi
      cases b <;> simp only [hi] at h
      · simp [← hb, ih res h]
      · cases h1 : rec vty <;> cases h2 : enumVariantsValidScalarsFuel? inh rec tl <;> simp [h1, h2] at h
        rename_i vs1 rest; subst h; simp [← hb, hrec vty vs1 h1, ih rest h2]

theorem tyValidScalarsFuel?_sound (T : Type) [Target T] (fuel : Nat) (ty : Ty)
    (res : ScalarEnv) (h : tyValidScalarsFuel? T fuel ty = some res) :
    res = ty.validScalars T := by
  induction fuel generalizing ty res with
  | zero => simp [tyValidScalarsFuel?] at h
  | succ fuel ih =>
    cases ty with
    | Bool | Int _ | Ptr _ | Union _ _ _ _ | Slice _ | TraitObject _ =>
      simp only [tyValidScalarsFuel?, Option.some.injEq] at h
      subst h; unfold Ty.validScalars; rfl
    | PatternedPrim inner pat =>
      simp only [tyValidScalarsFuel?] at h
      conv => rhs; unfold Ty.validScalars
      cases inner <;> cases pat <;> try (exact ih _ res h)
      · simp only [Option.some.injEq] at h; subst h; simp
      · rename_i a
        by_cases hp : 0 < (Target.ptrSize T).raw
        · simp only [hp, ↓reduceIte] at h ⊢
          cases hptr : tyValidScalarsFuel? T fuel (.Ptr a) with
          | none => simp [hptr] at h
          | some ptrScalars =>
            simp only [hptr, Option.some.injEq] at h
            subst h; rw [ih (.Ptr a) ptrScalars hptr]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h ⊢; exact h.symm
    | Tuple flds _ unsized =>
      simp only [tyValidScalarsFuel?] at h
      unfold Ty.validScalars
      cases hu : unsized.isNone <;> simp [hu] at h
      · subst h; rfl
      · exact tupleFieldsValidScalarsFuel?_sound T _ ih flds res h
    | Array elem count =>
      simp only [tyValidScalarsFuel?] at h
      conv => rhs; unfold Ty.validScalars
      cases he : tyValidScalarsFuel? T fuel elem with
      | none => simp [he] at h
      | some escalars =>
        simp only [he, Option.some.injEq] at h
        subst h; rw [← ih elem escalars he]
        cases elem.layout? T with
        | none => rfl
        | some l => cases l <;> rfl
    | Enum variants _ _ _ _ =>
      cases variants with | mk entries =>
      simp only [tyValidScalarsFuel?] at h
      unfold Ty.validScalars
      cases he : enumVariantsValidScalarsFuel? (tyIsInhabitedFuel? fuel) (tyValidScalarsFuel? T fuel) entries with
      | none => simp [he] at h
      | some envs =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [enumVariantsValidScalarsFuel?_sound T _ (tyIsInhabitedFuel?_sound fuel) _ ih entries envs he]

/-! ### Fuel-Bounded Discriminator & Enum Galois Checks -/

def checkDiscrChildrenCompleteFuel (rec : ScalarEnv → Discriminator → Bool)
    (env : ScalarEnv) (off : Offset) (vty : IntType) (uivs : List Interval) :
    List ((Int × Int) × Discriminator) → Bool
  | [] => true
  | ((s, e), child) :: rest =>
    let brUivs := interIvsFast uivs (toUnsignedIvsFast vty [(s, e)])
    (if !brUivs.isEmpty then rec (MiniRust.setScalar env (off, vty.size) brUivs) child else true) &&
    checkDiscrChildrenCompleteFuel rec env off vty uivs rest

def checkDiscrCompleteFuel : Nat → Int → ScalarEnv → Discriminator → Bool
  | 0, _, _, _ => false
  | fuel + 1, expected, env, disc =>
    match disc with
    | .Known val => val == expected
    | .Invalid => false
    | .Branch off vty fb ⟨entries⟩ =>
      match MiniRust.lookupScalar env (off, vty.size) with
      | none => false
      | some uivs =>
        checkDiscrChildrenCompleteFuel (checkDiscrCompleteFuel fuel expected) env off vty uivs entries &&
        let fbUivs := subtractIvsFast uivs (toUnsignedIvsFast vty (entries.map Prod.fst))
        if !fbUivs.isEmpty then
          checkDiscrCompleteFuel fuel expected (MiniRust.setScalar env (off, vty.size) fbUivs) fb
        else true

private theorem checkDiscrChildrenCompleteFuel_sound (expected : Int)
    (rec : ScalarEnv → Discriminator → Bool)
    (hrec : ∀ env d, rec env d = true → MiniRust.checkDiscrComplete expected env d = .ok ())
    (env : ScalarEnv) (off : Offset) (vty : IntType) (uivs : List Interval)
    (entries : List ((Int × Int) × Discriminator))
    (h : checkDiscrChildrenCompleteFuel rec env off vty uivs entries = true) :
    MiniRust.checkDiscrChildrenComplete expected env off vty uivs entries = .ok () := by
  induction entries with
  | nil => unfold MiniRust.checkDiscrChildrenComplete; rfl
  | cons hd rest ih =>
    rcases hd with ⟨⟨s, e⟩, child⟩
    simp only [checkDiscrChildrenCompleteFuel, Bool.and_eq_true] at h
    unfold MiniRust.checkDiscrChildrenComplete
    simp only [interIvsFast_eq, toUnsignedIvsFast_eq] at h
    cases hne : (!(MiniRust.interIvs uivs (MiniRust.toUnsignedIvs vty [(s, e)])).isEmpty)
    · simp [hne, ih h.2]
    · simp only [hne, ↓reduceIte] at h
      simp [hne, hrec _ _ h.1, bind, Except.bind, ih h.2]

private theorem checkDiscrCompleteFuel_sound (fuel : Nat) (expected : Int)
    (env : ScalarEnv) (disc : Discriminator)
    (h : checkDiscrCompleteFuel fuel expected env disc = true) :
    MiniRust.checkDiscrComplete expected env disc = .ok () := by
  induction fuel generalizing env disc with
  | zero => simp [checkDiscrCompleteFuel] at h
  | succ fuel ih =>
    cases disc with
    | Known val =>
      simp only [checkDiscrCompleteFuel] at h
      unfold MiniRust.checkDiscrComplete
      exact ensureWfPure_ok h
    | Invalid =>
      simp [checkDiscrCompleteFuel] at h
    | Branch off vty fb children =>
      cases children with | mk entries =>
      simp only [checkDiscrCompleteFuel] at h
      unfold MiniRust.checkDiscrComplete
      cases hlu : MiniRust.lookupScalar env (off, vty.size) with
      | none => simp [hlu] at h
      | some uivs =>
        simp only [hlu, Bool.and_eq_true, subtractIvsFast_eq, toUnsignedIvsFast_eq] at h
        have hch := checkDiscrChildrenCompleteFuel_sound expected _ ih env off vty uivs entries h.1
        simp only [hch, bind, Except.bind]
        have hfb := h.2
        cases hne : (!(MiniRust.subtractIvs uivs (MiniRust.toUnsignedIvs vty (entries.map Prod.fst))).isEmpty)
        · simp [pure, Except.pure]
        · simp only [hne, ↓reduceIte] at hfb
          simp [ih _ _ hfb]

def checkDiscrChildrenTagsLeDefinedFuel (rec : ScalarEnv → Discriminator → Bool)
    (env : ScalarEnv) (off : Offset) (vty : IntType) (uivs : List Interval) :
    List ((Int × Int) × Discriminator) → Bool
  | [] => true
  | ((s, e), child) :: rest =>
    let brUivs := interIvsFast uivs (toUnsignedIvsFast vty [(s, e)])
    (if !brUivs.isEmpty then rec (MiniRust.setScalar env (off, vty.size) brUivs) child else true) &&
    checkDiscrChildrenTagsLeDefinedFuel rec env off vty uivs rest

def checkDiscrTagsLeDefinedFuel : Nat → SpecMap Int Variant → ScalarEnv → Discriminator → Bool
  | 0, _, _, _ => false
  | fuel + 1, variants, env, disc =>
    match disc with
    | .Known val =>
      match variants.get val with
      | none => false
      | some var =>
        var.tagger.entries.all fun (off, (ity, v)) =>
          match MiniRust.lookupScalar env (off, ity.size) with
          | none => false
          | some uivs => ivsSubsetFast uivs (toUnsignedIvsFast ity [(v, v + 1)])
    | .Invalid => true
    | .Branch off vty fb ⟨entries⟩ =>
      let uivs := (MiniRust.lookupScalar env (off, vty.size)).getD (MiniRust.fullUnsignedIvs vty.size)
      checkDiscrChildrenTagsLeDefinedFuel (checkDiscrTagsLeDefinedFuel fuel variants) env off vty uivs entries &&
      let fbUivs := subtractIvsFast uivs (toUnsignedIvsFast vty (entries.map Prod.fst))
      if !fbUivs.isEmpty then
        checkDiscrTagsLeDefinedFuel fuel variants (MiniRust.setScalar env (off, vty.size) fbUivs) fb
      else true

private theorem checkDiscrChildrenTagsLeDefinedFuel_sound (variants : SpecMap Int Variant)
    (rec : ScalarEnv → Discriminator → Bool)
    (hrec : ∀ env d, rec env d = true → MiniRust.checkDiscrTagsLeDefined variants env d = .ok ())
    (env : ScalarEnv) (off : Offset) (vty : IntType) (uivs : List Interval)
    (entries : List ((Int × Int) × Discriminator))
    (h : checkDiscrChildrenTagsLeDefinedFuel rec env off vty uivs entries = true) :
    MiniRust.checkDiscrChildrenTagsLeDefined variants env off vty uivs entries = .ok () := by
  induction entries with
  | nil => unfold MiniRust.checkDiscrChildrenTagsLeDefined; rfl
  | cons hd rest ih =>
    rcases hd with ⟨⟨s, e⟩, child⟩
    simp only [checkDiscrChildrenTagsLeDefinedFuel, Bool.and_eq_true] at h
    unfold MiniRust.checkDiscrChildrenTagsLeDefined
    simp only [interIvsFast_eq, toUnsignedIvsFast_eq] at h
    cases hne : (!(MiniRust.interIvs uivs (MiniRust.toUnsignedIvs vty [(s, e)])).isEmpty)
    · simp [hne, ih h.2]
    · simp only [hne, ↓reduceIte] at h
      simp [hne, hrec _ _ h.1, bind, Except.bind, ih h.2]

private theorem checkDiscrTagsLeDefinedFuel_sound (fuel : Nat) (variants : SpecMap Int Variant)
    (env : ScalarEnv) (disc : Discriminator)
    (h : checkDiscrTagsLeDefinedFuel fuel variants env disc = true) :
    MiniRust.checkDiscrTagsLeDefined variants env disc = .ok () := by
  induction fuel generalizing env disc with
  | zero => simp [checkDiscrTagsLeDefinedFuel] at h
  | succ fuel ih =>
    cases disc with
    | Known val =>
      simp only [checkDiscrTagsLeDefinedFuel] at h
      unfold MiniRust.checkDiscrTagsLeDefined
      cases hvar : variants.get val with
      | none => simp [hvar] at h
      | some var =>
        simp only [hvar, List.all_eq_true] at h ⊢
        rw [forIn_wfM_unit_ok var.tagger.entries]
        · rfl
        · rintro ⟨off, ity, v⟩ hmem
          have he := h (off, (ity, v)) hmem
          dsimp only [] at he ⊢
          cases hlu : MiniRust.lookupScalar env (off, ity.size) with
          | none => simp [hlu] at he
          | some uivs =>
            simp only [hlu, ivsSubsetFast_eq, toUnsignedIvsFast_eq] at he
            simp [ensureWfPure_ok he, bind, Except.bind, pure, Except.pure]
    | Invalid =>
      unfold MiniRust.checkDiscrTagsLeDefined; rfl
    | Branch off vty fb children =>
      cases children with | mk entries =>
      simp only [checkDiscrTagsLeDefinedFuel, Bool.and_eq_true, subtractIvsFast_eq,
        toUnsignedIvsFast_eq] at h
      unfold MiniRust.checkDiscrTagsLeDefined
      have hch := checkDiscrChildrenTagsLeDefinedFuel_sound variants _ ih env off vty _ entries h.1
      simp only [hch, bind, Except.bind]
      have hfb := h.2
      cases hne : (!(MiniRust.subtractIvs
          ((MiniRust.lookupScalar env (off, vty.size)).getD (MiniRust.fullUnsignedIvs vty.size))
          (MiniRust.toUnsignedIvs vty (entries.map Prod.fst))).isEmpty)
      · simp [pure, Except.pure]
      · simp only [hne, ↓reduceIte] at hfb
        simp [ih _ _ hfb]

def checkEnumVariantsLocalGaloisWfFuel (T : Type) [Target T] (fuel : Nat) (disc : Discriminator) :
    List (Int × Variant) → Bool
  | [] => true
  | (d, ⟨vty, vtagger⟩) :: rest =>
    match tyUsedBytesFuel? T fuel vty, tyIsInhabitedFuel? fuel vty with
    | some ubytes, some inh =>
      (MiniRust.checkTaggerDisjointAux vtagger.entries ubytes).isOk &&
      (if inh then
        match tyValidScalarsFuel? T fuel vty with
        | none => false
        | some vscalars =>
          checkDiscrCompleteFuel fuel d (variantValidScalarsFast vscalars vtagger) disc
      else true) &&
      checkEnumVariantsLocalGaloisWfFuel T fuel disc rest
    | _, _ => false

private theorem checkEnumVariantsLocalGaloisWfFuel_sound (T : Type) [Target T]
    (fuel : Nat) (disc : Discriminator) (entries : List (Int × Variant))
    (h : checkEnumVariantsLocalGaloisWfFuel T fuel disc entries = true) :
    MiniRust.checkEnumVariantsLocalGaloisWf T disc entries = .ok () := by
  induction entries with
  | nil => unfold MiniRust.checkEnumVariantsLocalGaloisWf; rfl
  | cons hd rest ih =>
    rcases hd with ⟨d, ⟨vty, vtagger⟩⟩
    simp only [checkEnumVariantsLocalGaloisWfFuel] at h
    unfold MiniRust.checkEnumVariantsLocalGaloisWf
    cases hub : tyUsedBytesFuel? T fuel vty with
    | none => simp [hub] at h
    | some ubytes =>
      cases hinh : tyIsInhabitedFuel? fuel vty with
      | none => simp [hub, hinh] at h
      | some inh =>
        simp only [hub, hinh, Bool.and_eq_true] at h
        rw [← tyUsedBytesFuel?_sound T fuel vty ubytes hub,
            ← tyIsInhabitedFuel?_sound fuel vty inh hinh]
        simp only [wfM_ok_of_isOk h.1.1, bind, Except.bind]
        cases inh
        · simp [ih h.2]
        · have hdc := h.1.2
          simp only [↓reduceIte] at hdc
          cases hvs : tyValidScalarsFuel? T fuel vty with
          | none => simp [hvs] at hdc
          | some vscalars =>
            simp only [hvs] at hdc
            rw [← tyValidScalarsFuel?_sound T fuel vty vscalars hvs, ← variantValidScalarsFast_eq]
            rw [checkDiscrCompleteFuel_sound fuel d _ disc hdc]
            exact ih h.2

/-! ### Fuel-Bounded `Ty.checkWf`, `ValueExpr.checkWf`, `PlaceExpr.checkWf` -/

private theorem sortByKey_map_eq {A B K : Type} [Ord K] (g : A → B)
    (fB : B → K) (fA : A → K) (hf : ∀ a, fB (g a) = fA a) (xs : List A) :
    SpecList.sortByKey (xs.map g) fB = (SpecList.sortByKey xs fA).map g := by
  unfold SpecList.sortByKey
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    generalize List.foldr _ [] rest = ys
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      dsimp only [List.map]
      change (if compare (fB (g x)) (fB (g y)) == .gt then _ else _) =
        List.map g (if compare (fA x) (fA y) == .gt then _ else _)
      rw [hf x, hf y]
      split
      · simp only [List.map_cons, ihy]
      · rfl

private theorem attachTupleFieldsWf_eq_map (T : Type) [Target T] (prog : Program)
    (fs : List (Offset × Ty)) :
    Ty.attachTupleFieldsWf T prog fs =
      fs.map (fun (off, ty) => (off, ty, Ty.checkWf T prog ty)) := by
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, ty⟩
    rw [Ty.attachTupleFieldsWf.eq_def]
    simp only [List.map_cons, ih]

def checkTyLayoutWfBool (T : Type) [Target T] (prog : Program) (self : Ty) : Bool :=
  match self.layout? T with
  | none => false
  | some layout =>
    (layout.checkWf T prog).isOk &&
    layout.checkAligned.isOk &&
    (layout.metaKind == self.metaKind)

def tupleFieldStep (T : Type) [Target T] (rec : Ty → Bool)
    (lastEnd : Size) (fld : Offset × Ty) : Option Size :=
  let (offset, ty) := fld
  if rec ty && decide (offset ≥ lastEnd) then
    match ty.layout? T with
    | some (.Sized sz _) => some (offset + sz)
    | _ => none
  else none

def unionChunkStep (lastEnd : Size) (chunk : Offset × Size) : Option Size :=
  let (offset, csize) := chunk
  if decide (offset ≥ lastEnd) then some (offset + csize) else none

def checkTyWfAux (T : Type) [Target T] (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, self =>
    match self with
    | .Int int_type =>
      int_type.checkWf.isOk && checkTyLayoutWfBool T prog self
    | .Bool =>
      checkTyLayoutWfBool T prog self
    | .Ptr ptr_type =>
      (ptr_type.checkWf T prog).isOk && checkTyLayoutWfBool T prog self
    | .PatternedPrim ty pat =>
      checkTyWfAux T prog fuel ty &&
      (match ty, pat with
        | .Int int_ty, .PatternedInt niches =>
          niches.all fun (start, «end») =>
            decide (start < «end») && int_ty.canRepresent start && int_ty.canRepresent («end» - 1)
        | .Ptr (.Raw _), .PatternedPtrNonNull => true
        | _, _ => false) &&
      checkTyLayoutWfBool T prog self
    | .Tuple sized_fields sized_head_layout unsized_field =>
      let sorted := SpecList.sortByKey sized_fields fun (offset, ty) =>
        let sz := match ty.layout? T with
          | some (.Sized sz _) => sz
          | _ => Size.ZERO
        (offset, sz)
      match sorted.foldlM (tupleFieldStep T (checkTyWfAux T prog fuel)) Size.ZERO with
      | none => false
      | some last_end =>
        (match unsized_field with
          | none => true
          | some uf =>
            checkTyWfAux T prog fuel uf &&
            match uf.layout? T with
            | some u_lay => !u_lay.isSized
            | none => false) &&
        (sized_head_layout.checkWf T).isOk &&
        decide (sized_head_layout.«end» ≥ last_end) &&
        (if sized_head_layout.packed_align.isSome then unsized_field.isSome else true) &&
        checkTyLayoutWfBool T prog self
    | .Array elem count =>
      decide (count ≥ 0) &&
      checkTyWfAux T prog fuel elem &&
      (match elem.layout? T with | some (.Sized _ _) => true | _ => false) &&
      checkTyLayoutWfBool T prog self
    | .Slice elem =>
      checkTyWfAux T prog fuel elem &&
      (match elem.layout? T with | some (.Sized _ _) => true | _ => false) &&
      checkTyLayoutWfBool T prog self
    | .Union fields chunks size _ =>
      (fields.all fun (offset, ty) =>
        checkTyWfAux T prog fuel ty &&
        match ty.layout? T with
        | some (.Sized sz _) => decide (size ≥ offset + sz)
        | _ => false) &&
      (match chunks.foldlM unionChunkStep Size.ZERO with
        | some last_end => decide (size ≥ last_end)
        | none => false) &&
      checkTyLayoutWfBool T prog self
    | .Enum ⟨variantEntries⟩ discriminant_ty discriminator size align =>
      discriminant_ty.checkWf.isOk &&
      (variantEntries.all fun (discriminant, ⟨vty, vtagger⟩) =>
        discriminant_ty.canRepresent discriminant &&
        checkTyWfAux T prog fuel vty &&
        (match vty.layout? T with
          | some (.Sized var_size var_align) => var_size == size && decide (var_align ≤ align)
          | _ => false) &&
        (vtagger.entries.all fun (offset, (value_type, value)) =>
          value_type.checkWf.isOk &&
          value_type.canRepresent value &&
          decide (offset + value_type.size ≤ size))) &&
      (discriminator.checkWf size ⟨variantEntries⟩).isOk &&
      checkEnumVariantsLocalGaloisWfFuel T fuel discriminator variantEntries &&
      checkDiscrTagsLeDefinedFuel fuel ⟨variantEntries⟩ [] discriminator &&
      checkTyLayoutWfBool T prog self
    | .TraitObject trait_name =>
      prog.traits.containsKey trait_name &&
      checkTyLayoutWfBool T prog self

def checkTyWfFuel (T : Type) [Target T] (prog : Program) (ty : Ty) (fuel : Nat := 128) : Bool :=
  checkTyWfAux T prog fuel ty

private theorem checkUnionFieldsWf_of_all (T : Type) [Target T] (prog : Program)
    (rec : Ty → Bool) (hrec : ∀ ty, rec ty = true → Ty.checkWf T prog ty = .ok ())
    (fields : List (Offset × Ty)) (size : Size)
    (h : (fields.all fun (offset, ty) =>
      rec ty &&
      match ty.layout? T with
      | some (.Sized sz _) => decide (size ≥ offset + sz)
      | _ => false) = true) :
    Ty.checkUnionFieldsWf T prog fields size = .ok () := by
  induction fields with
  | nil => rw [Ty.checkUnionFieldsWf.eq_def]
  | cons hd rest ih =>
    rcases hd with ⟨offset, ty⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [Ty.checkUnionFieldsWf.eq_def]
    dsimp only []
    rw [hrec ty h.1.1]
    cases hlay : ty.layout? T with
    | none => simp [hlay] at h
    | some lay =>
      cases lay with
      | Sized sz al =>
        simp only [hlay] at h
        simp [ensureWfPure_ok h.1.2, bind, Except.bind, ih h.2]
      | _ => simp [hlay] at h

private theorem checkEnumVariantsWf_of_all (T : Type) [Target T] (prog : Program)
    (rec : Ty → Bool) (hrec : ∀ ty, rec ty = true → Ty.checkWf T prog ty = .ok ())
    (entries : List (Int × Variant)) (discriminant_ty : IntType) (size : Size) (align : Align)
    (h : (entries.all fun (discriminant, ⟨vty, vtagger⟩) =>
      discriminant_ty.canRepresent discriminant &&
      rec vty &&
      (match vty.layout? T with
        | some (.Sized var_size var_align) => var_size == size && decide (var_align ≤ align)
        | _ => false) &&
      (vtagger.entries.all fun (offset, (value_type, value)) =>
        value_type.checkWf.isOk &&
        value_type.canRepresent value &&
        decide (offset + value_type.size ≤ size))) = true) :
    Ty.checkEnumVariantsWf T prog entries discriminant_ty size align = .ok () := by
  induction entries with
  | nil => rw [Ty.checkEnumVariantsWf.eq_def]
  | cons hd rest ih =>
    rcases hd with ⟨discriminant, ⟨vty, vtagger⟩⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hdisc, hvty⟩, hlayCond⟩, htag⟩, hrest⟩
    rw [Ty.checkEnumVariantsWf.eq_def]
    dsimp only []
    simp only [ensureWfPure_ok hdisc, bind, Except.bind]
    have hvar : Ty.checkVariantWf T prog ⟨vty, vtagger⟩ size align = .ok () := by
      rw [Ty.checkVariantWf.eq_def]
      dsimp only []
      rw [hrec vty hvty]
      cases hlay : vty.layout? T with
      | none => simp [hlay] at hlayCond
      | some lay =>
        cases lay with
        | Sized var_size var_align =>
          simp only [hlay, Bool.and_eq_true] at hlayCond
          simp only [bind, Except.bind, ensureWfPure_ok hlayCond.1,
            ensureWfPure_ok hlayCond.2]
          simp only [List.all_eq_true] at htag
          rw [forIn_wfM_unit_ok vtagger.entries]
          · rfl
          · rintro ⟨offset, value_type, value⟩ hmem
            have ht := htag (offset, (value_type, value)) hmem
            simp only [Bool.and_eq_true] at ht
            simp [wfM_ok_of_isOk ht.1.1, ensureWfPure_ok ht.1.2, ensureWfPure_ok ht.2,
              pure, Except.pure]
        | _ => simp [hlay] at hlayCond
    simp [hvar, ih hrest]

private theorem checkTyWfAux_sound (T : Type) [Target T] (prog : Program)
    (fuel : Nat) (ty : Ty) (h : checkTyWfAux T prog fuel ty = true) :
    ty.checkWf T prog = .ok () := by
  induction fuel generalizing ty with
  | zero => simp [checkTyWfAux] at h
  | succ fuel ih =>
    have closeLayout : ∀ (self : Ty), checkTyLayoutWfBool T prog self = true →
        ∃ layout, self.layout? T = some layout ∧
          (do
            layout.checkWf T prog
            layout.checkAligned
            ensureWfPure (layout.metaKind == self.metaKind)
              "Type::meta_kind() must match the Type::layout()'s kind") = .ok () := by
      intro self hlay
      unfold checkTyLayoutWfBool at hlay
      cases hl : self.layout? T with
      | none => simp [hl] at hlay
      | some layout =>
        simp only [hl, Bool.and_eq_true] at hlay
        exact ⟨layout, rfl, by
          simp [wfM_ok_of_isOk hlay.1.1, wfM_ok_of_isOk hlay.1.2,
            ensureWfPure_ok hlay.2, bind, Except.bind]⟩
    cases ty with
    | Int int_type =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rw [Ty.checkWf.eq_def]; dsimp only []
      simp only [wfM_ok_of_isOk h.1, bind, Except.bind]
      rcases closeLayout _ h.2 with ⟨layout, hl, hok⟩
      conv => lhs; whnf
      simp only [hl]; exact hok
    | Bool =>
      simp only [checkTyWfAux] at h
      rw [Ty.checkWf.eq_def]; dsimp only []
      rcases closeLayout _ h with ⟨layout, hl, hok⟩
      conv => lhs; whnf
      dsimp only [Ty.layout?] at hl
      cases hl
      exact hok
    | Ptr ptr_type =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rw [Ty.checkWf.eq_def]; dsimp only []
      simp only [wfM_ok_of_isOk h.1, bind, Except.bind]
      rcases closeLayout _ h.2 with ⟨layout, hl, hok⟩
      conv => lhs; whnf
      simp only [hl]; exact hok
    | PatternedPrim inner pat =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rcases h with ⟨⟨hinner, hpat⟩, hlay⟩
      rw [Ty.checkWf.eq_def]; dsimp only []
      simp only [ih inner hinner, bind, Except.bind]
      cases inner with
      | Int int_ty =>
        cases pat with
        | PatternedInt niches =>
          simp only [List.all_eq_true] at hpat
          dsimp only []
          rw [forIn_wfM_unit_ok niches]
          · dsimp only []
            rcases closeLayout _ hlay with ⟨layout, hl, hok⟩
            conv => lhs; whnf
            simp only [hl]; exact hok
          · rintro ⟨s, e⟩ hmem
            have hn := hpat (s, e) hmem
            simp only [Bool.and_eq_true] at hn
            simp [ensureWfPure_ok hn.1.1, ensureWfPure_ok hn.1.2, ensureWfPure_ok hn.2,
              pure, Except.pure]
        | PatternedPtrNonNull => simp at hpat
      | Ptr ptr_ty =>
        cases ptr_ty <;> cases pat <;> try (simp at hpat; done)
        dsimp only [bind, Except.bind]
        rcases closeLayout _ hlay with ⟨layout, hl, hok⟩
        conv => lhs; whnf
        simp only [hl]; exact hok
      | _ => simp at hpat
    | Tuple sized_fields sized_head_layout unsized_field =>
      simp only [checkTyWfAux] at h
      cases hsorted : (SpecList.sortByKey sized_fields fun (offset, ty) =>
          let sz := match ty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO
          (offset, sz)).foldlM (tupleFieldStep T (checkTyWfAux T prog fuel)) Size.ZERO with
      | none => simp [hsorted] at h
      | some last_end =>
        simp only [hsorted, Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨⟨huf, hhead⟩, hend⟩, hpack⟩, hlay⟩
        have hunsized : Ty.checkUnsizedFieldWf T prog unsized_field = .ok () := by
          rw [Ty.checkUnsizedFieldWf.eq_def]
          cases unsized_field with
          | none => rfl
          | some uf =>
            simp only [Bool.and_eq_true] at huf
            dsimp only []
            rw [ih uf huf.1]
            cases hul : uf.layout? T with
            | none => simp [hul] at huf
            | some u_lay =>
              simp only [hul] at huf
              simp [ensureWfPure_ok huf.2, bind, Except.bind]
        rw [Ty.checkWf.eq_def]; dsimp only []
        rw [attachTupleFieldsWf_eq_map,
          sortByKey_map_eq _ _ (fun (offset, ty) =>
            let sz := match ty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO
            (offset, sz)) (fun ⟨_, _⟩ => rfl)]
        rw [forIn_wfM_map_ok _ _ Size.ZERO _ (tupleFieldStep T (checkTyWfAux T prog fuel)) last_end hsorted]
        · simp only [bind, Except.bind, hunsized, wfM_ok_of_isOk hhead, ensureWfPure_ok hend]
          cases hp : sized_head_layout.packed_align.isSome <;>
            simp only [hp, ↓reduceIte, Bool.false_eq_true] at hpack ⊢
          all_goals
            try simp only [ensureWfPure_ok hpack]
            rcases closeLayout _ hlay with ⟨layout, hl, hok⟩
            conv => lhs; whnf
            simp only [hl]; exact hok
        · rintro ⟨off, fty⟩ s s' _ hnext
          unfold tupleFieldStep at hnext
          dsimp only [] at hnext ⊢
          by_cases hc : (checkTyWfAux T prog fuel fty && decide (off ≥ s)) = true
          · simp only [hc, ↓reduceIte] at hnext
            simp only [Bool.and_eq_true] at hc
            cases htl : fty.layout? T with
            | none => simp [htl] at hnext
            | some lay =>
              cases lay with
              | Sized sz al =>
                simp only [htl, Option.some.injEq] at hnext
                subst hnext
                simp [ih fty hc.1, ensureWfPure_ok hc.2, bind, Except.bind, pure, Except.pure]
              | _ => simp [htl] at hnext
          · simp [hc] at hnext
    | Array elem count =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hcnt, helem⟩, hsz⟩, hlay⟩
      rw [Ty.checkWf.eq_def]; dsimp only []
      simp only [ensureWfPure_ok hcnt, ih elem helem, bind, Except.bind]
      cases hel : elem.layout? T with
      | none => simp [hel] at hsz
      | some lay =>
        cases lay <;> simp only [hel] at hsz <;> try exact Bool.noConfusion hsz
        dsimp only []
        rcases closeLayout _ hlay with ⟨layout, hl, hok⟩
        conv => lhs; whnf
        simp only [hl]; exact hok
    | Slice elem =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rcases h with ⟨⟨helem, hsz⟩, hlay⟩
      rw [Ty.checkWf.eq_def]; dsimp only []
      simp only [ih elem helem, bind, Except.bind]
      cases hel : elem.layout? T with
      | none => simp [hel] at hsz
      | some lay =>
        cases lay <;> simp only [hel] at hsz <;> try exact Bool.noConfusion hsz
        dsimp only []
        rcases closeLayout _ hlay with ⟨layout, hl, hok⟩
        conv => lhs; whnf
        simp only [hl]; exact hok
    | Union fields chunks size align =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rcases h with ⟨⟨hfields, hchunks⟩, hlay⟩
      cases hcf : chunks.foldlM unionChunkStep Size.ZERO with
      | none => simp [hcf] at hchunks
      | some last_end =>
        simp only [hcf] at hchunks
        rw [Ty.checkWf.eq_def]; dsimp only []
        simp only [checkUnionFieldsWf_of_all T prog _ ih fields size hfields, bind, Except.bind]
        rw [forIn_wfM_ok chunks Size.ZERO _ unionChunkStep last_end hcf]
        · dsimp only []
          simp only [ensureWfPure_ok hchunks]
          rcases closeLayout _ hlay with ⟨layout, hl, hok⟩
          conv => lhs; whnf
          dsimp only [Ty.layout?] at hl
          cases hl
          exact hok
        · rintro ⟨off, csz⟩ s s' _ hnext
          unfold unionChunkStep at hnext
          dsimp only [] at hnext ⊢
          by_cases hc : decide (off ≥ s) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hnext
            subst hnext
            simp [ensureWfPure_ok hc, pure, Except.pure]
          · simp [hc] at hnext
    | Enum variants discriminant_ty discriminator size align =>
      cases variants with | mk variantEntries =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨hdt, hvars⟩, hdisc⟩, hgal⟩, htags⟩, hlay⟩
      rw [Ty.checkWf.eq_def]; dsimp only []
      simp only [wfM_ok_of_isOk hdt,
        checkEnumVariantsWf_of_all T prog _ ih variantEntries discriminant_ty size align hvars,
        wfM_ok_of_isOk hdisc,
        checkEnumVariantsLocalGaloisWfFuel_sound T fuel discriminator variantEntries hgal,
        checkDiscrTagsLeDefinedFuel_sound fuel ⟨variantEntries⟩ [] discriminator htags,
        bind, Except.bind]
      rcases closeLayout _ hlay with ⟨layout, hl, hok⟩
      conv => lhs; whnf
      dsimp only [Ty.layout?] at hl
      cases hl
      exact hok
    | TraitObject trait_name =>
      simp only [checkTyWfAux, Bool.and_eq_true] at h
      rw [Ty.checkWf.eq_def]; dsimp only []
      simp only [ensureWfPure_ok h.1, bind, Except.bind]
      rcases closeLayout _ h.2 with ⟨layout, hl, hok⟩
      conv => lhs; whnf
      dsimp only [Ty.layout?] at hl
      cases hl
      exact hok

theorem checkTyWfFuel_sound (T : Type) [Target T] (prog : Program) (ty : Ty) (fuel : Nat := 128)
    (h : checkTyWfFuel T prog ty fuel = true) :
    ty.Wf T prog := by
  simp [Ty.Wf, checkTyWfAux_sound T prog fuel ty h, Except.isOk, Except.toBool]

/-! ### Fuel-Bounded Expressions, Statements, Terminators, Functions, and Programs -/

def checkPlaceExprFuel? (locals : SpecMap LocalName Ty)
    (checkTy : Ty → Bool) (checkVal : ValueExpr → Option Ty) : Nat → PlaceExpr → Option Ty
  | 0, _ => none
  | fuel + 1, p =>
    match p with
    | .Local name => locals.get name
    | .Deref operand ty =>
      if checkTy ty then
        match checkVal operand with
        | some (.Ptr op_ptr_ty) => if op_ptr_ty.metaKind == ty.metaKind then some ty else none
        | _ => none
      else none
    | .Field root field =>
      match checkPlaceExprFuel? locals checkTy checkVal fuel root with
      | some (.Tuple sized_fields _ unsized_field) =>
        if decide (field ≥ 0) && decide (field < SpecList.len sized_fields) then
          (SpecList.get? sized_fields field).map Prod.snd
        else if field == SpecList.len sized_fields then unsized_field
        else none
      | some (.Union fields _ _ _) =>
        if decide (field ≥ 0) && decide (field < SpecList.len fields) then
          (SpecList.get? fields field).map Prod.snd
        else none
      | _ => none
    | .Index root index =>
      match checkPlaceExprFuel? locals checkTy checkVal fuel root, checkVal index with
      | some rootTy, some (.Int _) =>
        match rootTy with | .Array elem _ | .Slice elem => some elem | _ => none
      | _, _ => none
    | .Downcast root discriminant =>
      match checkPlaceExprFuel? locals checkTy checkVal fuel root with
      | some (.Enum variants _ _ _ _) => (variants.get discriminant).map Variant.ty
      | _ => none

private theorem checkPlaceExprFuel?_sound (T : Type) [Target T]
    (locals : SpecMap LocalName Ty) (prog : Program)
    (checkTy : Ty → Bool) (checkVal : ValueExpr → Option Ty)
    (hTy : ∀ ty, checkTy ty = true → ty.checkWf T prog = .ok ())
    (hVal : ∀ e t, checkVal e = some t → ValueExpr.checkWf T locals prog e = .ok t)
    (fuel : Nat) (p : PlaceExpr) (res : Ty)
    (h : checkPlaceExprFuel? locals checkTy checkVal fuel p = some res) :
    PlaceExpr.checkWf T locals prog p = .ok res := by
  induction fuel generalizing p res with
  | zero => simp [checkPlaceExprFuel?] at h
  | succ fuel ih =>
    cases p with
    | Local name =>
      rw [PlaceExpr.checkWf.eq_def]; dsimp only []
      simp only [checkPlaceExprFuel?] at h
      cases hget : locals.get name with
      | none => simp [hget] at h
      | some localTy => simp [hget] at h; subst h; rfl
    | Deref operand ty =>
      rw [PlaceExpr.checkWf.eq_def]; dsimp only []
      simp only [checkPlaceExprFuel?] at h
      by_cases hct : checkTy ty = true
      · simp only [hct, ↓reduceIte] at h
        rw [hTy ty hct]
        cases hop : checkVal operand with
        | none => simp [hop] at h
        | some opTy =>
          rw [hVal operand opTy hop]
          cases opTy with
          | Ptr op_ptr_ty =>
            simp only [hop] at h
            by_cases hmk : (op_ptr_ty.metaKind == ty.metaKind) = true
            · simp only [hmk, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp [ensureWfPure_ok hmk, bind, Except.bind, pure, Except.pure]
            · simp [hmk] at h
          | _ => simp [hop] at h
      · simp [hct] at h
    | Field root field =>
      rw [PlaceExpr.checkWf.eq_def]; dsimp only []
      simp only [checkPlaceExprFuel?] at h
      cases hroot : checkPlaceExprFuel? locals checkTy checkVal fuel root with
      | none => simp [hroot] at h
      | some rootTy =>
        rw [ih root rootTy hroot]
        dsimp only [bind, Except.bind]
        cases rootTy with
        | Tuple sized_fields _ unsized_field =>
          simp only [hroot] at h
          by_cases hc1 : (decide (field ≥ 0) && decide (field < SpecList.len sized_fields)) = true
          · simp only [hc1, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
            rcases h with ⟨⟨_, fty⟩, hget, rfl⟩
            simp [hget, pure, Except.pure]
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hc2 : (field == SpecList.len sized_fields) = true
            · simp only [hc2, ↓reduceIte] at h ⊢
              simp [h, pure, Except.pure]
            · simp [hc2] at h
        | Union fields _ _ _ =>
          simp only [hroot] at h
          by_cases hc : (decide (field ≥ 0) && decide (field < SpecList.len fields)) = true
          · simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at h
            rcases h with ⟨⟨_, fty⟩, hget, rfl⟩
            simp [ensureWfPure_ok hc, hget, pure, Except.pure]
          · simp [hc] at h
        | _ => simp [hroot] at h
    | Index root index =>
      rw [PlaceExpr.checkWf.eq_def]; dsimp only []
      simp only [checkPlaceExprFuel?] at h
      cases hroot : checkPlaceExprFuel? locals checkTy checkVal fuel root with
      | none => simp [hroot] at h
      | some rootTy =>
        cases hidx : checkVal index with
        | none => simp [hroot, hidx] at h
        | some idxTy =>
          rw [ih root rootTy hroot, hVal index idxTy hidx]
          cases idxTy with
          | Int _ =>
            simp only [hroot, hidx] at h
            cases rootTy <;> try (simp at h; done)
            all_goals
              simp only [Option.some.injEq] at h
              subst h
              simp [ensureWfPure, bind, Except.bind, pure, Except.pure]
          | _ => simp [hroot, hidx] at h
    | Downcast root discriminant =>
      rw [PlaceExpr.checkWf.eq_def]; dsimp only []
      simp only [checkPlaceExprFuel?] at h
      cases hroot : checkPlaceExprFuel? locals checkTy checkVal fuel root with
      | none => simp [hroot] at h
      | some rootTy =>
        rw [ih root rootTy hroot]
        cases rootTy with
        | Enum variants _ _ _ _ =>
          simp only [hroot, Option.map_eq_some_iff] at h
          rcases h with ⟨variant, hget, rfl⟩
          simp [hget, bind, Except.bind, pure, Except.pure]
        | _ => simp [hroot] at h

def checkTupleFieldExprsFuel (tyEq : Ty → Ty → Bool) (rec : ValueExpr → Option Ty) :
    List ValueExpr → List (Offset × Ty) → Bool
  | e :: es, (_, ty) :: fs =>
    match rec e with
    | none => false
    | some checked => tyEq checked ty && checkTupleFieldExprsFuel tyEq rec es fs
  | _, _ => true

def checkArrayElemExprsFuel (tyEq : Ty → Ty → Bool) (rec : ValueExpr → Option Ty) (elem : Ty) :
    List ValueExpr → Bool
  | [] => true
  | e :: es =>
    match rec e with
    | none => false
    | some checked => tyEq checked elem && checkArrayElemExprsFuel tyEq rec elem es

def checkValueExprWfFuel? (T : Type) [Target T]
    (locals : SpecMap LocalName Ty) (prog : Program) (tyFuel : Nat) : Nat → ValueExpr → Option Ty
  | 0, _ => none
  | fuel + 1, expr =>
    let checkTy := checkTyWfAux T prog tyFuel
    let tyEq := tyBeqFuel tyFuel
    let recVal := checkValueExprWfFuel? T locals prog tyFuel fuel
    let recPlace := checkPlaceExprFuel? locals checkTy recVal fuel
    match expr with
    | .Constant value ty =>
      if checkTy ty && (value.checkWf T ty prog).isOk then some ty else none
    | .Tuple exprs t =>
      if checkTy t then
        match t with
        | .Tuple sized_fields _ unsized_field =>
          if unsized_field.isNone && (SpecList.len exprs == SpecList.len sized_fields) &&
             checkTupleFieldExprsFuel tyEq recVal exprs sized_fields then some t else none
        | .Array elem count =>
          if (SpecList.len exprs == count) && checkArrayElemExprsFuel tyEq recVal elem exprs then
            some t
          else none
        | _ => none
      else none
    | .Union field sub union_ty =>
      if checkTy union_ty then
        match union_ty with
        | .Union fields _ _ _ =>
          if decide (field ≥ 0) && decide (field < SpecList.len fields) then
            match SpecList.get? fields field, recVal sub with
            | some (_, ty), some checked => if tyEq checked ty then some union_ty else none
            | _, _ => none
          else none
        | _ => none
      else none
    | .Variant discriminant data enum_ty =>
      match enum_ty with
      | .Enum variants _ _ _ _ =>
        if checkTy enum_ty then
          match variants.get discriminant, recVal data with
          | some variant, some checked => if tyEq checked variant.ty then some enum_ty else none
          | _, _ => none
        else none
      | _ => none
    | .GetDiscriminant place =>
      match recPlace place with
      | some (.Enum _ discriminant_ty _ _ _) => some (.Int discriminant_ty)
      | _ => none
    | .Load source =>
      match recPlace source with
      | some val_ty =>
        match val_ty.layout? T with
        | some lay => if lay.isSized then some val_ty else none
        | none => none
      | none => none
    | .AddrOf target ptr_ty =>
      if (ptr_ty.checkWf T prog).isOk then
        match recPlace target with
        | some target_ty =>
          if target_ty.metaKind == ptr_ty.metaKind then some (.Ptr ptr_ty) else none
        | none => none
      else none
    | .UnOp operator operand =>
      match recVal operand with
      | none => none
      | some opTy =>
        match operator with
        | .Int int_op =>
          match opTy with
          | .Int int_ty =>
            let ret_ty := match int_op with
              | .CountOnes => { signed := .Unsigned, size := Size.fromBytesConst 4 }
              | _ => int_ty
            some (.Int ret_ty)
          | _ => none
        | .Cast (.IntToInt int_ty) =>
          if int_ty.checkWf.isOk && (match opTy with | .Int _ => true | _ => false) then
            some (.Int int_ty)
          else none
        | .Cast (.Transmute new_ty) =>
          match opTy.layout? T with
          | some opLay =>
            if opLay.isSized && checkTy new_ty then
              match new_ty.layout? T with
              | some newLay => if newLay.isSized then some new_ty else none
              | none => none
            else none
          | none => none
        | .GetThinPointer =>
          match opTy with | .Ptr _ => some (.Ptr (.Raw .None)) | _ => none
        | .GetMetadata =>
          match opTy with | .Ptr ptr_ty => some (ptr_ty.metaKind.ty T) | _ => none
        | .ComputeSize ty | .ComputeAlign ty =>
          if checkTy ty && tyEq opTy (ty.metaKind.ty T) then
            some (.Int (IntType.usizeTy T))
          else none
        | .VTableMethodLookup method =>
          match opTy with
          | .Ptr (.VTablePtr trait_name) =>
            match prog.traits.get trait_name with
            | some trait_methods => if trait_methods.contains method then some (.Ptr .FnPtr) else none
            | none => none
          | _ => none
    | .BinOp operator left right =>
      match recVal left, recVal right with
      | some leftTy, some rightTy =>
        match operator with
        | .Int int_op =>
          match leftTy, rightTy with
          | .Int l_int, .Int r_int =>
            let ok := match int_op with
              | .Shl | .Shr | .ShlUnchecked | .ShrUnchecked => true
              | _ => l_int == r_int
            if ok then some (.Int l_int) else none
          | _, _ => none
        | .IntWithOverflow _ =>
          match leftTy with
          | .Int int_ty =>
            if tyEq rightTy (.Int int_ty) then int_ty.withOverflow? T else none
          | _ => none
        | .Rel rel_op =>
          if (match leftTy with | .Int _ | .Bool | .Ptr _ => true | _ => false) &&
             tyEq rightTy leftTy then
            match rel_op with | .Cmp => some (.Int IntType.I8) | _ => some .Bool
          else none
        | .PtrOffset _ =>
          match leftTy with
          | .Ptr left_ptr_ty =>
            if left_ptr_ty.metaKind == .None && (match rightTy with | .Int _ => true | _ => false) then
              some leftTy
            else none
          | _ => none
        | .PtrOffsetFrom _ _ =>
          match leftTy, rightTy with
          | .Ptr left_ptr_ty, .Ptr right_ptr_ty =>
            if left_ptr_ty.metaKind == .None && right_ptr_ty.metaKind == .None then
              some (.Int { signed := .Signed, size := Target.ptrSize T })
            else none
          | _, _ => none
        | .ConstructWidePointer ptr_ty =>
          if (ptr_ty.checkWf T prog).isOk then
            match leftTy with
            | .Ptr thin_ptr_ty =>
              if thin_ptr_ty.metaKind == .None && tyEq rightTy (ptr_ty.metaKind.ty T) then
                some (.Ptr ptr_ty)
              else none
            | _ => none
          else none
      | _, _ => none

private theorem checkValueExprWfFuel?_sound (T : Type) [Target T]
    (locals : SpecMap LocalName Ty) (prog : Program)
    (tyFuel : Nat) (fuel : Nat) (expr : ValueExpr) (res : Ty)
    (h : checkValueExprWfFuel? T locals prog tyFuel fuel expr = some res) :
    ValueExpr.checkWf T locals prog expr = .ok res := by
  induction fuel generalizing expr res with
  | zero => simp [checkValueExprWfFuel?] at h
  | succ fuel ih =>
    have hTy := checkTyWfAux_sound T prog tyFuel
    have hEq := tyBeqFuel_sound tyFuel
    have hPlace := checkPlaceExprFuel?_sound T locals prog
      (checkTyWfAux T prog tyFuel) (checkValueExprWfFuel? T locals prog tyFuel fuel)
      hTy ih fuel
    cases expr with
    | Constant value ty =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      by_cases hc : (checkTyWfAux T prog tyFuel ty && (value.checkWf T ty prog).isOk) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hc
        simp [hTy ty hc.1, wfM_ok_of_isOk hc.2, bind, Except.bind, pure, Except.pure]
      · simp [hc] at h
    | Tuple exprs t =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      by_cases hct : checkTyWfAux T prog tyFuel t = true
      · simp only [hct, ↓reduceIte] at h
        rw [hTy t hct]
        cases t with
        | Tuple sized_fields head unsized_field =>
          by_cases hc : (unsized_field.isNone && (SpecList.len exprs == SpecList.len sized_fields) &&
              checkTupleFieldExprsFuel (tyBeqFuel tyFuel)
                (checkValueExprWfFuel? T locals prog tyFuel fuel) exprs sized_fields) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hc
            rcases hc with ⟨⟨hnone, hlen⟩, hfields⟩
            simp only [bind, Except.bind, ensureWfPure_ok hnone, ensureWfPure_ok hlen,
              pure, Except.pure]
            generalize Ty.Tuple sized_fields head unsized_field = resTy
            clear hct hnone hlen
            change ((_ : Except String Unit) >>= fun _ => Except.ok resTy) = Except.ok resTy
            induction exprs generalizing sized_fields with
            | nil => rfl
            | cons e es ihes =>
              cases sized_fields with
              | nil => rfl
              | cons fld fs =>
                rcases fld with ⟨off, fty⟩
                unfold checkTupleFieldExprsFuel at hfields
                cases he : checkValueExprWfFuel? T locals prog tyFuel fuel e with
                | none => simp [he] at hfields
                | some checked =>
                  simp only [he, Bool.and_eq_true] at hfields
                  conv => lhs; arg 1; whnf
                  simp only [ih e checked he, bind, Except.bind,
                    ensureWfPure_ok (hEq _ _ hfields.1)]
                  exact ihes fs hfields.2
          · simp [hc] at h
        | Array elem count =>
          by_cases hc : ((SpecList.len exprs == count) &&
              checkArrayElemExprsFuel (tyBeqFuel tyFuel)
                (checkValueExprWfFuel? T locals prog tyFuel fuel) elem exprs) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hc
            rcases hc with ⟨hlen, helems⟩
            simp only [bind, Except.bind, ensureWfPure_ok hlen, pure, Except.pure]
            generalize Ty.Array elem count = resTy
            clear hct hlen
            change ((_ : Except String Unit) >>= fun _ => Except.ok resTy) = Except.ok resTy
            induction exprs with
            | nil => rfl
            | cons e es ihes =>
              unfold checkArrayElemExprsFuel at helems
              cases he : checkValueExprWfFuel? T locals prog tyFuel fuel e with
              | none => simp [he] at helems
              | some checked =>
                simp only [he, Bool.and_eq_true] at helems
                conv => lhs; arg 1; whnf
                simp only [ih e checked he, bind, Except.bind,
                  ensureWfPure_ok (hEq _ _ helems.1)]
                exact ihes helems.2
          · simp [hc] at h
        | _ => simp at h
      · simp [hct] at h
    | Union field sub union_ty =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      by_cases hct : checkTyWfAux T prog tyFuel union_ty = true
      · simp only [hct, ↓reduceIte] at h
        rw [hTy union_ty hct]
        cases union_ty with
        | Union fields chunks size align =>
          by_cases hlen : (decide (field ≥ 0) && decide (field < SpecList.len fields)) = true
          · simp only [hlen, ↓reduceIte] at h
            cases hget : SpecList.get? fields field with
            | none => simp [hget] at h
            | some fld =>
              rcases fld with ⟨off, fty⟩
              cases hsub : checkValueExprWfFuel? T locals prog tyFuel fuel sub with
              | none => simp [hget, hsub] at h
              | some checked =>
                simp only [hget, hsub] at h
                by_cases heq : tyBeqFuel tyFuel checked fty = true
                · simp only [heq, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp [ensureWfPure_ok hlen, hget, ih sub checked hsub,
                    ensureWfPure_ok (hEq _ _ heq), bind, Except.bind, pure, Except.pure]
                · simp [heq] at h
          · simp [hlen] at h
        | _ => simp at h
      · simp [hct] at h
    | Variant discriminant data enum_ty =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      cases enum_ty with
      | Enum variants dt disc sz al =>
        by_cases hct : checkTyWfAux T prog tyFuel (.Enum variants dt disc sz al) = true
        · simp only [hct, ↓reduceIte] at h
          rw [hTy _ hct]
          cases hget : variants.get discriminant with
          | none => simp [hget] at h
          | some variant =>
            cases hdata : checkValueExprWfFuel? T locals prog tyFuel fuel data with
            | none => simp [hget, hdata] at h
            | some checked =>
              simp only [hget, hdata] at h
              by_cases heq : tyBeqFuel tyFuel checked variant.ty = true
              · simp only [heq, ↓reduceIte, Option.some.injEq] at h
                subst h
                simp [hget, ih data checked hdata, ensureWfPure_ok (hEq _ _ heq),
                  bind, Except.bind, pure, Except.pure]
              · simp [heq] at h
        · simp [hct] at h
      | _ => simp at h
    | GetDiscriminant place =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      cases hp : checkPlaceExprFuel? locals (checkTyWfAux T prog tyFuel)
          (checkValueExprWfFuel? T locals prog tyFuel fuel) fuel place with
      | none => simp [hp] at h
      | some pty =>
        rw [hPlace place pty hp]
        cases pty with
        | Enum _ discriminant_ty _ _ _ =>
          simp only [hp, Option.some.injEq] at h
          subst h; rfl
        | _ => simp [hp] at h
    | Load source =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      cases hp : checkPlaceExprFuel? locals (checkTyWfAux T prog tyFuel)
          (checkValueExprWfFuel? T locals prog tyFuel fuel) fuel source with
      | none => simp [hp] at h
      | some val_ty =>
        rw [hPlace source val_ty hp]
        cases hlay : val_ty.layout? T with
        | none => simp [hp, hlay] at h
        | some lay =>
          simp only [hp, hlay] at h
          cases hsz : lay.isSized
          · simp [hsz] at h
          · simp only [hsz, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp [hlay, ensureWfPure_ok hsz, bind, Except.bind, pure, Except.pure]
    | AddrOf target ptr_ty =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      by_cases hpWf : (ptr_ty.checkWf T prog).isOk = true
      · simp only [hpWf, ↓reduceIte] at h
        rw [wfM_ok_of_isOk hpWf]
        cases hp : checkPlaceExprFuel? locals (checkTyWfAux T prog tyFuel)
            (checkValueExprWfFuel? T locals prog tyFuel fuel) fuel target with
        | none => simp [hp] at h
        | some target_ty =>
          simp only [hp] at h
          by_cases hmk : (target_ty.metaKind == ptr_ty.metaKind) = true
          · simp only [hmk, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp [hPlace target target_ty hp, ensureWfPure_ok hmk,
              bind, Except.bind, pure, Except.pure]
          · simp [hmk] at h
      · simp [hpWf] at h
    | UnOp operator operand =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      cases hop : checkValueExprWfFuel? T locals prog tyFuel fuel operand with
      | none => simp [hop] at h
      | some opTy =>
        simp only [hop, ih operand opTy hop, bind, Except.bind] at h ⊢
        cases operator with
        | Int int_op =>
          cases opTy with
          | Int int_ty =>
            simp only [Option.some.injEq] at h
            subst h; rfl
          | _ => simp at h
        | Cast cast_op =>
          cases cast_op with
          | IntToInt int_ty =>
            dsimp only [] at h ⊢
            cases opTy <;> try (simp at h; done)
            cases hiwf : int_ty.checkWf.isOk
            · simp [hiwf] at h
            · simp only [hiwf, Bool.true_and, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp [wfM_ok_of_isOk hiwf, ensureWfPure, pure, Except.pure]
          | Transmute new_ty =>
            dsimp only [] at h ⊢
            cases hopLay : opTy.layout? T with
            | none => simp [hopLay] at h
            | some opLay =>
              simp only [hopLay] at h ⊢
              by_cases hc : (opLay.isSized && checkTyWfAux T prog tyFuel new_ty) = true
              · simp only [hc, ↓reduceIte] at h
                simp only [Bool.and_eq_true] at hc
                cases hnewLay : new_ty.layout? T with
                | none => simp [hnewLay] at h
                | some newLay =>
                  simp only [hnewLay] at h ⊢
                  cases hnsz : newLay.isSized
                  · simp [hnsz] at h
                  · simp only [hnsz, ↓reduceIte, Option.some.injEq] at h
                    subst h
                    simp [hc.1, hTy new_ty hc.2, ensureWfPure, pure, Except.pure]
              · simp [hc] at h
        | GetThinPointer =>
          dsimp only [] at h ⊢
          cases opTy with
          | Ptr _ =>
            simp only [Option.some.injEq] at h
            subst h; simp [ensureWfPure, pure, Except.pure]
          | _ => simp at h
        | GetMetadata =>
          dsimp only [] at h ⊢
          cases opTy with
          | Ptr ptr_ty =>
            simp only [Option.some.injEq] at h
            subst h; rfl
          | _ => simp at h
        | ComputeSize ty | ComputeAlign ty =>
          dsimp only [] at h ⊢
          by_cases hc : (checkTyWfAux T prog tyFuel ty &&
              tyBeqFuel tyFuel opTy (ty.metaKind.ty T)) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hc
            simp [hTy ty hc.1, bne_false_of_beq_true (hEq _ _ hc.2), pure, Except.pure]
          · simp [hc] at h
        | VTableMethodLookup method =>
          dsimp only [] at h ⊢
          cases opTy with
          | Ptr ptr_ty =>
            cases ptr_ty with
            | VTablePtr trait_name =>
              cases htr : prog.traits.get trait_name with
              | none => simp [htr] at h
              | some trait_methods =>
                simp only [htr] at h ⊢
                cases hcm : trait_methods.contains method
                · simp [hcm] at h
                · simp only [hcm, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp [ensureWfPure, pure, Except.pure]
            | _ => simp at h
          | _ => simp at h
    | BinOp operator left right =>
      rw [ValueExpr.checkWf.eq_def]; dsimp only []
      simp only [checkValueExprWfFuel?] at h
      cases hl : checkValueExprWfFuel? T locals prog tyFuel fuel left with
      | none => simp [hl] at h
      | some leftTy =>
        cases hr : checkValueExprWfFuel? T locals prog tyFuel fuel right with
        | none => simp [hl, hr] at h
        | some rightTy =>
          simp only [hl, hr, ih left leftTy hl, ih right rightTy hr, bind, Except.bind] at h ⊢
          cases operator with
          | Int int_op =>
            cases leftTy with
            | Int l_int =>
              cases rightTy with
              | Int r_int =>
                cases int_op <;> simp only [] at h ⊢
                all_goals
                  try (simp only [↓reduceIte, Option.some.injEq] at h; subst h; rfl)
                all_goals
                  by_cases heq : (l_int == r_int) = true
                  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
                    subst h; simp [ensureWfPure_ok heq, pure, Except.pure]
                  · simp [heq] at h
              | _ => simp at h
            | _ => simp at h
          | IntWithOverflow _ =>
            cases leftTy with
            | Int int_ty =>
              by_cases heq : tyBeqFuel tyFuel rightTy (.Int int_ty) = true
              · simp only [heq, ↓reduceIte] at h
                cases hwo : int_ty.withOverflow? T with
                | none => simp [hwo] at h
                | some retTy =>
                  simp only [hwo, Option.some.injEq] at h
                  subst h
                  simp [ensureWfPure_ok (hEq _ _ heq), hwo, pure, Except.pure]
              · simp [heq] at h
            | _ => simp at h
          | Rel rel_op =>
            dsimp only [] at h ⊢
            cases heq : tyBeqFuel tyFuel rightTy leftTy
            · simp [heq] at h
            · cases leftTy <;> try (simp [heq] at h; done)
              all_goals
                simp only [heq, Bool.and_self, ↓reduceIte] at h
                cases rel_op <;> simp only [Option.some.injEq] at h <;> subst h <;>
                  simp [ensureWfPure, hEq _ _ heq, pure, Except.pure]
          | PtrOffset _ =>
            dsimp only [] at h ⊢
            cases leftTy with
            | Ptr left_ptr_ty =>
              cases rightTy <;> try (simp at h; done)
              cases hmk : (left_ptr_ty.metaKind == .None)
              · simp [hmk] at h
              · simp only [hmk, Bool.true_and, ↓reduceIte, Option.some.injEq] at h
                subst h
                simp [bne_false_of_beq_true hmk, ensureWfPure, pure, Except.pure]
            | _ => simp at h
          | PtrOffsetFrom _ _ =>
            dsimp only [] at h ⊢
            cases leftTy with
            | Ptr left_ptr_ty =>
              cases rightTy with
              | Ptr right_ptr_ty =>
                by_cases hc : ((left_ptr_ty.metaKind == .None) &&
                    (right_ptr_ty.metaKind == .None)) = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true] at hc
                  simp [bne_false_of_beq_true hc.1, bne_false_of_beq_true hc.2, pure, Except.pure]
                · simp [hc] at h
              | _ => simp at h
            | _ => simp at h
          | ConstructWidePointer ptr_ty =>
            dsimp only [] at h ⊢
            by_cases hpWf : (ptr_ty.checkWf T prog).isOk = true
            · simp only [hpWf, ↓reduceIte] at h
              rw [wfM_ok_of_isOk hpWf]
              cases leftTy with
              | Ptr thin_ptr_ty =>
                by_cases hc : ((thin_ptr_ty.metaKind == .None) &&
                    tyBeqFuel tyFuel rightTy (ptr_ty.metaKind.ty T)) = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true] at hc
                  simp [bne_false_of_beq_true hc.1, bne_false_of_beq_true (hEq _ _ hc.2),
                    pure, Except.pure]
                · simp [hc] at h
              | _ => simp at h
            · simp [hpWf] at h

def checkPlaceExprWfFuel? (T : Type) [Target T]
    (locals : SpecMap LocalName Ty) (prog : Program) (fuel : Nat) (p : PlaceExpr) : Option Ty :=
  checkPlaceExprFuel? locals (checkTyWfAux T prog fuel)
    (checkValueExprWfFuel? T locals prog fuel fuel) fuel p

private theorem checkPlaceExprWfFuel?_sound (T : Type) [Target T]
    (locals : SpecMap LocalName Ty) (prog : Program)
    (fuel : Nat) (p : PlaceExpr) (res : Ty)
    (h : checkPlaceExprWfFuel? T locals prog fuel p = some res) :
    PlaceExpr.checkWf T locals prog p = .ok res :=
  checkPlaceExprFuel?_sound T locals prog _ _
    (checkTyWfAux_sound T prog fuel) (checkValueExprWfFuel?_sound T locals prog fuel fuel)
    fuel p res h

def checkArgumentExprWfFuel? (T : Type) [Target T]
    (locals : SpecMap LocalName Ty) (prog : Program) (fuel : Nat) : ArgumentExpr → Option Ty
  | .ByValue v => checkValueExprWfFuel? T locals prog fuel fuel v
  | .InPlace p => checkPlaceExprWfFuel? T locals prog fuel p

private theorem checkArgumentExprWfFuel?_sound (T : Type) [Target T]
    (locals : SpecMap LocalName Ty) (prog : Program)
    (fuel : Nat) (arg : ArgumentExpr) (res : Ty)
    (h : checkArgumentExprWfFuel? T locals prog fuel arg = some res) :
    arg.checkWf T locals prog = .ok res := by
  cases arg with
  | ByValue v => exact checkValueExprWfFuel?_sound T locals prog fuel fuel v res h
  | InPlace p => exact checkPlaceExprWfFuel?_sound T locals prog fuel p res h

def checkStatementWfFuel (T : Type) [Target T]
    (func : Function) (prog : Program) (fuel : Nat) : Statement → Bool
  | .Assign destination source =>
    match checkPlaceExprWfFuel? T func.locals prog fuel destination,
          checkValueExprWfFuel? T func.locals prog fuel fuel source with
    | some left, some right =>
      tyBeqFuel fuel left right &&
      match right.layout? T with | some lay => lay.isSized | none => false
    | _, _ => false
  | .PlaceMention place => (checkPlaceExprWfFuel? T func.locals prog fuel place).isSome
  | .SetDiscriminant destination value =>
    match checkPlaceExprWfFuel? T func.locals prog fuel destination with
    | some (.Enum variants _ _ _ _) => (variants.get value).isSome
    | _ => false
  | .Validate place _ | .Deinit place =>
    match checkPlaceExprWfFuel? T func.locals prog fuel place with
    | some ty => match ty.layout? T with | some lay => lay.isSized | none => false
    | none => false
  | .StorageLive loc => func.locals.containsKey loc
  | .StorageDead loc =>
    func.locals.containsKey loc &&
    !(loc == func.ret || func.args.any (fun arg_name => loc == arg_name))

private theorem checkStatementWfFuel_sound (T : Type) [Target T]
    (func : Function) (prog : Program) (fuel : Nat) (stmt : Statement)
    (h : checkStatementWfFuel T func prog fuel stmt = true) :
    stmt.checkWf T func prog = .ok () := by
  unfold Statement.checkWf
  cases stmt with
  | Assign destination source =>
    simp only [checkStatementWfFuel] at h
    cases hd : checkPlaceExprWfFuel? T func.locals prog fuel destination with
    | none => simp [hd] at h
    | some left =>
      cases hs : checkValueExprWfFuel? T func.locals prog fuel fuel source with
      | none => simp [hd, hs] at h
      | some right =>
        simp only [hd, hs, Bool.and_eq_true] at h
        cases hlay : right.layout? T with
        | none => simp [hlay] at h
        | some lay =>
          simp only [hlay] at h
          simp [checkPlaceExprWfFuel?_sound T func.locals prog fuel destination left hd,
            checkValueExprWfFuel?_sound T func.locals prog fuel fuel source right hs,
            ensureWfPure_ok (tyBeqFuel_sound fuel left right h.1),
            hlay, ensureWfPure_ok h.2, bind, Except.bind]
  | PlaceMention place =>
    simp only [checkStatementWfFuel, Option.isSome_iff_exists] at h
    rcases h with ⟨ty, hp⟩
    simp [checkPlaceExprWfFuel?_sound T func.locals prog fuel place ty hp, bind, Except.bind]
  | SetDiscriminant destination value =>
    dsimp only []
    simp only [checkStatementWfFuel] at h
    cases hd : checkPlaceExprWfFuel? T func.locals prog fuel destination with
    | none => simp [hd] at h
    | some ty =>
      rw [checkPlaceExprWfFuel?_sound T func.locals prog fuel destination ty hd]
      cases ty with
      | Enum variants _ _ _ _ =>
        simp only [hd, Option.isSome_iff_exists] at h
        rcases h with ⟨v, hv⟩
        simp [hv, bind, Except.bind, pure, Except.pure]
      | _ => simp [hd] at h
  | Validate place _ | Deinit place =>
    simp only [checkStatementWfFuel] at h
    cases hp : checkPlaceExprWfFuel? T func.locals prog fuel place with
    | none => simp [hp] at h
    | some ty =>
      cases hlay : ty.layout? T with
      | none => simp [hp, hlay] at h
      | some lay =>
        simp only [hp, hlay] at h
        simp [checkPlaceExprWfFuel?_sound T func.locals prog fuel place ty hp,
          hlay, ensureWfPure_ok h, bind, Except.bind]
  | StorageLive loc =>
    simp only [checkStatementWfFuel] at h
    exact ensureWfPure_ok h
  | StorageDead loc =>
    simp only [checkStatementWfFuel, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [ensureWfPure_ok h.1, h.2, bind, Except.bind, pure, Except.pure]

def checkTerminatorWfFuel (T : Type) [Target T]
    (block_kind : BbKind) (func : Function) (prog : Program) (fuel : Nat) : Terminator → Bool
  | .Goto block_name => (func.checkNextBlock block_kind block_name).isOk
  | .Switch value cases fallback =>
    match checkValueExprWfFuel? T func.locals prog fuel fuel value with
    | some (.Int switch_ty) =>
      (cases.entries.all fun (caseVal, next_block) =>
        switch_ty.canRepresent caseVal && (func.checkNextBlock block_kind next_block).isOk) &&
      (func.checkNextBlock block_kind fallback).isOk
    | _ => false
  | .Unreachable => true
  | .Intrinsic intrinsic arguments ret next_block =>
    (match checkPlaceExprWfFuel? T func.locals prog fuel ret with
      | some ret_ty => match ret_ty.layout? T with | some lay => lay.isSized | none => false
      | none => false) &&
    (arguments.all fun arg =>
      match checkValueExprWfFuel? T func.locals prog fuel fuel arg with
      | some arg_ty => match arg_ty.layout? T with | some lay => lay.isSized | none => false
      | none => false) &&
    (match intrinsic with | .AtomicFetchAndOp op => MiniRust.isAtomicBinop op | _ => true) &&
    (match next_block with | some nb => (func.checkNextBlock block_kind nb).isOk | none => true)
  | .Call callee _ arguments ret next_block unwind_block =>
    (match checkValueExprWfFuel? T func.locals prog fuel fuel callee with
      | some (.Ptr .FnPtr) => true | _ => false) &&
    (match checkPlaceExprWfFuel? T func.locals prog fuel ret with
      | some ret_ty => match ret_ty.layout? T with | some lay => lay.isSized | none => false
      | none => false) &&
    (arguments.all fun arg =>
      match checkArgumentExprWfFuel? T func.locals prog fuel arg with
      | some arg_ty => match arg_ty.layout? T with | some lay => lay.isSized | none => false
      | none => false) &&
    (match next_block with | some nb => (func.checkNextBlock block_kind nb).isOk | none => true) &&
    (match unwind_block with | some ub => (func.checkUnwindBlock block_kind ub).isOk | none => true)
  | .Return => block_kind == .Regular
  | .StartUnwind unwind_payload unwind_block =>
    (match checkValueExprWfFuel? T func.locals prog fuel fuel unwind_payload with
      | some payload_type => tyBeqFuel fuel payload_type (.Ptr (.Raw .None))
      | none => false) &&
    block_kind == .Regular &&
    (func.checkUnwindBlock block_kind unwind_block).isOk
  | .StopUnwind next_block =>
    block_kind == .Catch && (func.checkNextBlock .Regular next_block).isOk
  | .ResumeUnwind => block_kind == .Cleanup

private theorem checkTerminatorWfFuel_sound (T : Type) [Target T]
    (block_kind : BbKind) (func : Function) (prog : Program) (fuel : Nat) (term : Terminator)
    (h : checkTerminatorWfFuel T block_kind func prog fuel term = true) :
    term.checkWf T block_kind func prog = .ok () := by
  unfold Terminator.checkWf
  cases term with
  | Goto block_name =>
    simp only [checkTerminatorWfFuel] at h
    exact wfM_ok_of_isOk h
  | Switch value cases fallback =>
    dsimp only []
    simp only [checkTerminatorWfFuel] at h
    cases hv : checkValueExprWfFuel? T func.locals prog fuel fuel value with
    | none => simp [hv] at h
    | some vty =>
      rw [checkValueExprWfFuel?_sound T func.locals prog fuel fuel value vty hv]
      cases vty with
      | Int switch_ty =>
        simp only [hv, Bool.and_eq_true, List.all_eq_true] at h
        dsimp only [bind, Except.bind]
        rw [forIn_wfM_unit_ok cases.entries]
        · simp [wfM_ok_of_isOk h.2]
        · rintro ⟨caseVal, next_block⟩ hmem
          have hc := h.1 (caseVal, next_block) hmem
          simp [ensureWfPure_ok hc.1, wfM_ok_of_isOk hc.2, pure, Except.pure]
      | _ => simp [hv] at h
  | Unreachable => rfl
  | Intrinsic intrinsic arguments ret next_block =>
    dsimp only []
    simp only [checkTerminatorWfFuel, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hret, hargs⟩, hintr⟩, hnb⟩
    cases hrt : checkPlaceExprWfFuel? T func.locals prog fuel ret with
    | none => simp [hrt] at hret
    | some ret_ty =>
      cases hrLay : ret_ty.layout? T with
      | none => simp [hrt, hrLay] at hret
      | some retLay =>
        simp only [hrt, hrLay] at hret
        simp only [checkPlaceExprWfFuel?_sound T func.locals prog fuel ret ret_ty hrt,
          hrLay, ensureWfPure_ok hret, bind, Except.bind]
        simp only [List.all_eq_true] at hargs
        rw [forIn_wfM_unit_ok arguments]
        · dsimp only []
          cases intrinsic <;> dsimp only [] at hintr ⊢
          all_goals
            try simp only [hintr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases next_block with
            | none => rfl
            | some nb => exact wfM_ok_of_isOk hnb
        · intro arg hmem
          have ha := hargs arg hmem
          cases hat : checkValueExprWfFuel? T func.locals prog fuel fuel arg with
          | none => simp [hat] at ha
          | some arg_ty =>
            cases haLay : arg_ty.layout? T with
            | none => simp [hat, haLay] at ha
            | some argLay =>
              simp only [hat, haLay] at ha
              simp [checkValueExprWfFuel?_sound T func.locals prog fuel fuel arg arg_ty hat,
                haLay, ensureWfPure, ha, pure, Except.pure]
  | Call callee _ arguments ret next_block unwind_block =>
    dsimp only []
    simp only [checkTerminatorWfFuel, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hcal, hret⟩, hargs⟩, hnb⟩, hub⟩
    cases hct : checkValueExprWfFuel? T func.locals prog fuel fuel callee with
    | none => simp [hct] at hcal
    | some calTy =>
      cases calTy with
      | Ptr ptrTy =>
        cases ptrTy with
        | FnPtr =>
          cases hrt : checkPlaceExprWfFuel? T func.locals prog fuel ret with
          | none => simp [hrt] at hret
          | some ret_ty =>
            cases hrLay : ret_ty.layout? T with
            | none => simp [hrt, hrLay] at hret
            | some retLay =>
              simp only [hrt, hrLay] at hret
              simp only [checkValueExprWfFuel?_sound T func.locals prog fuel fuel callee _ hct,
                ensureWfPure, hret, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                checkPlaceExprWfFuel?_sound T func.locals prog fuel ret ret_ty hrt,
                hrLay, bind, Except.bind]
              simp only [List.all_eq_true] at hargs
              rw [forIn_wfM_unit_ok arguments]
              · dsimp only []
                cases next_block with
                | none =>
                  dsimp only []
                  cases unwind_block with
                  | none => rfl
                  | some ub => exact wfM_ok_of_isOk hub
                | some nb =>
                  dsimp only [] at hnb ⊢
                  rw [wfM_ok_of_isOk hnb]
                  dsimp only []
                  cases unwind_block with
                  | none => rfl
                  | some ub => exact wfM_ok_of_isOk hub
              · intro arg hmem
                have ha := hargs arg hmem
                cases hat : checkArgumentExprWfFuel? T func.locals prog fuel arg with
                | none => simp [hat] at ha
                | some arg_ty =>
                  cases haLay : arg_ty.layout? T with
                  | none => simp [hat, haLay] at ha
                  | some argLay =>
                    simp only [hat, haLay] at ha
                    simp [checkArgumentExprWfFuel?_sound T func.locals prog fuel arg arg_ty hat,
                      haLay, ha, pure, Except.pure]
        | _ => simp [hct] at hcal
      | _ => simp [hct] at hcal
  | Return =>
    simp only [checkTerminatorWfFuel] at h
    exact ensureWfPure_ok h
  | StartUnwind unwind_payload unwind_block =>
    simp only [checkTerminatorWfFuel, Bool.and_eq_true] at h
    rcases h with ⟨⟨hpay, hreg⟩, hub⟩
    cases hpt : checkValueExprWfFuel? T func.locals prog fuel fuel unwind_payload with
    | none => simp [hpt] at hpay
    | some payload_type =>
      simp only [hpt] at hpay
      simp [checkValueExprWfFuel?_sound T func.locals prog fuel fuel unwind_payload payload_type hpt,
        ensureWfPure_ok (tyBeqFuel_sound fuel payload_type _ hpay),
        ensureWfPure_ok hreg, wfM_ok_of_isOk hub, bind, Except.bind]
  | StopUnwind next_block =>
    simp only [checkTerminatorWfFuel, Bool.and_eq_true] at h
    simp [ensureWfPure_ok h.1, wfM_ok_of_isOk h.2, bind, Except.bind]
  | ResumeUnwind =>
    simp only [checkTerminatorWfFuel] at h
    exact ensureWfPure_ok h

def argStartLiveStep (locals : SpecMap LocalName Ty)
    (live : SpecSet LocalName) (arg : LocalName) : Option (SpecSet LocalName) :=
  if locals.containsKey arg then
    match live.tryInsert arg with
    | .ok next => some next
    | .error () => none
  else none

def checkFunctionWfFuel (T : Type) [Target T] (prog : Program) (func : Function)
    (fuel : Nat := 128) : Bool :=
  (func.locals.values.all fun ty =>
    checkTyWfAux T prog fuel ty &&
    match ty.layout? T with | some lay => lay.isSized | none => false) &&
  (match func.args.foldlM (argStartLiveStep func.locals) SpecSet.empty with
    | none => false
    | some live =>
      func.locals.containsKey func.ret &&
      match live.tryInsert func.ret with | .ok _ => true | .error () => false) &&
  (func.blocks.values.all fun block =>
    (block.statements.all (checkStatementWfFuel T func prog fuel)) &&
    checkTerminatorWfFuel T block.kind func prog fuel block.terminator)

private theorem checkFunctionWfFuel_ok (T : Type) [Target T] (prog : Program)
    (func : Function) (fuel : Nat) (h : checkFunctionWfFuel T prog func fuel = true) :
    func.checkWf T prog = .ok () := by
  simp only [checkFunctionWfFuel, Bool.and_eq_true] at h
  rcases h with ⟨⟨hlocs, hargsRet⟩, hblocks⟩
  unfold Function.checkWf
  simp only [List.all_eq_true] at hlocs hblocks
  rw [forIn_wfM_unit_ok func.locals.values]
  · simp only [bind, Except.bind]
    cases hfold : func.args.foldlM (argStartLiveStep func.locals) SpecSet.empty with
    | none => simp [hfold] at hargsRet
    | some live =>
      simp only [hfold, Bool.and_eq_true] at hargsRet
      rw [forIn_wfM_ok func.args SpecSet.empty _ (argStartLiveStep func.locals) live hfold]
      · simp only [ensureWfPure_ok hargsRet.1]
        cases hretIns : live.tryInsert func.ret with
        | error u => cases u; simp [hretIns] at hargsRet
        | ok _ =>
          dsimp only []
          rw [forIn_wfM_unit_ok func.blocks.values]
          · rfl
          · intro block hmem
            have hb := hblocks block hmem
            simp only [Bool.and_eq_true, List.all_eq_true] at hb
            rw [forIn_wfM_unit_ok block.statements]
            · simp [checkTerminatorWfFuel_sound T block.kind func prog fuel block.terminator hb.2,
                pure, Except.pure]
            · intro stmt hsmem
              simp [checkStatementWfFuel_sound T func prog fuel stmt (hb.1 stmt hsmem),
                pure, Except.pure]
      · intro arg s s' _ hnext
        unfold argStartLiveStep at hnext
        by_cases hc : func.locals.containsKey arg = true
        · simp only [hc, ↓reduceIte] at hnext
          cases hins : s.tryInsert arg with
          | error u => cases u; simp [hins] at hnext
          | ok next =>
            simp only [hins, Option.some.injEq] at hnext
            subst hnext
            simp [ensureWfPure_ok hc, pure, Except.pure]
        · simp [hc] at hnext
  · intro ty hmem
    have ht := hlocs ty hmem
    simp only [Bool.and_eq_true] at ht
    cases hlay : ty.layout? T with
    | none => simp [hlay] at ht
    | some lay =>
      simp only [hlay] at ht
      simp [checkTyWfAux_sound T prog fuel ty ht.1, ensureWfPure_ok ht.2,
        bind, Except.bind, pure, Except.pure]

theorem checkFunctionWfFuel_sound (T : Type) [Target T] (prog : Program)
    (func : Function) (fuel : Nat := 128) (h : checkFunctionWfFuel T prog func fuel = true) :
    func.Wf T prog := by
  simp [MiniRust.Function.Wf, checkFunctionWfFuel_ok T prog func fuel h,
    Except.isOk, Except.toBool]

def checkProgramWfFuel (T : Type) [Target T] (prog : Program) (fuel : Nat := 128) : Bool :=
  (prog.vtables.entries.all fun (_, vtable) =>
    (vtable.size.bytes % vtable.align.bytes == 0) &&
    (UnsafeCellStrategy.checkCells vtable.cells vtable.size).isOk &&
    match prog.traits.get vtable.trait_name with
    | none => false
    | some trait_methods => SpecSet.ofList vtable.methods.keys == trait_methods) &&
  (prog.functions.values.all fun func => checkFunctionWfFuel T prog func fuel) &&
  (match prog.functions.get prog.start with
    | none => false
    | some start =>
      start.calling_convention == .C &&
      match start.locals.get start.ret with
      | none => false
      | some ret_ty =>
        match ret_ty.layout? T with
        | none => false
        | some ret_layout =>
          ret_layout == .Sized Size.ZERO Align.ONE && start.args.isEmpty) &&
  (prog.globals.entries.all fun (_, global) =>
    let size : Size := ⟨global.bytes.length⟩
    global.relocations.all fun (offset, relocation) =>
      decide (offset + Target.ptrSize T ≤ size) &&
      (relocation.checkWf prog.globals).isOk)

theorem checkProgramWfFuel_sound (T : Type) [Target T] (prog : Program) (fuel : Nat := 128)
    (h : checkProgramWfFuel T prog fuel = true) :
    prog.Wf T := by
  suffices prog.checkWf T = .ok () by
    simp [MiniRust.Program.Wf, this, Except.isOk, Except.toBool]
  simp only [checkProgramWfFuel, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hvt, hfns⟩, hstart⟩, hglobs⟩
  unfold Program.checkWf
  rw [forIn_wfM_unit_ok prog.vtables.entries]
  · simp only [bind, Except.bind]
    rw [forIn_wfM_unit_ok prog.functions.values]
    · dsimp only []
      cases hst : prog.functions.get prog.start with
      | none => simp [hst] at hstart
      | some start =>
        simp only [hst, Bool.and_eq_true] at hstart
        cases hret : start.locals.get start.ret with
        | none => simp [hret] at hstart
        | some ret_ty =>
          simp only [hret] at hstart
          cases hrlay : ret_ty.layout? T with
          | none => simp [hrlay] at hstart
          | some ret_layout =>
            simp only [hrlay, Bool.and_eq_true] at hstart
            simp only [ensureWfPure_ok hstart.1, hret, hrlay,
              ensureWfPure_ok hstart.2.1, ensureWfPure_ok hstart.2.2]
            rw [forIn_wfM_unit_ok prog.globals.entries]
            · rfl
            · rintro ⟨gname, global⟩ hgmem
              have hg := hglobs (gname, global) hgmem
              dsimp only [] at hg ⊢
              rw [forIn_wfM_unit_ok global.relocations]
              · rfl
              · rintro ⟨offset, relocation⟩ hrmem
                have hr := hg (offset, relocation) hrmem
                simp [ensureWfPure_ok hr.1, wfM_ok_of_isOk hr.2, pure, Except.pure]
    · intro func hfmem
      simp [checkFunctionWfFuel_ok T prog func fuel (hfns func hfmem), pure, Except.pure]
  · rintro ⟨vtname, vtable⟩ hvmem
    have hv := hvt (vtname, vtable) hvmem
    cases htm : prog.traits.get vtable.trait_name with
    | none => simp [htm] at hv
    | some trait_methods =>
      simp only [htm] at hv
      simp [ensureWfPure_ok hv.1.1, wfM_ok_of_isOk hv.1.2, htm,
        ensureWfPure_ok hv.2, bind, Except.bind, pure, Except.pure]

end FastProgramWf


/-! ## Fast Kernel-Reducible `AdtHasRepr` and `OracleValid` Checkers -/
section FastOracleValid

open MiniRust (WfM throwWf ensureWfPure)

def coalesceCellsAux : (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | (s1, l1), [] => [(s1, l1)]
  | (s1, l1), (s2, l2) :: rest =>
    if s2 ≤ s1 + l1 then
      let endMax := max (s1 + l1) (s2 + l2)
      coalesceCellsAux (s1, endMax - s1) rest
    else
      (s1, l1) :: coalesceCellsAux (s2, l2) rest

def coalesceCellsFast : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | c :: rest => coalesceCellsAux c rest

private theorem coalesceCellsAux_eq (cur : Nat × Nat) (rest : List (Nat × Nat)) :
    coalesceCellsAux cur rest = coalesceCells (cur :: rest) := by
  induction rest generalizing cur with
  | nil =>
    rcases cur with ⟨s1, l1⟩
    unfold coalesceCellsAux
    rw [coalesceCells.eq_def]
  | cons hd tl ih =>
    rcases cur with ⟨s1, l1⟩
    rcases hd with ⟨s2, l2⟩
    unfold coalesceCellsAux
    rw [coalesceCells.eq_def]
    dsimp only []
    split
    · exact ih (s1, max (s1 + l1) (s2 + l2) - s1)
    · rw [ih (s2, l2)]

theorem coalesceCellsFast_eq (xs : List (Nat × Nat)) :
    coalesceCellsFast xs = coalesceCells xs := by
  cases xs with
  | nil => unfold coalesceCellsFast; rw [coalesceCells.eq_def]
  | cons c rest => exact coalesceCellsAux_eq c rest

def normalizeCellsFast (cells : List (Offset × Size)) : List (Nat × Nat) :=
  let nonEmpty := cells.filterMap fun (o, s) =>
    let len := s.bytes.toNat
    if len > 0 then some (o.bytes.toNat, len) else none
  let sorted := nonEmpty.foldr insertCellSorted []
  coalesceCellsFast sorted

def normalizeUnsafeCellsFast : UnsafeCellStrategy → NormUnsafeCells
  | .Sized cs => .sized (normalizeCellsFast cs)
  | .Slice cs => .slice (normalizeCellsFast cs)
  | .Tuple hc tc => .tuple (normalizeCellsFast hc) (normalizeUnsafeCellsFast tc)
  | .TraitObject => .traitObject

@[simp] private theorem normalizeCellsFast_eq (cs : List (Offset × Size)) :
    normalizeCellsFast cs = normalizeCells cs := by
  simp [normalizeCellsFast, normalizeCells, coalesceCellsFast_eq]

@[simp] private theorem normalizeUnsafeCellsFast_eq (u : UnsafeCellStrategy) :
    normalizeUnsafeCellsFast u = normalizeUnsafeCells u := by
  induction u with
  | Sized cs => simp [normalizeUnsafeCellsFast, normalizeUnsafeCells]
  | Slice cs => simp [normalizeUnsafeCellsFast, normalizeUnsafeCells]
  | TraitObject => rfl
  | Tuple hc tc ih => simp [normalizeUnsafeCellsFast, normalizeUnsafeCells, ih]

def checkLayoutStrategyWfFuel (T : Type) [Target T]
    (traits : SpecMap TraitName (SpecSet TraitMethodName)) :
    Nat → LayoutStrategy → Bool
  | 0, _ => false
  | _ + 1, .Sized size _ => Target.validSize T size
  | _ + 1, .Slice size _ => Target.validSize T size
  | _ + 1, .TraitObject trait_name => traits.containsKey trait_name
  | fuel + 1, .Tuple head tail =>
    (head.checkWf T).isOk &&
    checkLayoutStrategyWfFuel T traits fuel tail &&
    !tail.isSized

private theorem checkLayoutStrategyWfFuel_sound (T : Type) [Target T] (prog : Program)
    (fuel : Nat) (lay : LayoutStrategy)
    (h : checkLayoutStrategyWfFuel T prog.traits fuel lay = true) :
    lay.checkWf T prog = .ok () := by
  induction fuel generalizing lay with
  | zero => simp [checkLayoutStrategyWfFuel] at h
  | succ fuel ih =>
    cases lay with
    | Sized size align =>
      simp only [checkLayoutStrategyWfFuel] at h
      unfold LayoutStrategy.checkWf; exact ensureWfPure_ok h
    | Slice size align =>
      simp only [checkLayoutStrategyWfFuel] at h
      unfold LayoutStrategy.checkWf; exact ensureWfPure_ok h
    | TraitObject trait_name =>
      simp only [checkLayoutStrategyWfFuel] at h
      unfold LayoutStrategy.checkWf; exact ensureWfPure_ok h
    | Tuple head tail =>
      simp only [checkLayoutStrategyWfFuel, Bool.and_eq_true] at h
      unfold LayoutStrategy.checkWf
      simp [wfM_ok_of_isOk h.1.1, ih tail h.1.2, ensureWfPure_ok h.2, bind, Except.bind]

def checkPointeeInfoWfFuel (T : Type) [Target T] (prog : Program)
    (pi : PointeeInfo) (fuel : Nat := 128) : Bool :=
  checkLayoutStrategyWfFuel T prog.traits fuel pi.layout &&
  (pi.unsafe_cells.checkWf pi.layout).isOk

theorem checkPointeeInfoWfFuel_sound (T : Type) [Target T] (prog : Program)
    (pi : PointeeInfo) (fuel : Nat := 128)
    (h : checkPointeeInfoWfFuel T prog pi fuel = true) :
    pi.checkWf T prog = .ok () := by
  simp only [checkPointeeInfoWfFuel, Bool.and_eq_true] at h
  unfold PointeeInfo.checkWf
  simp [checkLayoutStrategyWfFuel_sound T prog fuel pi.layout h.1,
    wfM_ok_of_isOk h.2, bind, Except.bind]

def collectStructFieldCellsAux (acc : List (Offset × Size)) :
    List ((Offset × Ty) × ResolvedTy) → List (Offset × Size)
  | [] => acc
  | ((off, _), sf) :: rest =>
    let acc' := match sf.pointee.unsafe_cells with
      | .Sized fcells => acc ++ shiftCells off fcells
      | _ => acc
    collectStructFieldCellsAux acc' rest

private theorem forIn_id_ok {α σ : Type} (xs : List α) (init : σ)
    (step : α → σ → Id (ForInStep σ)) (next : σ → α → σ)
    (hStep : ∀ x s, step x s = ForInStep.yield (next s x)) :
    (forIn (m := Id) xs init step).run = xs.foldl next init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, hStep x init, List.foldl_cons, Id.run, bind]
    exact ih (next init x)

private theorem collectStructFieldCellsAux_eq_foldl (xs : List ((Offset × Ty) × ResolvedTy))
    (acc : List (Offset × Size)) :
    xs.foldl (fun expected x =>
      match x.2.pointee.unsafe_cells with
      | .Sized fcells => expected ++ shiftCells x.1.1 fcells
      | _ => expected) acc = collectStructFieldCellsAux acc xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨off, fty⟩, sf⟩
    simp only [List.foldl_cons, collectStructFieldCellsAux]
    exact ih _

private theorem foldlM_structFieldCells (xs : List ((Offset × Ty) × ResolvedTy))
    (acc : List (Offset × Size)) :
    xs.foldlM (fun expected (x : (Offset × Ty) × ResolvedTy) =>
      some (match x.2.pointee.unsafe_cells with
        | .Sized fcells => expected ++ shiftCells x.1.1 fcells
        | _ => expected)) acc =
      some (collectStructFieldCellsAux acc xs) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨off, fty⟩, sf⟩
    simp only [List.foldlM_cons, collectStructFieldCellsAux, bind, Option.bind]
    exact ih _

def checkPointeeReprFuel (T : Type) [Target T] (prog : Program) (spec : AdtReprSpec)
    (ty : Ty) (pi : PointeeInfo) (fuel : Nat := 128) : Bool :=
  match ty.layout? T with
  | none => false
  | some lay =>
    (pi.layout == lay) &&
    checkPointeeInfoWfFuel T prog pi fuel &&
    AdtReprSpec.casesOn spec
      (fun fields _ isUnsafeCell isPhantomPinned _ =>
        let (specSized, specUnsized) := splitStructFields fields
        let expInhabited := fields.all (·.pointee.inhabited)
        (pi.inhabited == expInhabited) &&
        (if isUnsafeCell then
          !pi.freeze &&
          (normalizeUnsafeCellsFast pi.unsafe_cells == allNormCellsForLayout pi.layout)
        else
          let expFreeze := fields.all (·.pointee.freeze)
          (pi.freeze == expFreeze) &&
          match ty, pi.unsafe_cells, specUnsized with
          | .Tuple sizedFields _ none, .Sized cells, none =>
            let expected := collectStructFieldCellsAux [] (sizedFields.zip specSized)
            normalizeCellsFast cells == normalizeCellsFast expected
          | .Tuple sizedFields _ (some _), .Tuple headCells tailCells, some u =>
            let expected := collectStructFieldCellsAux [] (sizedFields.zip specSized)
            (normalizeCellsFast headCells == normalizeCellsFast expected) &&
            (normalizeUnsafeCellsFast tailCells == normalizeUnsafeCellsFast u.pointee.unsafe_cells)
          | _, _, _ => false) &&
        !(isPhantomPinned && pi.unpin))
      (fun fields _ isPhantomPinned =>
        let expFreeze := fields.all (·.pointee.freeze)
        pi.inhabited &&
        (pi.freeze == expFreeze) &&
        (match ty, pi.unsafe_cells with
          | .Union _ _ sz _, .Sized cells =>
            let expected : List (Offset × Size) :=
              if expFreeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]
            normalizeCellsFast cells == normalizeCellsFast expected
          | _, _ => false) &&
        !(isPhantomPinned && pi.unpin))
      (fun variants _ isPhantomPinned _ =>
        let expInhabited := variants.any fun (_, fs) => fs.all (·.pointee.inhabited)
        let expFreeze := variants.all fun (_, fs) => fs.all (·.pointee.freeze)
        (pi.inhabited == expInhabited) &&
        (pi.freeze == expFreeze) &&
        (match ty, pi.unsafe_cells with
          | .Enum vmap _ disc sz _, .Sized cells =>
            let defaultExpected : List (Offset × Size) :=
              if expFreeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]
            let expected : List (Offset × Size) :=
              match disc with
              | .Known d =>
                match vmap.get d, variants.find? (·.1 == d) with
                | some v, some (_, specFs) =>
                  if v.tagger.entries.isEmpty then
                    match v.ty with
                    | .Tuple sizedFields _ none =>
                      collectStructFieldCellsAux [] (sizedFields.zip specFs)
                    | _ => defaultExpected
                  else defaultExpected
                | _, _ => defaultExpected
              | _ => defaultExpected
            normalizeCellsFast cells == normalizeCellsFast expected
          | _, _ => false) &&
        !(isPhantomPinned && pi.unpin))
      (fun isUnsafeCell isPhantomPinned =>
        (if isUnsafeCell then
          !pi.freeze &&
          (normalizeUnsafeCellsFast pi.unsafe_cells == allNormCellsForLayout pi.layout)
        else
          !(pi.freeze && !hasNoStaticUnsafeCells (normalizeUnsafeCellsFast pi.unsafe_cells))) &&
        !(isPhantomPinned && pi.unpin)) &&
    AdtReprSpec.casesOn spec
      (fun _ _ _ _ _ =>
        if ty.metaKind == PointerMetaKind.None then
          match tyIsInhabitedFuel? fuel ty with | some inh => pi.inhabited == inh | none => false
        else true)
      (fun _ _ _ =>
        if ty.metaKind == PointerMetaKind.None then
          match tyIsInhabitedFuel? fuel ty with | some inh => pi.inhabited == inh | none => false
        else true)
      (fun _ _ _ _ =>
        if ty.metaKind == PointerMetaKind.None then
          match tyIsInhabitedFuel? fuel ty with | some inh => pi.inhabited == inh | none => false
        else true)
      (fun _ _ => true)

theorem checkPointeeReprFuel_sound (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (ty : Ty) (pi : PointeeInfo) (fuel : Nat := 128)
    (h : checkPointeeReprFuel T prog spec ty pi fuel = true) :
    checkPointeeRepr T prog spec ty pi = .ok () := by
  unfold checkPointeeReprFuel at h
  unfold checkPointeeRepr
  cases hlay : ty.layout? T with
  | none => simp [hlay] at h
  | some lay =>
    simp only [hlay, Bool.and_eq_true, normalizeCellsFast_eq, normalizeUnsafeCellsFast_eq] at h
    rcases h with ⟨⟨⟨hlayEq, hpiWf⟩, hspec⟩, htail⟩
    have hpiOk : Except.isOk (pi.checkWf T prog) = true := by
      simp [checkPointeeInfoWfFuel_sound T prog pi fuel hpiWf, Except.isOk, Except.toBool]
    simp only [bne_false_of_beq_true hlayEq, ↓reduceIte, hpiOk, Bool.not_true,
      Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
    have hInhCheck : (AdtReprSpec.casesOn spec
        (fun _ _ _ _ _ =>
          if ty.metaKind == PointerMetaKind.None then
            match tyIsInhabitedFuel? fuel ty with | some inh => pi.inhabited == inh | none => false
          else true)
        (fun _ _ _ =>
          if ty.metaKind == PointerMetaKind.None then
            match tyIsInhabitedFuel? fuel ty with | some inh => pi.inhabited == inh | none => false
          else true)
        (fun _ _ _ _ =>
          if ty.metaKind == PointerMetaKind.None then
            match tyIsInhabitedFuel? fuel ty with | some inh => pi.inhabited == inh | none => false
          else true)
        (fun _ _ => false)) = true →
        (if (ty.metaKind == PointerMetaKind.None && pi.inhabited != ty.isInhabited) = true then
          throw s!"PointeeInfo.inhabited={pi.inhabited} != Ty.isInhabited={ty.isInhabited}"
        else Except.ok ()) = .ok () := by
      intro ht
      cases spec using AdtReprSpec.casesOn <;> try exact Bool.noConfusion ht
      all_goals
        dsimp only [] at ht
        cases hmk : (ty.metaKind == PointerMetaKind.None)
        · simp
        · simp only [hmk, ↓reduceIte] at ht
          cases hinh : tyIsInhabitedFuel? fuel ty with
          | none => simp [hinh] at ht
          | some inh =>
            simp only [hinh] at ht
            rw [← tyIsInhabitedFuel?_sound fuel ty inh hinh]
            simp [bne_false_of_beq_true ht]
    cases spec using AdtReprSpec.casesOn with
    | struct fields reprOpts isUnsafeCell isPhantomPinned isUnit =>
      dsimp only [] at hspec htail ⊢
      have htailOk := hInhCheck htail
      simp only [Bool.and_eq_true] at hspec
      rcases hspec with ⟨⟨hinh, huc⟩, hpin⟩
      simp only [bne_false_of_beq_true hinh, Bool.false_eq_true, ↓reduceIte]
      have hpinClose : (if isPhantomPinned && pi.unpin then
          match (throw "PhantomPinned struct must have unpin = false" : Except String Unit) with
          | .error err => .error err
          | .ok _ =>
            if (ty.metaKind == PointerMetaKind.None && pi.inhabited != ty.isInhabited) = true then
              throw s!"PointeeInfo.inhabited={pi.inhabited} != Ty.isInhabited={ty.isInhabited}"
            else Except.ok ()
        else
          if (ty.metaKind == PointerMetaKind.None && pi.inhabited != ty.isInhabited) = true then
            throw s!"PointeeInfo.inhabited={pi.inhabited} != Ty.isInhabited={ty.isInhabited}"
          else Except.ok ()) = .ok () := by
        cases isPhantomPinned <;> cases hpu2 : pi.unpin <;>
          simp only [hpu2] at hpin ⊢ <;> try exact Bool.noConfusion hpin
        all_goals simpa using htailOk
      cases isUnsafeCell
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at huc
        rcases huc with ⟨hfrz, hcells⟩
        simp only [bne_false_of_beq_true hfrz, Bool.false_eq_true, ↓reduceIte]
        cases ty <;> try (cases (splitStructFields fields).2 <;> cases pi.unsafe_cells <;> simp at hcells)
        rename_i sizedFields head unsizedField
        cases unsizedField with
        | none =>
          cases hsu : (splitStructFields fields).2 <;> cases hpu : pi.unsafe_cells <;>
            simp only [hsu, hpu] at hcells hpinClose ⊢ <;> try exact Bool.noConfusion hcells
          rw [forIn_wfM_ok (sizedFields.zip (splitStructFields fields).1) [] _
            (fun expected x => some (match x.2.pointee.unsafe_cells with
              | .Sized fcells => expected ++ shiftCells x.1.1 fcells
              | _ => expected))
            (collectStructFieldCellsAux [] (sizedFields.zip (splitStructFields fields).1))
            (foldlM_structFieldCells _ _)]
          · dsimp only []
            simp only [bne_false_of_beq_true hcells, Bool.false_eq_true, ↓reduceIte]
            exact hpinClose
          · rintro ⟨⟨off, _⟩, sf⟩ s s' _ hnext
            simp only [Option.some.injEq] at hnext
            subst hnext
            cases sf.pointee.unsafe_cells <;> rfl
        | some uTy =>
          cases hsu : (splitStructFields fields).2 <;> cases hpu : pi.unsafe_cells <;>
            simp only [hsu, hpu] at hcells hpinClose ⊢ <;> try exact Bool.noConfusion hcells
          simp only [Bool.and_eq_true] at hcells
          rw [forIn_wfM_ok (sizedFields.zip (splitStructFields fields).1) [] _
            (fun expected x => some (match x.2.pointee.unsafe_cells with
              | .Sized fcells => expected ++ shiftCells x.1.1 fcells
              | _ => expected))
            (collectStructFieldCellsAux [] (sizedFields.zip (splitStructFields fields).1))
            (foldlM_structFieldCells _ _)]
          · dsimp only []
            simp only [bne_false_of_beq_true hcells.1, bne_false_of_beq_true hcells.2,
              Bool.false_eq_true, ↓reduceIte]
            exact hpinClose
          · rintro ⟨⟨off, _⟩, sf⟩ s s' _ hnext
            simp only [Option.some.injEq] at hnext
            subst hnext
            cases sf.pointee.unsafe_cells <;> rfl
      · simp only [↓reduceIte]
        simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at huc
        simp only [huc.1, bne_false_of_beq_true huc.2, Bool.false_eq_true, ↓reduceIte]
        exact hpinClose
    | union fields reprOpts isPhantomPinned =>
      dsimp only [] at hspec htail ⊢
      have htailOk := hInhCheck htail
      simp only [Bool.and_eq_true] at hspec
      rcases hspec with ⟨⟨⟨hinh, hfrz⟩, hcells⟩, hpin⟩
      simp only [hinh] at htailOk
      simp only [hinh, Bool.not_true, Bool.false_eq_true, bne_false_of_beq_true hfrz, ↓reduceIte]
      cases ty <;> cases hpu : pi.unsafe_cells <;> simp only [hpu] at hcells htailOk ⊢ <;>
        try exact Bool.noConfusion hcells
      simp only [bne_false_of_beq_true hcells, Bool.false_eq_true, ↓reduceIte]
      cases isPhantomPinned <;> cases hpu2 : pi.unpin <;>
        simp only [hpu2] at hpin ⊢ <;> try exact Bool.noConfusion hpin
      all_goals simpa using htailOk
    | enum variants reprOpts isPhantomPinned expDisc? =>
      dsimp only [] at hspec htail ⊢
      have htailOk := hInhCheck htail
      simp only [Bool.and_eq_true] at hspec
      rcases hspec with ⟨⟨⟨hinh, hfrz⟩, hcells⟩, hpin⟩
      simp only [bne_false_of_beq_true hinh, bne_false_of_beq_true hfrz, Bool.false_eq_true, ↓reduceIte]
      have hpinCloseEnum : (if isPhantomPinned && pi.unpin then
          match (throw "PhantomPinned enum must have unpin = false" : Except String Unit) with
          | .error err => .error err
          | .ok _ =>
            if (ty.metaKind == PointerMetaKind.None && pi.inhabited != ty.isInhabited) = true then
              throw s!"PointeeInfo.inhabited={pi.inhabited} != Ty.isInhabited={ty.isInhabited}"
            else Except.ok ()
        else
          if (ty.metaKind == PointerMetaKind.None && pi.inhabited != ty.isInhabited) = true then
            throw s!"PointeeInfo.inhabited={pi.inhabited} != Ty.isInhabited={ty.isInhabited}"
          else Except.ok ()) = .ok () := by
        cases isPhantomPinned <;> cases hpu2 : pi.unpin <;>
          simp only [hpu2] at hpin ⊢ <;> try exact Bool.noConfusion hpin
        all_goals simpa using htailOk
      cases ty <;> cases hpu : pi.unsafe_cells <;> simp only [hpu] at hcells hpinCloseEnum ⊢ <;>
        try exact Bool.noConfusion hcells
      rename_i vmap _ disc _ _ _
      have hbn := bne_false_of_beq_true hcells
      cases disc with
      | Invalid | Branch _ _ _ _ =>
        simp only [hbn, Bool.false_eq_true, ↓reduceIte]
        exact hpinCloseEnum
      | Known d =>
        dsimp only [] at hbn ⊢
        obtain ⟨ov, hget⟩ : ∃ ov, vmap.get d = ov := ⟨_, rfl⟩
        cases ov with
        | none =>
          simp only [hget] at hbn ⊢
          simp only [hbn, Bool.false_eq_true, ↓reduceIte]; exact hpinCloseEnum
        | some v =>
          obtain ⟨ofind, hfind⟩ : ∃ ofind, List.find? (fun x => x.1 == d) variants = ofind := ⟨_, rfl⟩
          cases ofind with
          | none =>
            simp only [hget, hfind] at hbn ⊢
            simp only [hbn, Bool.false_eq_true, ↓reduceIte]; exact hpinCloseEnum
          | some pair =>
            rcases pair with ⟨_, specFs⟩
            simp only [hget, hfind] at hbn ⊢
            obtain ⟨btag, htag⟩ : ∃ btag, v.tagger.entries.isEmpty = btag := ⟨_, rfl⟩
            cases btag with
            | false =>
              simp only [htag, Bool.false_eq_true, ↓reduceIte] at hbn ⊢
              simp only [hbn, Bool.false_eq_true, ↓reduceIte]; exact hpinCloseEnum
            | true =>
              simp only [htag, ↓reduceIte] at hbn ⊢
              obtain ⟨vt, hvty⟩ : ∃ vt, v.ty = vt := ⟨_, rfl⟩
              cases vt with
              | Tuple sizedFields _ uf =>
                simp only [hvty] at hbn ⊢
                cases uf with
                | some _ => simp only [hbn, Bool.false_eq_true, ↓reduceIte]; exact hpinCloseEnum
                | none =>
                  dsimp only [] at hbn ⊢
                  split
                  · rename_i hbad
                    rw [forIn_id_ok (sizedFields.zip specFs) [] _
                      (fun expected x => match x.2.pointee.unsafe_cells with
                        | .Sized fcells => expected ++ shiftCells x.1.1 fcells
                        | _ => expected)
                      (by rintro ⟨⟨_, _⟩, sf⟩ s; cases sf.pointee.unsafe_cells <;> rfl),
                      collectStructFieldCellsAux_eq_foldl] at hbad
                    rw [hbn] at hbad
                    exact Bool.noConfusion hbad
                  · exact hpinCloseEnum
              | _ =>
                simp only [hvty] at hbn ⊢
                simp only [hbn, Bool.false_eq_true, ↓reduceIte]; exact hpinCloseEnum
    | _ isUnsafeCell isPhantomPinned =>
      dsimp only [] at hspec ⊢
      simp only [Bool.and_eq_true] at hspec
      rcases hspec with ⟨huc, hpin⟩
      cases isUnsafeCell
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at huc ⊢
        simp only [huc, Bool.false_eq_true, ↓reduceIte]
        cases isPhantomPinned <;> cases hpu2 : pi.unpin <;>
          simp only [hpu2] at hpin ⊢ <;> first | exact Bool.noConfusion hpin | simp
      · simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at huc ⊢
        simp only [huc.1, bne_false_of_beq_true huc.2, Bool.false_eq_true, ↓reduceIte]
        cases isPhantomPinned <;> cases hpu2 : pi.unpin <;>
          simp only [hpu2] at hpin ⊢ <;> first | exact Bool.noConfusion hpin | simp

def checkAdtHasReprFuel (T : Type) [Target T] (prog : Program) (spec : AdtReprSpec)
    (r : ResolvedTy) (cEnumMinBytes : Nat := 4) (fuel : Nat := 128) : Bool :=
  checkTyWfFuel T prog r.ty fuel &&
  (checkAdtKindHasRepr T spec r.ty cEnumMinBytes).isOk &&
  checkPointeeReprFuel T prog spec r.ty r.pointee fuel

theorem checkAdtHasReprFuel_sound (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (r : ResolvedTy) (cEnumMinBytes : Nat := 4) (fuel : Nat := 128)
    (h : checkAdtHasReprFuel T prog spec r cEnumMinBytes fuel = true) :
    AdtHasRepr T prog spec r cEnumMinBytes := by
  simp only [checkAdtHasReprFuel, Bool.and_eq_true] at h
  exact {
    ty_wf := checkTyWfFuel_sound T prog r.ty fuel h.1.1
    kind_ok := wfM_ok_of_isOk h.1.2
    pointee_ok := checkPointeeReprFuel_sound T prog spec r.ty r.pointee fuel h.2
  }

def checkBundleOracleFuel (T : Type) [Target T] (prog : Program) (bundle : PolyBundle)
    (fuel : Nat := 128) : Bool :=
  (checkNoConflictingOracleEntries bundle.oracle.entries).isOk &&
  let fresh := bundle.withFreshClosures
  fresh.oracle.entries.all fun e =>
    match buildEntrySpecFresh? T fresh e with
    | .ok (spec, r) => checkAdtHasReprFuel T prog spec r fresh.cEnumMinBytes fuel
    | .error _ => false

theorem checkBundleOracleFuel_sound (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (fuel : Nat := 128)
    (h : checkBundleOracleFuel T prog bundle fuel = true) :
    OracleValid T prog bundle := by
  simp only [checkBundleOracleFuel, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hnoConf, hentries⟩
  refine ⟨checkNoConflictingOracleEntries_sound bundle.oracle.entries (wfM_ok_of_isOk hnoConf), ?_⟩
  intro entry hmem
  have hmemFresh : entry ∈ bundle.withFreshClosures.oracle.entries := hmem
  have he := hentries entry hmemFresh
  cases hb : buildEntrySpecFresh? T bundle.withFreshClosures entry with
  | error _ => simp [hb] at he
  | ok sr =>
    rcases sr with ⟨spec, r⟩
    simp only [hb] at he
    exact ⟨spec, r, hb, checkAdtHasReprFuel_sound T prog spec r bundle.cEnumMinBytes fuel he⟩

def verifyFixedOracleFuel (T : Type) [Target T] (bundle : PolyBundle)
    (fuel : Nat := 128) : Bool :=
  checkBundleOracleFuel T (traitsStubProgram bundle) bundle fuel

theorem verifyFixedOracleFuel_sound (T : Type) [Target T] (bundle : PolyBundle)
    (fuel : Nat := 128)
    (h : verifyFixedOracleFuel T bundle fuel = true) :
    OracleValid T (traitsStubProgram bundle) bundle :=
  checkBundleOracleFuel_sound T (traitsStubProgram bundle) bundle fuel h

/-! ### `prog.traits`-Invariance of `Ty.Wf`, `AdtHasRepr`, and `OracleValid` -/

private theorem layoutStrategy_checkWf_congr_traits (T : Type) [Target T]
    {p1 p2 : Program} (ht : p1.traits = p2.traits) (lay : LayoutStrategy) :
    lay.checkWf T p1 = lay.checkWf T p2 := by
  induction lay with
  | Sized _ _ | Slice _ _ => rfl
  | TraitObject tn => simp [LayoutStrategy.checkWf, ht]
  | Tuple head tail ih => simp [LayoutStrategy.checkWf, ih]

private theorem pointeeInfo_checkWf_congr_traits (T : Type) [Target T]
    {p1 p2 : Program} (ht : p1.traits = p2.traits) (pi : PointeeInfo) :
    pi.checkWf T p1 = pi.checkWf T p2 := by
  simp [PointeeInfo.checkWf, layoutStrategy_checkWf_congr_traits T ht]

private theorem ptrType_checkWf_congr_traits (T : Type) [Target T]
    {p1 p2 : Program} (ht : p1.traits = p2.traits) (pt : PtrType) :
    pt.checkWf T p1 = pt.checkWf T p2 := by
  cases pt with
  | Ref _ pi | Box pi => exact pointeeInfo_checkWf_congr_traits T ht pi
  | Raw mk =>
    cases mk with
    | VTablePointer tn => simp [PtrType.checkWf, ht]
    | None | ElementCount => rfl
  | FnPtr => rfl
  | VTablePtr tn => simp [PtrType.checkWf, ht]

private theorem ty_checkWf_congr_traits_aux (T : Type) [Target T]
    {p1 p2 : Program} (ht : p1.traits = p2.traits) :
    ∀ (n : Nat) (ty : Ty), sizeOf ty ≤ n → ty.checkWf T p1 = ty.checkWf T p2
  | 0, ty, hle => by
    cases ty <;> simp at hle
  | n + 1, ty, hle => by
    cases ty with
    | Int int_type =>
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      congr 1; funext _
      (conv => lhs; whnf); (conv => rhs; whnf)
      cases (Ty.Int int_type).layout? T with
      | none => rfl
      | some lay => simp only [layoutStrategy_checkWf_congr_traits T ht lay]
    | Bool =>
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      (conv => lhs; whnf); (conv => rhs; whnf)
      simp only [layoutStrategy_checkWf_congr_traits T ht _]
    | Ptr ptr_type =>
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      rw [ptrType_checkWf_congr_traits T ht ptr_type]
      congr 1; funext _
      (conv => lhs; whnf); (conv => rhs; whnf)
      cases (Ty.Ptr ptr_type).layout? T with
      | none => rfl
      | some lay => simp only [layoutStrategy_checkWf_congr_traits T ht lay]
    | PatternedPrim inner pat =>
      have hlt : sizeOf inner ≤ n := by simp at hle; omega
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      rw [ty_checkWf_congr_traits_aux T ht n inner hlt]
      congr 1; funext _
      cases inner with
      | Int int_ty =>
        cases pat with
        | PatternedInt niches =>
          dsimp only []
          congr 1; funext _
          (conv => lhs; whnf); (conv => rhs; whnf)
          cases (Ty.PatternedPrim (.Int int_ty) (.PatternedInt niches)).layout? T with
          | none => rfl
          | some lay => simp only [layoutStrategy_checkWf_congr_traits T ht lay]
        | PatternedPtrNonNull => rfl
      | Ptr ptr_ty =>
        cases ptr_ty <;> cases pat <;> try rfl
        dsimp only [bind, Except.bind]
        (conv => lhs; whnf); (conv => rhs; whnf)
        rename_i mk
        cases (Ty.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull).layout? T with
        | none => rfl
        | some lay => simp only [layoutStrategy_checkWf_congr_traits T ht lay]
      | _ => rfl
    | Tuple sized_fields sized_head_layout unsized_field =>
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      have hatt : Ty.attachTupleFieldsWf T p1 sized_fields =
          Ty.attachTupleFieldsWf T p2 sized_fields := by
        rw [attachTupleFieldsWf_eq_map, attachTupleFieldsWf_eq_map]
        apply List.map_congr_left
        rintro ⟨off, fty⟩ hmem
        have hfSz := List.sizeOf_lt_of_mem hmem
        have hlt : sizeOf fty ≤ n := by simp at hfSz hle; omega
        dsimp only []
        rw [ty_checkWf_congr_traits_aux T ht n fty hlt]
      have huf : Ty.checkUnsizedFieldWf T p1 unsized_field =
          Ty.checkUnsizedFieldWf T p2 unsized_field := by
        rw [Ty.checkUnsizedFieldWf.eq_def, @Ty.checkUnsizedFieldWf.eq_def T _ p2]
        cases unsized_field with
        | none => rfl
        | some u =>
          have hlt : sizeOf u ≤ n := by simp at hle; omega
          dsimp only []
          rw [ty_checkWf_congr_traits_aux T ht n u hlt]
      rw [hatt]
      congr 1; funext _
      rw [huf]
      congr 1; funext _
      congr 1; funext _
      congr 1; funext _
      cases sized_head_layout.packed_align.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        (conv => lhs; whnf); (conv => rhs; whnf)
        cases (Ty.Tuple sized_fields sized_head_layout unsized_field).layout? T with
        | none => rfl
        | some lay => simp only [layoutStrategy_checkWf_congr_traits T ht lay]
      · simp only [↓reduceIte]
        congr 1; funext _
        (conv => lhs; whnf); (conv => rhs; whnf)
        cases (Ty.Tuple sized_fields sized_head_layout unsized_field).layout? T with
        | none => rfl
        | some lay => simp only [layoutStrategy_checkWf_congr_traits T ht lay]
    | Array elem count =>
      have hlt : sizeOf elem ≤ n := by simp at hle; omega
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      rw [ty_checkWf_congr_traits_aux T ht n elem hlt]
      congr 1; funext _
      congr 1; funext _
      cases hel : elem.layout? T with
      | none => rfl
      | some lay =>
        cases lay <;> try rfl
        dsimp only [bind, Except.bind]
        (conv => lhs; whnf); (conv => rhs; whnf)
        cases (Ty.Array elem count).layout? T with
        | none => rfl
        | some alay => simp only [layoutStrategy_checkWf_congr_traits T ht alay]
    | Slice elem =>
      have hlt : sizeOf elem ≤ n := by simp at hle; omega
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      rw [ty_checkWf_congr_traits_aux T ht n elem hlt]
      congr 1; funext _
      cases hel : elem.layout? T with
      | none => rfl
      | some lay =>
        cases lay <;> try rfl
        dsimp only [bind, Except.bind]
        (conv => lhs; whnf); (conv => rhs; whnf)
        cases (Ty.Slice elem).layout? T with
        | none => rfl
        | some slay => simp only [layoutStrategy_checkWf_congr_traits T ht slay]
    | Union fields chunks size align =>
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      have huf : Ty.checkUnionFieldsWf T p1 fields size =
          Ty.checkUnionFieldsWf T p2 fields size := by
        have hsub : ∀ fs, (∀ x ∈ fs, sizeOf x < sizeOf fields) →
            Ty.checkUnionFieldsWf T p1 fs size = Ty.checkUnionFieldsWf T p2 fs size := by
          intro fs hfs
          induction fs with
          | nil => rw [Ty.checkUnionFieldsWf.eq_def, @Ty.checkUnionFieldsWf.eq_def T _ p2]
          | cons hd rest ih =>
            rcases hd with ⟨off, fty⟩
            have hfSz := hfs (off, fty) (.head rest)
            have hlt : sizeOf fty ≤ n := by simp at hfSz hle; omega
            rw [Ty.checkUnionFieldsWf.eq_def, @Ty.checkUnionFieldsWf.eq_def T _ p2]
            dsimp only []
            rw [ty_checkWf_congr_traits_aux T ht n fty hlt,
                ih (fun y hy => hfs y (.tail _ hy))]
        exact hsub fields (fun _ hmem => List.sizeOf_lt_of_mem hmem)
      rw [huf]
      cases Ty.checkUnionFieldsWf T p2 fields size with
      | error _ => rfl
      | ok _ =>
        dsimp only [bind, Except.bind]
        split
        · rfl
        · split
          · rfl
          · (conv => lhs; whnf); (conv => rhs; whnf)
            simp only [layoutStrategy_checkWf_congr_traits T ht _]
    | Enum variants discriminant_ty discriminator size align =>
      cases variants with | mk variantEntries =>
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      have hev : Ty.checkEnumVariantsWf T p1 variantEntries discriminant_ty size align =
          Ty.checkEnumVariantsWf T p2 variantEntries discriminant_ty size align := by
        have hsub : ∀ vs, (∀ x ∈ vs, sizeOf x < sizeOf variantEntries) →
            Ty.checkEnumVariantsWf T p1 vs discriminant_ty size align =
            Ty.checkEnumVariantsWf T p2 vs discriminant_ty size align := by
          intro vs hvs
          induction vs with
          | nil => rw [Ty.checkEnumVariantsWf.eq_def, @Ty.checkEnumVariantsWf.eq_def T _ p2]
          | cons hd rest ih =>
            rcases hd with ⟨d, ⟨vty, vtagger⟩⟩
            have hvSz := hvs (d, ⟨vty, vtagger⟩) (.head rest)
            have hlt : sizeOf vty ≤ n := by
              simp [SpecMap.mk.sizeOf_spec] at hvSz hle; omega
            rw [Ty.checkEnumVariantsWf.eq_def, @Ty.checkEnumVariantsWf.eq_def T _ p2]
            dsimp only []
            have hvar : Ty.checkVariantWf T p1 ⟨vty, vtagger⟩ size align =
                Ty.checkVariantWf T p2 ⟨vty, vtagger⟩ size align := by
              rw [Ty.checkVariantWf.eq_def, @Ty.checkVariantWf.eq_def T _ p2]
              dsimp only []
              rw [ty_checkWf_congr_traits_aux T ht n vty hlt]
            rw [hvar, ih (fun y hy => hvs y (.tail _ hy))]
        exact hsub variantEntries (fun _ hmem => List.sizeOf_lt_of_mem hmem)
      congr 1; funext _
      rw [hev]
      cases Ty.checkEnumVariantsWf T p2 variantEntries discriminant_ty size align with
      | error _ => rfl
      | ok _ =>
        dsimp only [bind, Except.bind]
        cases discriminator.checkWf size ⟨variantEntries⟩ with
        | error _ => rfl
        | ok _ =>
          dsimp only []
          cases MiniRust.checkEnumVariantsLocalGaloisWf T discriminator variantEntries with
          | error _ => rfl
          | ok _ =>
            dsimp only []
            cases MiniRust.checkDiscrTagsLeDefined ⟨variantEntries⟩ [] discriminator with
            | error _ => rfl
            | ok _ =>
              dsimp only []
              (conv => lhs; whnf); (conv => rhs; whnf)
              simp only [layoutStrategy_checkWf_congr_traits T ht _]
    | TraitObject trait_name =>
      rw [Ty.checkWf.eq_def, @Ty.checkWf.eq_def T _ p2]
      dsimp only []
      rw [ht]
      congr 1; funext _
      (conv => lhs; whnf); (conv => rhs; whnf)
      simp only [layoutStrategy_checkWf_congr_traits T ht _]

theorem AdtHasRepr.of_traits_eq (T : Type) [Target T]
    {p1 p2 : Program} {spec : AdtReprSpec} {r : ResolvedTy} {cEnumMinBytes : Nat}
    (ht : p1.traits = p2.traits)
    (h : AdtHasRepr T p1 spec r cEnumMinBytes) :
    AdtHasRepr T p2 spec r cEnumMinBytes := by
  refine {
    ty_wf := ?_
    kind_ok := h.kind_ok
    pointee_ok := ?_
  }
  · have hwf := h.ty_wf
    unfold Ty.Wf at hwf ⊢
    rw [← ty_checkWf_congr_traits_aux T ht (sizeOf r.ty) r.ty (Nat.le_refl _)]
    exact hwf
  · have hpo := h.pointee_ok
    unfold checkPointeeRepr at hpo ⊢
    rw [← pointeeInfo_checkWf_congr_traits T ht r.pointee]
    exact hpo

theorem OracleValid.of_traits_eq (T : Type) [Target T]
    {prog1 prog2 : Program} (bundle : PolyBundle)
    (ht : prog1.traits = prog2.traits)
    (h : OracleValid T prog1 bundle) :
    OracleValid T prog2 bundle :=
  ⟨h.1, fun entry hmem =>
    let ⟨spec, r, hb, hrepr⟩ := h.2 entry hmem
    ⟨spec, r, hb, AdtHasRepr.of_traits_eq T ht hrepr⟩⟩

end FastOracleValid

end MiniRust.Poly
