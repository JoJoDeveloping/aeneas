import PolyMiniRust.Resolve
import Proofs.PolyMiniRust.MonoCertBeq
import Proofs.LLBC.Poly.ReprInversion
import Proofs.LLBC.Poly.MonoSound

/-!
# Cycle-Stub Freedom and Canonical `dyn`-Key `BEq` Equality for `resolvePoly?`

Provides:
- `Ord` / `LawfulEqOrd` / `SpecMap` lookup lemmas and `LawfulBEq` / `ReflBEq` / `EquivBEq`
  instances for `MiniRust` and `MiniRust.Poly` key/environment types
- `OracleNoCycleStubs`, `TraitRefAllTy`, `EnvNoCycleStubs`, `EnvNoCycleStubs.empty`,
  `resolvePoly?_noCycleStubs`, `resolveTraitRef?_noCycleStubs`
- Canonical `dynAssocTraitArgs` and `rawUnpin?` / `rawUnsafeUnpin?` normalization
  (`ResolvedTyDynKeysNorm`, `TraitRefDynKeysNorm`, `EnvDynKeysNorm`), preserved
  unconditionally by `resolvePoly?` and `resolveTraitRef?`
- `monoEnv_eq_of_beq_noCycleStubs_norm` and `resolvePolyTy?_eq_of_beq_noCycleStubs_norm`.
-/

namespace LLBC.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  FnName GlobalName VTableName TraitName TraitMethodName LocalName BbName Offset Target)
open MiniRust.Poly

/-! ## Section 1: `Ord`, `SpecMap`, `LawfulBEq`, `ReflBEq`, and `EquivBEq` Instances -/

section LawfulBEqInstances

private theorem bool_rec_false_self {x y : Bool} (hx : x = true) (hy : y = true) :
    Bool.rec false y x = true := by
  subst hx; subst hy; rfl

mutual
  private theorem fnDefKey_beq_self : ∀ (k : FnDefKey), FnDefKey.beq k k = true
    | .fun f ts cs => by
      simp [FnDefKey.beq, nominalTyKey_beqList_self ts]
    | .trait t m s ts cs => by
      simp [FnDefKey.beq, nominalTyKey_beqOpt_self s, nominalTyKey_beqList_self ts]
    | .builtin g ts cs => by
      simp [FnDefKey.beq, nominalTyKey_beqList_self ts]
    | .generic => by simp [FnDefKey.beq]

  private theorem nominalTyKey_beq_self : ∀ (k : NominalTyKey), NominalTyKey.beq k k = true
    | .int _ _ | .bool | .char | .rawByte | .never | .str
    | .vtablePtr _ | .float _ | .unsupported _ | .unknown => by simp [NominalTyKey.beq]
    | .ref _ p | .rawPtr _ p | .array p _ | .pattern p _ => by
      simp [NominalTyKey.beq, nominalTyKey_beq_self p]
    | .nonNull p | .dynMetadata p | .slice p | .ptrMetadata p => by
      simp [NominalTyKey.beq, nominalTyKey_beq_self p]
    | .box p a? => by
      simp [NominalTyKey.beq, nominalTyKey_beq_self p, nominalTyKey_beqOpt_self a?]
    | .fnDef fk => by simp [NominalTyKey.beq, fnDefKey_beq_self fk]
    | .fnPtr _ ins out? _ => by
      simp [NominalTyKey.beq, nominalTyKey_beqList_self ins, nominalTyKey_beqOpt_self out?]
    | .dynTrait _ _ _ _ _ _ as ata => by
      simp [NominalTyKey.beq, nominalTyKey_beqAssocList_self as, nominalTyKey_beqAssocTraitArgs_self ata]
    | .adt _ ts _ => by
      simp [NominalTyKey.beq, nominalTyKey_beqList_self ts]

  private theorem nominalTyKey_beqOpt_self :
      ∀ (a? : Option NominalTyKey), NominalTyKey.beqOpt a? a? = true
    | none => by simp [NominalTyKey.beqOpt]
    | some a => by simp [NominalTyKey.beqOpt, nominalTyKey_beq_self a]

  private theorem nominalTyKey_beqList_self :
      ∀ (ts : List NominalTyKey), NominalTyKey.beqList ts ts = true
    | [] => by simp [NominalTyKey.beqList]
    | t :: ts => by
      simp [NominalTyKey.beqList, nominalTyKey_beq_self t, nominalTyKey_beqList_self ts]

  private theorem nominalTyKey_beqAssocList_self :
      ∀ (xs : List (Nat × Nat × List Nat × Option NominalTyKey)),
        NominalTyKey.beqAssocList xs xs = true
    | [] => by simp [NominalTyKey.beqAssocList]
    | (t, a, sp, v) :: r => by
      simp [NominalTyKey.beqAssocList, nominalTyKey_beqOpt_self v, nominalTyKey_beqAssocList_self r]

  private theorem nominalTyKey_beqAssocTraitArgs_self :
      ∀ (xs : List (Option (List NominalTyKey × List Int))),
        NominalTyKey.beqAssocTraitArgs xs xs = true
    | [] => by simp [NominalTyKey.beqAssocTraitArgs]
    | none :: r => by simp [NominalTyKey.beqAssocTraitArgs, nominalTyKey_beqAssocTraitArgs_self r]
    | some (ts, cs) :: r => by
      simp [NominalTyKey.beqAssocTraitArgs, nominalTyKey_beqList_self ts,
        nominalTyKey_beqAssocTraitArgs_self r]
end

mutual
  private theorem fnDefKey_eq_of_beq : ∀ {k1 k2 : FnDefKey}, FnDefKey.beq k1 k2 = true → k1 = k2
    | .fun f1 ts1 cs1, .fun f2 ts2 cs2, h => by
      simp only [FnDefKey.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, nominalTyKey_eq_of_beqList h.2]
    | .trait t1 m1 s1 ts1 cs1, .trait t2 m2 s2 ts2 cs2, h => by
      simp only [FnDefKey.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1, h.1.1.1.2, nominalTyKey_eq_of_beqOpt h.1.1.2, h.1.2,
          nominalTyKey_eq_of_beqList h.2]
    | .builtin g1 ts1 cs1, .builtin g2 ts2 cs2, h => by
      simp only [FnDefKey.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, nominalTyKey_eq_of_beqList h.2]
    | .generic, .generic, _ => rfl
    | .fun .., .trait .., h | .fun .., .builtin .., h | .fun .., .generic, h
    | .trait .., .fun .., h | .trait .., .builtin .., h | .trait .., .generic, h
    | .builtin .., .fun .., h | .builtin .., .trait .., h | .builtin .., .generic, h
    | .generic, .fun .., h | .generic, .trait .., h | .generic, .builtin .., h => by
      simp [FnDefKey.beq] at h

  private theorem nominalTyKey_eq_of_beq :
      ∀ {k1 k2 : NominalTyKey}, NominalTyKey.beq k1 k2 = true → k1 = k2
    | .int a pa, k2, h => by
      cases k2 with
      | int b pb => simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .bool, k2, h => by cases k2 <;> first | rfl | simp [NominalTyKey.beq] at h
    | .char, k2, h => by cases k2 <;> first | rfl | simp [NominalTyKey.beq] at h
    | .rawByte, k2, h => by cases k2 <;> first | rfl | simp [NominalTyKey.beq] at h
    | .never, k2, h => by cases k2 <;> first | rfl | simp [NominalTyKey.beq] at h
    | .str, k2, h => by cases k2 <;> first | rfl | simp [NominalTyKey.beq] at h
    | .ref m1 p1, k2, h => by
      cases k2 with
      | ref m2 p2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, nominalTyKey_eq_of_beq h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .rawPtr m1 p1, k2, h => by
      cases k2 with
      | rawPtr m2 p2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, nominalTyKey_eq_of_beq h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .box p1 a1, k2, h => by
      cases k2 with
      | box p2 a2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true] at h
        rw [nominalTyKey_eq_of_beq h.1, nominalTyKey_eq_of_beqOpt h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .nonNull p1, k2, h => by
      cases k2 with
      | nonNull p2 => simp only [NominalTyKey.beq] at h; exact congrArg NominalTyKey.nonNull (nominalTyKey_eq_of_beq h)
      | _ => simp [NominalTyKey.beq] at h
    | .dynMetadata p1, k2, h => by
      cases k2 with
      | dynMetadata p2 => simp only [NominalTyKey.beq] at h; exact congrArg NominalTyKey.dynMetadata (nominalTyKey_eq_of_beq h)
      | _ => simp [NominalTyKey.beq] at h
    | .vtablePtr t1, k2, h => by
      cases k2 with
      | vtablePtr t2 => simp only [NominalTyKey.beq, beq_iff_eq] at h; rw [h]
      | _ => simp [NominalTyKey.beq] at h
    | .fnDef fk1, k2, h => by
      cases k2 with
      | fnDef fk2 => simp only [NominalTyKey.beq] at h; exact congrArg NominalTyKey.fnDef (fnDefKey_eq_of_beq h)
      | _ => simp [NominalTyKey.beq] at h
    | .fnPtr a1 i1 o1 b1, k2, h => by
      cases k2 with
      | fnPtr a2 i2 o2 b2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.1, h.1.1.2, nominalTyKey_eq_of_beqList h.1.2, nominalTyKey_eq_of_beqOpt h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .array e1 l1, k2, h => by
      cases k2 with
      | array e2 l2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, nominalTyKey_eq_of_beq h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .slice e1, k2, h => by
      cases k2 with
      | slice e2 => simp only [NominalTyKey.beq] at h; exact congrArg NominalTyKey.slice (nominalTyKey_eq_of_beq h)
      | _ => simp [NominalTyKey.beq] at h
    | .pattern b1 p1, k2, h => by
      cases k2 with
      | pattern b2 p2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, nominalTyKey_eq_of_beq h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .ptrMetadata p1, k2, h => by
      cases k2 with
      | ptrMetadata p2 => simp only [NominalTyKey.beq] at h; exact congrArg NominalTyKey.ptrMetadata (nominalTyKey_eq_of_beq h)
      | _ => simp [NominalTyKey.beq] at h
    | .dynTrait t1 f1 u1 ru1 ruu1 at1 as1 ata1, k2, h => by
      cases k2 with
      | dynTrait t2 f2 u2 ru2 ruu2 at2 as2 ata2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
            h.1.1.1.2, h.1.1.2, nominalTyKey_eq_of_beqAssocList h.1.2,
            nominalTyKey_eq_of_beqAssocTraitArgs h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .adt d1 ts1 cs1, k2, h => by
      cases k2 with
      | adt d2 ts2 cs2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, nominalTyKey_eq_of_beqList h.2]
      | _ => simp [NominalTyKey.beq] at h
    | .float n1, k2, h => by
      cases k2 with
      | float n2 => simp only [NominalTyKey.beq, beq_iff_eq] at h; rw [h]
      | _ => simp [NominalTyKey.beq] at h
    | .unsupported m1, k2, h => by
      cases k2 with
      | unsupported m2 => simp only [NominalTyKey.beq, beq_iff_eq] at h; rw [h]
      | _ => simp [NominalTyKey.beq] at h
    | .unknown, k2, h => by cases k2 <;> first | rfl | simp [NominalTyKey.beq] at h

  private theorem nominalTyKey_eq_of_beqOpt :
      ∀ {a1 a2 : Option NominalTyKey}, NominalTyKey.beqOpt a1 a2 = true → a1 = a2
    | none, none, _ => rfl
    | some a1, some a2, h => by
      simp only [NominalTyKey.beqOpt] at h; exact congrArg some (nominalTyKey_eq_of_beq h)
    | none, some _, h | some _, none, h => by simp [NominalTyKey.beqOpt] at h

  private theorem nominalTyKey_eq_of_beqList :
      ∀ {xs ys : List NominalTyKey}, NominalTyKey.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [NominalTyKey.beqList, Bool.and_eq_true] at h
      rw [nominalTyKey_eq_of_beq h.1, nominalTyKey_eq_of_beqList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [NominalTyKey.beqList] at h

  private theorem nominalTyKey_eq_of_beqAssocList :
      ∀ {xs ys : List (Nat × Nat × List Nat × Option NominalTyKey)},
        NominalTyKey.beqAssocList xs ys = true → xs = ys
    | [], [], _ => rfl
    | (t1, a1, s1, v1) :: r1, (t2, a2, s2, v2) :: r2, h => by
      simp only [NominalTyKey.beqAssocList, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, nominalTyKey_eq_of_beqOpt h.1.2,
          nominalTyKey_eq_of_beqAssocList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [NominalTyKey.beqAssocList] at h

  private theorem nominalTyKey_eq_of_beqAssocTraitArgs :
      ∀ {xs ys : List (Option (List NominalTyKey × List Int))},
        NominalTyKey.beqAssocTraitArgs xs ys = true → xs = ys
    | [], [], _ => rfl
    | none :: r1, none :: r2, h => by
      simp only [NominalTyKey.beqAssocTraitArgs] at h
      exact congrArg (none :: ·) (nominalTyKey_eq_of_beqAssocTraitArgs h)
    | some (ts1, cs1) :: r1, some (ts2, cs2) :: r2, h => by
      simp only [NominalTyKey.beqAssocTraitArgs, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, nominalTyKey_eq_of_beqList h.1.2, nominalTyKey_eq_of_beqAssocTraitArgs h.2]
    | [], _ :: _, h | _ :: _, [], h | none :: _, some _ :: _, h | some _ :: _, none :: _, h => by
      simp [NominalTyKey.beqAssocTraitArgs] at h
end

instance : LawfulBEq FnDefKey where
  eq_of_beq h := fnDefKey_eq_of_beq h
  rfl := fnDefKey_beq_self _

instance : LawfulBEq NominalTyKey where
  eq_of_beq h := nominalTyKey_eq_of_beq h
  rfl := nominalTyKey_beq_self _

mutual
  private theorem traitArgKey_beq_self : ∀ (k : TraitArgKey), TraitArgKey.beq k k = true
    | .impl i ts cs trs => by
      simp [TraitArgKey.beq, traitArgKey_beqOptList_self trs]
    | .builtin _ _ => by simp [TraitArgKey.beq]
    | .dyn _ _ _ => by simp [TraitArgKey.beq]

  private theorem traitArgKey_beqOpt_self :
      ∀ (k? : Option TraitArgKey), TraitArgKey.beqOpt k? k? = true
    | none => by simp [TraitArgKey.beqOpt]
    | some k => by simp [TraitArgKey.beqOpt, traitArgKey_beq_self k]

  private theorem traitArgKey_beqOptList_self :
      ∀ (ks : List (Option TraitArgKey)), TraitArgKey.beqOptList ks ks = true
    | [] => by simp [TraitArgKey.beqOptList]
    | k :: ks => by
      simp [TraitArgKey.beqOptList, traitArgKey_beqOpt_self k, traitArgKey_beqOptList_self ks]
end

mutual
  private theorem traitArgKey_eq_of_beq :
      ∀ {k1 k2 : TraitArgKey}, TraitArgKey.beq k1 k2 = true → k1 = k2
    | .impl i1 ts1 cs1 trs1, .impl i2 ts2 cs2 trs2, h => by
      simp only [TraitArgKey.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, h.1.2, traitArgKey_eq_of_beqOptList h.2]
    | .builtin t1 as1, .builtin t2 as2, h => by
      simp only [TraitArgKey.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, h.2]
    | .dyn t1 sp1 nsa1, .dyn t2 sp2 nsa2, h => by
      simp only [TraitArgKey.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, h.2]
    | .impl .., .builtin .., h | .impl .., .dyn .., h
    | .builtin .., .impl .., h | .builtin .., .dyn .., h
    | .dyn .., .impl .., h | .dyn .., .builtin .., h => by simp [TraitArgKey.beq] at h

  private theorem traitArgKey_eq_of_beqOpt :
      ∀ {a1 a2 : Option TraitArgKey}, TraitArgKey.beqOpt a1 a2 = true → a1 = a2
    | none, none, _ => rfl
    | some a1, some a2, h => congrArg some (traitArgKey_eq_of_beq h)
    | none, some _, h | some _, none, h => by simp [TraitArgKey.beqOpt] at h

  private theorem traitArgKey_eq_of_beqOptList :
      ∀ {xs ys : List (Option TraitArgKey)}, TraitArgKey.beqOptList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [TraitArgKey.beqOptList, Bool.and_eq_true] at h
      rw [traitArgKey_eq_of_beqOpt h.1, traitArgKey_eq_of_beqOptList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [TraitArgKey.beqOptList] at h
end

instance : LawfulBEq TraitArgKey where
  eq_of_beq h := traitArgKey_eq_of_beq h
  rfl := traitArgKey_beq_self _

/-! ### `ReflBEq` / `EquivBEq` for `ResolvedTy`, `ResolvedTraitRef`, `MonoEnv`, `MonoKey`, `VTableMonoKey` -/

instance : ReflBEq ResolvedTy where
  rfl {a} := by
    change (a.ty == a.ty && a.pointee == a.pointee && a.isPointeeOnly == a.isPointeeOnly &&
      a.dynAssocs == a.dynAssocs &&
      (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys a.dynAssocTraitArgs) &&
      a.nominalKey == a.nominalKey &&
      a.isRawUnpin == a.isRawUnpin && a.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
    simp

instance : EquivBEq ResolvedTy where
  symm {a b} h := by
    have h' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
      a.dynAssocs == b.dynAssocs &&
      (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys b.dynAssocTraitArgs) &&
      a.nominalKey == b.nominalKey &&
      a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    change (b.ty == a.ty && b.pointee == a.pointee && b.isPointeeOnly == a.isPointeeOnly &&
      b.dynAssocs == a.dynAssocs &&
      (normDynAssocArgKeys b.dynAssocTraitArgs == normDynAssocArgKeys a.dynAssocTraitArgs) &&
      b.nominalKey == a.nominalKey &&
      b.isRawUnpin == a.isRawUnpin && b.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨h'.1.1.1.1.1.1.1.symm, h'.1.1.1.1.1.1.2.symm⟩,
      h'.1.1.1.1.1.2.symm⟩, h'.1.1.1.1.2.symm⟩,
      h'.1.1.1.2.symm⟩, h'.1.1.2.symm⟩, h'.1.2.symm⟩, h'.2.symm⟩
  trans {a b c} hab hbc := by
    have hab' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
      a.dynAssocs == b.dynAssocs &&
      (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys b.dynAssocTraitArgs) &&
      a.nominalKey == b.nominalKey &&
      a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := hab
    have hbc' : (b.ty == c.ty && b.pointee == c.pointee && b.isPointeeOnly == c.isPointeeOnly &&
      b.dynAssocs == c.dynAssocs &&
      (normDynAssocArgKeys b.dynAssocTraitArgs == normDynAssocArgKeys c.dynAssocTraitArgs) &&
      b.nominalKey == c.nominalKey &&
      b.isRawUnpin == c.isRawUnpin && b.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true := hbc
    simp only [Bool.and_eq_true, beq_iff_eq] at hab' hbc'
    change (a.ty == c.ty && a.pointee == c.pointee && a.isPointeeOnly == c.isPointeeOnly &&
      a.dynAssocs == c.dynAssocs &&
      (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys c.dynAssocTraitArgs) &&
      a.nominalKey == c.nominalKey &&
      a.isRawUnpin == c.isRawUnpin && a.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hab'.1.1.1.1.1.1.1.trans hbc'.1.1.1.1.1.1.1,
      hab'.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.2⟩,
      hab'.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.2⟩,
      hab'.1.1.1.1.2.trans hbc'.1.1.1.1.2⟩,
      hab'.1.1.1.2.trans hbc'.1.1.1.2⟩,
      hab'.1.1.2.trans hbc'.1.1.2⟩,
      hab'.1.2.trans hbc'.1.2⟩,
      hab'.2.trans hbc'.2⟩

theorem resolvedTy_beqExact_self (a : ResolvedTy) : a.beqExact a = true := by
  change (a.ty == a.ty && a.pointee == a.pointee && a.isPointeeOnly == a.isPointeeOnly &&
    a.dynAssocs == a.dynAssocs && a.dynAssocDestructs == a.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys a.dynAssocTraitArgs) &&
    a.nominalKey == a.nominalKey &&
    a.isRawUnpin == a.isRawUnpin && a.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
  simp

theorem resolvedTy_beqExact_symm {a b : ResolvedTy} (h : a.beqExact b = true) :
    b.beqExact a = true := by
  have h' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
    a.dynAssocs == b.dynAssocs && a.dynAssocDestructs == b.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys b.dynAssocTraitArgs) &&
    a.nominalKey == b.nominalKey &&
    a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  change (b.ty == a.ty && b.pointee == a.pointee && b.isPointeeOnly == a.isPointeeOnly &&
    b.dynAssocs == a.dynAssocs && b.dynAssocDestructs == a.dynAssocDestructs &&
    (normDynAssocArgKeys b.dynAssocTraitArgs == normDynAssocArgKeys a.dynAssocTraitArgs) &&
    b.nominalKey == a.nominalKey &&
    b.isRawUnpin == a.isRawUnpin && b.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h'.1.1.1.1.1.1.1.1.symm, h'.1.1.1.1.1.1.1.2.symm⟩,
    h'.1.1.1.1.1.1.2.symm⟩, h'.1.1.1.1.1.2.symm⟩,
    h'.1.1.1.1.2.symm⟩, h'.1.1.1.2.symm⟩, h'.1.1.2.symm⟩, h'.1.2.symm⟩, h'.2.symm⟩

theorem resolvedTy_beqExact_trans {a b c : ResolvedTy}
    (hab : a.beqExact b = true) (hbc : b.beqExact c = true) :
    a.beqExact c = true := by
  have hab' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
    a.dynAssocs == b.dynAssocs && a.dynAssocDestructs == b.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys b.dynAssocTraitArgs) &&
    a.nominalKey == b.nominalKey &&
    a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := hab
  have hbc' : (b.ty == c.ty && b.pointee == c.pointee && b.isPointeeOnly == c.isPointeeOnly &&
    b.dynAssocs == c.dynAssocs && b.dynAssocDestructs == c.dynAssocDestructs &&
    (normDynAssocArgKeys b.dynAssocTraitArgs == normDynAssocArgKeys c.dynAssocTraitArgs) &&
    b.nominalKey == c.nominalKey &&
    b.isRawUnpin == c.isRawUnpin && b.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true := hbc
  simp only [Bool.and_eq_true, beq_iff_eq] at hab' hbc'
  change (a.ty == c.ty && a.pointee == c.pointee && a.isPointeeOnly == c.isPointeeOnly &&
    a.dynAssocs == c.dynAssocs && a.dynAssocDestructs == c.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocTraitArgs == normDynAssocArgKeys c.dynAssocTraitArgs) &&
    a.nominalKey == c.nominalKey &&
    a.isRawUnpin == c.isRawUnpin && a.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hab'.1.1.1.1.1.1.1.1.trans hbc'.1.1.1.1.1.1.1.1,
    hab'.1.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.2.trans hbc'.1.1.1.1.2⟩,
    hab'.1.1.1.2.trans hbc'.1.1.1.2⟩,
    hab'.1.1.2.trans hbc'.1.1.2⟩,
    hab'.1.2.trans hbc'.1.2⟩,
    hab'.2.trans hbc'.2⟩

mutual
  private theorem resolvedTraitRef_beq_self :
      ∀ (r : ResolvedTraitRef), ResolvedTraitRef.beq r r = true
    | .Impl i ts cs trs => by simp [ResolvedTraitRef.beq, resolvedTraitRef_beqList_self trs]
    | .NoopDestruct | .UnknownDestruct => rfl
    | .UnsupportedDynAssocBound tid => by simp [ResolvedTraitRef.beq]
    | .Builtin tid as cc => by simp [ResolvedTraitRef.beq]
    | .Dyn tid ts cs as _ sp ak nsk => by
      change (tid == tid && ts == ts && cs == cs && as == as && sp == sp &&
        (normDynAssocArgKeys ak == normDynAssocArgKeys ak) && nsk == nsk) = true
      simp

  private theorem resolvedTraitRef_beqList_self :
      ∀ (rs : List ResolvedTraitRef), ResolvedTraitRef.beqList rs rs = true
    | [] => rfl
    | x :: xs => by
      simp [ResolvedTraitRef.beqList, resolvedTraitRef_beq_self x,
        resolvedTraitRef_beqList_self xs]
end

instance : ReflBEq ResolvedTraitRef where
  rfl {a} := resolvedTraitRef_beq_self a

private theorem prod_beq_symm {α β : Type} [BEq α] [BEq β]
    (ha : ∀ {x y : α}, (x == y) = true → (y == x) = true)
    (hb : ∀ {x y : β}, (x == y) = true → (y == x) = true)
    {p q : α × β} (h : (p == q) = true) : (q == p) = true := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  change (a1 == a2 && b1 == b2) = true at h
  simp only [Bool.and_eq_true] at h
  change (a2 == a1 && b2 == b1) = true
  simp only [Bool.and_eq_true]
  exact ⟨ha h.1, hb h.2⟩

private theorem prod_beq_trans {α β : Type} [BEq α] [BEq β]
    (ha : ∀ {x y z : α}, (x == y) = true → (y == z) = true → (x == z) = true)
    (hb : ∀ {x y z : β}, (x == y) = true → (y == z) = true → (x == z) = true)
    {p q r : α × β} (hpq : (p == q) = true) (hqr : (q == r) = true) : (p == r) = true := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩; rcases r with ⟨a3, b3⟩
  change (a1 == a2 && b1 == b2) = true at hpq
  change (a2 == a3 && b2 == b3) = true at hqr
  simp only [Bool.and_eq_true] at hpq hqr
  change (a1 == a3 && b1 == b3) = true
  simp only [Bool.and_eq_true]
  exact ⟨ha hpq.1 hqr.1, hb hpq.2 hqr.2⟩

private theorem list_beq_symm {α : Type} [BEq α]
    (h : ∀ {x y : α}, (x == y) = true → (y == x) = true) :
    ∀ {xs ys : List α}, (xs == ys) = true → (ys == xs) = true
  | [], [], _ => rfl
  | x :: xs, y :: ys, hxy => by
    change (x == y && xs == ys) = true at hxy
    simp only [Bool.and_eq_true] at hxy
    change (y == x && ys == xs) = true
    simp only [Bool.and_eq_true]
    exact ⟨h hxy.1, list_beq_symm h hxy.2⟩
  | [], _ :: _, hxy | _ :: _, [], hxy => by cases hxy

private theorem list_beq_trans {α : Type} [BEq α]
    (h : ∀ {x y z : α}, (x == y) = true → (y == z) = true → (x == z) = true) :
    ∀ {xs ys zs : List α}, (xs == ys) = true → (ys == zs) = true → (xs == zs) = true
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, hxy, hyz => by
    change (x == y && xs == ys) = true at hxy
    change (y == z && ys == zs) = true at hyz
    simp only [Bool.and_eq_true] at hxy hyz
    change (x == z && xs == zs) = true
    simp only [Bool.and_eq_true]
    exact ⟨h hxy.1 hyz.1, list_beq_trans h hxy.2 hyz.2⟩
  | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by cases hxy
  | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by cases hyz

mutual
  private theorem resolvedTraitRef_beq_symm :
      ∀ (a b : ResolvedTraitRef), ResolvedTraitRef.beq a b = true → ResolvedTraitRef.beq b a = true
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, h => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1.symm, list_beq_symm (fun hxy => BEq.symm hxy) h.1.1.2⟩,
        h.1.2.symm⟩, resolvedTraitRef_beqList_symm trs1 trs2 h.2⟩
    | .NoopDestruct, .NoopDestruct, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, h => by
      simp only [ResolvedTraitRef.beq, beq_iff_eq] at h ⊢; exact h.symm
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, h => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨h.1.1.symm,
        list_beq_symm (prod_beq_symm (fun hxy => BEq.symm hxy) (fun hxy => BEq.symm hxy)) h.1.2⟩,
        h.2.symm⟩
    | .Dyn tid1 ts1 cs1 as1 _ sp1 ak1 nsk1, .Dyn tid2 ts2 cs2 as2 _ sp2 ak2 nsk2, h => by
      change (tid1 == tid2 && ts1 == ts2 && cs1 == cs2 && as1 == as2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) && nsk1 == nsk2) = true at h
      change (tid2 == tid1 && ts2 == ts1 && cs2 == cs1 && as2 == as1 && sp2 == sp1 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak1) && nsk2 == nsk1) = true
      simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.symm,
        list_beq_symm (fun hxy => BEq.symm hxy) h.1.1.1.1.1.2⟩,
        h.1.1.1.1.2.symm⟩, h.1.1.1.2.symm⟩, h.1.1.2.symm⟩, h.1.2.symm⟩, h.2.symm⟩
    | .Impl .., .NoopDestruct, h | .Impl .., .UnknownDestruct, h
    | .Impl .., .UnsupportedDynAssocBound _, h | .Impl .., .Builtin .., h | .Impl .., .Dyn .., h
    | .NoopDestruct, .Impl .., h | .NoopDestruct, .UnknownDestruct, h
    | .NoopDestruct, .UnsupportedDynAssocBound _, h | .NoopDestruct, .Builtin .., h | .NoopDestruct, .Dyn .., h
    | .UnknownDestruct, .Impl .., h | .UnknownDestruct, .NoopDestruct, h
    | .UnknownDestruct, .UnsupportedDynAssocBound _, h | .UnknownDestruct, .Builtin .., h | .UnknownDestruct, .Dyn .., h
    | .UnsupportedDynAssocBound _, .Impl .., h | .UnsupportedDynAssocBound _, .NoopDestruct, h
    | .UnsupportedDynAssocBound _, .UnknownDestruct, h | .UnsupportedDynAssocBound _, .Builtin .., h
    | .UnsupportedDynAssocBound _, .Dyn .., h
    | .Builtin .., .Impl .., h | .Builtin .., .NoopDestruct, h | .Builtin .., .UnknownDestruct, h
    | .Builtin .., .UnsupportedDynAssocBound _, h | .Builtin .., .Dyn .., h
    | .Dyn .., .Impl .., h | .Dyn .., .NoopDestruct, h | .Dyn .., .UnknownDestruct, h
    | .Dyn .., .UnsupportedDynAssocBound _, h | .Dyn .., .Builtin .., h => by cases h

  private theorem resolvedTraitRef_beqList_symm :
      ∀ (xs ys : List ResolvedTraitRef),
        ResolvedTraitRef.beqList xs ys = true → ResolvedTraitRef.beqList ys xs = true
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [ResolvedTraitRef.beqList, Bool.and_eq_true] at h ⊢
      exact ⟨resolvedTraitRef_beq_symm x y h.1, resolvedTraitRef_beqList_symm xs ys h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  private theorem resolvedTraitRef_beq_trans :
      ∀ (a b c : ResolvedTraitRef),
        ResolvedTraitRef.beq a b = true → ResolvedTraitRef.beq b c = true →
        ResolvedTraitRef.beq a c = true
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, .Impl i3 ts3 cs3 trs3, hab, hbc => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨⟨hab.1.1.1.trans hbc.1.1.1,
        list_beq_trans (fun h1 h2 => BEq.trans h1 h2) hab.1.1.2 hbc.1.1.2⟩,
        hab.1.2.trans hbc.1.2⟩,
        resolvedTraitRef_beqList_trans trs1 trs2 trs3 hab.2 hbc.2⟩
    | .NoopDestruct, .NoopDestruct, .NoopDestruct, _, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, .UnknownDestruct, _, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, .UnsupportedDynAssocBound t3, hab, hbc => by
      simp only [ResolvedTraitRef.beq, beq_iff_eq] at hab hbc ⊢; exact hab.trans hbc
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, .Builtin tid3 as3 cc3, hab, hbc => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨hab.1.1.trans hbc.1.1,
        list_beq_trans (prod_beq_trans (fun h1 h2 => BEq.trans h1 h2) (fun h1 h2 => BEq.trans h1 h2))
          hab.1.2 hbc.1.2⟩, hab.2.trans hbc.2⟩
    | .Dyn tid1 ts1 cs1 as1 _ sp1 ak1 nsk1, .Dyn tid2 ts2 cs2 as2 _ sp2 ak2 nsk2,
        .Dyn tid3 ts3 cs3 as3 _ sp3 ak3 nsk3, hab, hbc => by
      change (tid1 == tid2 && ts1 == ts2 && cs1 == cs2 && as1 == as2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) && nsk1 == nsk2) = true at hab
      change (tid2 == tid3 && ts2 == ts3 && cs2 == cs3 && as2 == as3 && sp2 == sp3 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak3) && nsk2 == nsk3) = true at hbc
      change (tid1 == tid3 && ts1 == ts3 && cs1 == cs3 && as1 == as3 && sp1 == sp3 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak3) && nsk1 == nsk3) = true
      simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨⟨⟨⟨⟨hab.1.1.1.1.1.1.trans hbc.1.1.1.1.1.1,
        list_beq_trans (fun h1 h2 => BEq.trans h1 h2) hab.1.1.1.1.1.2 hbc.1.1.1.1.1.2⟩,
        hab.1.1.1.1.2.trans hbc.1.1.1.1.2⟩,
        hab.1.1.1.2.trans hbc.1.1.1.2⟩,
        hab.1.1.2.trans hbc.1.1.2⟩,
        hab.1.2.trans hbc.1.2⟩,
        hab.2.trans hbc.2⟩
    | .Impl .., .NoopDestruct, _, hab, _ | .Impl .., .UnknownDestruct, _, hab, _
    | .Impl .., .UnsupportedDynAssocBound _, _, hab, _ | .Impl .., .Builtin .., _, hab, _ | .Impl .., .Dyn .., _, hab, _
    | .NoopDestruct, .Impl .., _, hab, _ | .NoopDestruct, .UnknownDestruct, _, hab, _
    | .NoopDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .NoopDestruct, .Builtin .., _, hab, _ | .NoopDestruct, .Dyn .., _, hab, _
    | .UnknownDestruct, .Impl .., _, hab, _ | .UnknownDestruct, .NoopDestruct, _, hab, _
    | .UnknownDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .UnknownDestruct, .Builtin .., _, hab, _ | .UnknownDestruct, .Dyn .., _, hab, _
    | .UnsupportedDynAssocBound _, .Impl .., _, hab, _ | .UnsupportedDynAssocBound _, .NoopDestruct, _, hab, _
    | .UnsupportedDynAssocBound _, .UnknownDestruct, _, hab, _ | .UnsupportedDynAssocBound _, .Builtin .., _, hab, _
    | .UnsupportedDynAssocBound _, .Dyn .., _, hab, _
    | .Builtin .., .Impl .., _, hab, _ | .Builtin .., .NoopDestruct, _, hab, _ | .Builtin .., .UnknownDestruct, _, hab, _
    | .Builtin .., .UnsupportedDynAssocBound _, _, hab, _ | .Builtin .., .Dyn .., _, hab, _
    | .Dyn .., .Impl .., _, hab, _ | .Dyn .., .NoopDestruct, _, hab, _ | .Dyn .., .UnknownDestruct, _, hab, _
    | .Dyn .., .UnsupportedDynAssocBound _, _, hab, _ | .Dyn .., .Builtin .., _, hab, _ => by cases hab
    | .Impl .., .Impl .., .NoopDestruct, _, hbc | .Impl .., .Impl .., .UnknownDestruct, _, hbc
    | .Impl .., .Impl .., .UnsupportedDynAssocBound _, _, hbc | .Impl .., .Impl .., .Builtin .., _, hbc | .Impl .., .Impl .., .Dyn .., _, hbc
    | .NoopDestruct, .NoopDestruct, .Impl .., _, hbc | .NoopDestruct, .NoopDestruct, .UnknownDestruct, _, hbc
    | .NoopDestruct, .NoopDestruct, .UnsupportedDynAssocBound _, _, hbc | .NoopDestruct, .NoopDestruct, .Builtin .., _, hbc | .NoopDestruct, .NoopDestruct, .Dyn .., _, hbc
    | .UnknownDestruct, .UnknownDestruct, .Impl .., _, hbc | .UnknownDestruct, .UnknownDestruct, .NoopDestruct, _, hbc
    | .UnknownDestruct, .UnknownDestruct, .UnsupportedDynAssocBound _, _, hbc | .UnknownDestruct, .UnknownDestruct, .Builtin .., _, hbc | .UnknownDestruct, .UnknownDestruct, .Dyn .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Impl .., _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .NoopDestruct, _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .UnknownDestruct, _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Builtin .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Dyn .., _, hbc
    | .Builtin .., .Builtin .., .Impl .., _, hbc | .Builtin .., .Builtin .., .NoopDestruct, _, hbc | .Builtin .., .Builtin .., .UnknownDestruct, _, hbc
    | .Builtin .., .Builtin .., .UnsupportedDynAssocBound _, _, hbc | .Builtin .., .Builtin .., .Dyn .., _, hbc
    | .Dyn .., .Dyn .., .Impl .., _, hbc | .Dyn .., .Dyn .., .NoopDestruct, _, hbc | .Dyn .., .Dyn .., .UnknownDestruct, _, hbc
    | .Dyn .., .Dyn .., .UnsupportedDynAssocBound _, _, hbc | .Dyn .., .Dyn .., .Builtin .., _, hbc => by cases hbc

  private theorem resolvedTraitRef_beqList_trans :
      ∀ (xs ys zs : List ResolvedTraitRef),
        ResolvedTraitRef.beqList xs ys = true → ResolvedTraitRef.beqList ys zs = true →
        ResolvedTraitRef.beqList xs zs = true
    | [], [], [], _, _ => rfl
    | x :: xs, y :: ys, z :: zs, hxy, hyz => by
      simp only [ResolvedTraitRef.beqList, Bool.and_eq_true] at hxy hyz ⊢
      exact ⟨resolvedTraitRef_beq_trans x y z hxy.1 hyz.1,
        resolvedTraitRef_beqList_trans xs ys zs hxy.2 hyz.2⟩
    | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by cases hxy
    | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by cases hyz
end

instance : EquivBEq ResolvedTraitRef where
  symm {a b} h := resolvedTraitRef_beq_symm a b h
  trans {a b c} hab hbc := resolvedTraitRef_beq_trans a b c hab hbc

private theorem resolvedTyListBeqExactAux_eq_true :
    ∀ (xs : List ResolvedTy),
      (ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 xs [] [])) = true
  | [] => rfl
  | x :: xs => by
    have ih := resolvedTyListBeqExactAux_eq_true xs
    change (true && (x.beqExact x && _)) && decide True && true = true
    change (true && _) && decide True && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih ⊢
    simp [resolvedTy_beqExact_self x, ih]

private theorem assocListBeqExactAux_eq_true :
    ∀ (as : List (Nat × ResolvedTy)),
      ResolvedTraitRef.beqExact (.Builtin 0 as false) (.Builtin 0 as false) = true
  | [] => rfl
  | (k, v) :: rest => by
    have ih := assocListBeqExactAux_eq_true rest
    change (true && (k == k && v.beqExact v && _)) && decide True = true
    change (true && _) && decide True = true at ih
    simp only [Bool.true_and, decide_true] at ih ⊢
    simp [resolvedTy_beqExact_self v, ih]

mutual
  theorem resolvedTraitRef_beqExact_self :
      ∀ (r : ResolvedTraitRef), ResolvedTraitRef.beqExact r r = true
    | .Impl i ts cs trs => by
      have hts := resolvedTyListBeqExactAux_eq_true ts
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (i == i && _) && (cs == cs) && ResolvedTraitRef.beqListExact trs trs = true
      simp [hts, resolvedTraitRef_beqListExact_self trs]
    | .NoopDestruct | .UnknownDestruct => rfl
    | .UnsupportedDynAssocBound tid => by simp [ResolvedTraitRef.beqExact]
    | .Builtin tid as cc => by
      have has := assocListBeqExactAux_eq_true as
      change (true && _) && decide True = true at has
      simp only [Bool.true_and, decide_true] at has
      change (tid == tid && _) && (cc == cc) = true
      simp [has]
    | .Dyn tid ts cs as ad sp ak nsk => by
      have hts := resolvedTyListBeqExactAux_eq_true ts
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (tid == tid && _ && cs == cs && as == as && ad == ad && sp == sp &&
        (normDynAssocArgKeys ak == normDynAssocArgKeys ak) && nsk == nsk) = true
      simp [hts]

  theorem resolvedTraitRef_beqListExact_self :
      ∀ (rs : List ResolvedTraitRef), ResolvedTraitRef.beqListExact rs rs = true
    | [] => rfl
    | x :: xs => by
      simp [ResolvedTraitRef.beqListExact, resolvedTraitRef_beqExact_self x,
        resolvedTraitRef_beqListExact_self xs]
end

private theorem resolvedTyListBeqExactAux_symm :
    ∀ (xs ys : List ResolvedTy),
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 ys [] []) = true →
      ResolvedTraitRef.beqExact (.Impl 0 ys [] []) (.Impl 0 xs [] []) = true
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    change (true && (x.beqExact y && _)) && decide True && true = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at h
    have ih := resolvedTyListBeqExactAux_symm xs ys (by
      change (true && _) && decide True && true = true; simp [h.2])
    change (true && _) && decide True && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (y.beqExact x && _)) && decide True && true = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_symm h.1, ih⟩
  | [], _ :: _, h | _ :: _, [], h => by
    change (true && false) && decide True && true = true at h; cases h

private theorem resolvedTyListBeqExactAux_trans :
    ∀ (xs ys zs : List ResolvedTy),
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 ys [] []) = true →
      ResolvedTraitRef.beqExact (.Impl 0 ys [] []) (.Impl 0 zs [] []) = true →
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 zs [] []) = true
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, hxy, hyz => by
    change (true && (x.beqExact y && _)) && decide True && true = true at hxy
    change (true && (y.beqExact z && _)) && decide True && true = true at hyz
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at hxy hyz
    have ih := resolvedTyListBeqExactAux_trans xs ys zs
      (by change (true && _) && decide True && true = true; simp [hxy.2])
      (by change (true && _) && decide True && true = true; simp [hyz.2])
    change (true && _) && decide True && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (x.beqExact z && _)) && decide True && true = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_trans hxy.1 hyz.1, ih⟩
  | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by
    change (true && false) && decide True && true = true at hxy; cases hxy
  | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by
    change (true && false) && decide True && true = true at hyz; cases hyz

private theorem assocListBeqExactAux_symm :
    ∀ (xs ys : List (Nat × ResolvedTy)),
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 ys false) = true →
      ResolvedTraitRef.beqExact (.Builtin 0 ys false) (.Builtin 0 xs false) = true
  | [], [], _ => rfl
  | (k1, v1) :: r1, (k2, v2) :: r2, h => by
    change (true && (k1 == k2 && v1.beqExact v2 && _)) && decide True = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at h
    have ih := assocListBeqExactAux_symm r1 r2 (by
      change (true && _) && decide True = true; simp [h.2])
    change (true && _) && decide True = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (k2 == k1 && v2.beqExact v1 && _)) && decide True = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨⟨BEq.symm h.1.1, resolvedTy_beqExact_symm h.1.2⟩, ih⟩
  | [], _ :: _, h | _ :: _, [], h => by
    change (true && false) && decide True = true at h; cases h

private theorem assocListBeqExactAux_trans :
    ∀ (xs ys zs : List (Nat × ResolvedTy)),
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 ys false) = true →
      ResolvedTraitRef.beqExact (.Builtin 0 ys false) (.Builtin 0 zs false) = true →
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 zs false) = true
  | [], [], [], _, _ => rfl
  | (k1, v1) :: r1, (k2, v2) :: r2, (k3, v3) :: r3, hxy, hyz => by
    change (true && (k1 == k2 && v1.beqExact v2 && _)) && decide True = true at hxy
    change (true && (k2 == k3 && v2.beqExact v3 && _)) && decide True = true at hyz
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at hxy hyz
    have ih := assocListBeqExactAux_trans r1 r2 r3
      (by change (true && _) && decide True = true; simp [hxy.2])
      (by change (true && _) && decide True = true; simp [hyz.2])
    change (true && _) && decide True = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (k1 == k3 && v1.beqExact v3 && _)) && decide True = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨⟨BEq.trans hxy.1.1 hyz.1.1, resolvedTy_beqExact_trans hxy.1.2 hyz.1.2⟩, ih⟩
  | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by
    change (true && false) && decide True = true at hxy; cases hxy
  | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by
    change (true && false) && decide True = true at hyz; cases hyz

mutual
  theorem resolvedTraitRef_beqExact_symm :
      ∀ (a b : ResolvedTraitRef), ResolvedTraitRef.beqExact a b = true → ResolvedTraitRef.beqExact b a = true
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, h => by
      change (i1 == i2 && _) && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 = true at h
      simp only [Bool.and_eq_true] at h
      have hts := resolvedTyListBeqExactAux_symm ts1 ts2 (by
        change (true && _) && decide True && true = true; simp [h.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (i2 == i1 && _) && (cs2 == cs1) && ResolvedTraitRef.beqListExact trs2 trs1 = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨BEq.symm h.1.1.1, hts⟩, BEq.symm h.1.2⟩,
        resolvedTraitRef_beqListExact_symm trs1 trs2 h.2⟩
    | .NoopDestruct, .NoopDestruct, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, h => by
      simp only [ResolvedTraitRef.beqExact] at h ⊢; exact BEq.symm h
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, h => by
      change (tid1 == tid2 && _ && cc1 == cc2) = true at h
      simp only [Bool.and_eq_true] at h
      have has := assocListBeqExactAux_symm as1 as2 (by
        change (true && _) && decide True = true; simp [h.1.2])
      change (true && _) && decide True = true at has
      simp only [Bool.true_and, Bool.and_true, decide_true] at has
      change (tid2 == tid1 && _ && cc2 == cc1) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨BEq.symm h.1.1, has⟩, BEq.symm h.2⟩
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 nsk1,
        .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 nsk2, h => by
      change (tid1 == tid2 && _ && cs1 == cs2 && as1 == as2 && ad1 == ad2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) && nsk1 == nsk2) = true at h
      simp only [Bool.and_eq_true] at h
      have hts := resolvedTyListBeqExactAux_symm ts1 ts2 (by
        change (true && _) && decide True && true = true; simp [h.1.1.1.1.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (tid2 == tid1 && _ && cs2 == cs1 && as2 == as1 && ad2 == ad1 && sp2 == sp1 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak1) && nsk2 == nsk1) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨BEq.symm h.1.1.1.1.1.1.1, hts⟩, BEq.symm h.1.1.1.1.1.2⟩,
        BEq.symm h.1.1.1.1.2⟩, BEq.symm h.1.1.1.2⟩, BEq.symm h.1.1.2⟩,
        BEq.symm h.1.2⟩, BEq.symm h.2⟩
    | .Impl .., .NoopDestruct, h | .Impl .., .UnknownDestruct, h
    | .Impl .., .UnsupportedDynAssocBound _, h | .Impl .., .Builtin .., h | .Impl .., .Dyn .., h
    | .NoopDestruct, .Impl .., h | .NoopDestruct, .UnknownDestruct, h
    | .NoopDestruct, .UnsupportedDynAssocBound _, h | .NoopDestruct, .Builtin .., h | .NoopDestruct, .Dyn .., h
    | .UnknownDestruct, .Impl .., h | .UnknownDestruct, .NoopDestruct, h
    | .UnknownDestruct, .UnsupportedDynAssocBound _, h | .UnknownDestruct, .Builtin .., h | .UnknownDestruct, .Dyn .., h
    | .UnsupportedDynAssocBound _, .Impl .., h | .UnsupportedDynAssocBound _, .NoopDestruct, h
    | .UnsupportedDynAssocBound _, .UnknownDestruct, h | .UnsupportedDynAssocBound _, .Builtin .., h
    | .UnsupportedDynAssocBound _, .Dyn .., h
    | .Builtin .., .Impl .., h | .Builtin .., .NoopDestruct, h | .Builtin .., .UnknownDestruct, h
    | .Builtin .., .UnsupportedDynAssocBound _, h | .Builtin .., .Dyn .., h
    | .Dyn .., .Impl .., h | .Dyn .., .NoopDestruct, h | .Dyn .., .UnknownDestruct, h
    | .Dyn .., .UnsupportedDynAssocBound _, h | .Dyn .., .Builtin .., h => by cases h

  theorem resolvedTraitRef_beqListExact_symm :
      ∀ (xs ys : List ResolvedTraitRef),
        ResolvedTraitRef.beqListExact xs ys = true → ResolvedTraitRef.beqListExact ys xs = true
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [ResolvedTraitRef.beqListExact, Bool.and_eq_true] at h ⊢
      exact ⟨resolvedTraitRef_beqExact_symm x y h.1, resolvedTraitRef_beqListExact_symm xs ys h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  theorem resolvedTraitRef_beqExact_trans :
      ∀ (a b c : ResolvedTraitRef),
        ResolvedTraitRef.beqExact a b = true → ResolvedTraitRef.beqExact b c = true →
        ResolvedTraitRef.beqExact a c = true
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, .Impl i3 ts3 cs3 trs3, hab, hbc => by
      change (i1 == i2 && _) && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 = true at hab
      change (i2 == i3 && _) && (cs2 == cs3) && ResolvedTraitRef.beqListExact trs2 trs3 = true at hbc
      simp only [Bool.and_eq_true] at hab hbc
      have hts := resolvedTyListBeqExactAux_trans ts1 ts2 ts3
        (by change (true && _) && decide True && true = true; simp [hab.1.1.2])
        (by change (true && _) && decide True && true = true; simp [hbc.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (i1 == i3 && _) && (cs1 == cs3) && ResolvedTraitRef.beqListExact trs1 trs3 = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨BEq.trans hab.1.1.1 hbc.1.1.1, hts⟩, BEq.trans hab.1.2 hbc.1.2⟩,
        resolvedTraitRef_beqListExact_trans trs1 trs2 trs3 hab.2 hbc.2⟩
    | .NoopDestruct, .NoopDestruct, .NoopDestruct, _, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, .UnknownDestruct, _, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, .UnsupportedDynAssocBound t3, hab, hbc => by
      simp only [ResolvedTraitRef.beqExact] at hab hbc ⊢; exact BEq.trans hab hbc
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, .Builtin tid3 as3 cc3, hab, hbc => by
      change (tid1 == tid2 && _ && cc1 == cc2) = true at hab
      change (tid2 == tid3 && _ && cc2 == cc3) = true at hbc
      simp only [Bool.and_eq_true] at hab hbc
      have has := assocListBeqExactAux_trans as1 as2 as3
        (by change (true && _) && decide True = true; simp [hab.1.2])
        (by change (true && _) && decide True = true; simp [hbc.1.2])
      change (true && _) && decide True = true at has
      simp only [Bool.true_and, Bool.and_true, decide_true] at has
      change (tid1 == tid3 && _ && cc1 == cc3) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨BEq.trans hab.1.1 hbc.1.1, has⟩, BEq.trans hab.2 hbc.2⟩
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 nsk1,
        .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 nsk2,
        .Dyn tid3 ts3 cs3 as3 ad3 sp3 ak3 nsk3, hab, hbc => by
      change (tid1 == tid2 && _ && cs1 == cs2 && as1 == as2 && ad1 == ad2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) && nsk1 == nsk2) = true at hab
      change (tid2 == tid3 && _ && cs2 == cs3 && as2 == as3 && ad2 == ad3 && sp2 == sp3 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak3) && nsk2 == nsk3) = true at hbc
      simp only [Bool.and_eq_true] at hab hbc
      have hts := resolvedTyListBeqExactAux_trans ts1 ts2 ts3
        (by change (true && _) && decide True && true = true; simp [hab.1.1.1.1.1.1.2])
        (by change (true && _) && decide True && true = true; simp [hbc.1.1.1.1.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (tid1 == tid3 && _ && cs1 == cs3 && as1 == as3 && ad1 == ad3 && sp1 == sp3 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak3) && nsk1 == nsk3) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨BEq.trans hab.1.1.1.1.1.1.1 hbc.1.1.1.1.1.1.1, hts⟩,
        BEq.trans hab.1.1.1.1.1.2 hbc.1.1.1.1.1.2⟩,
        BEq.trans hab.1.1.1.1.2 hbc.1.1.1.1.2⟩,
        BEq.trans hab.1.1.1.2 hbc.1.1.1.2⟩,
        BEq.trans hab.1.1.2 hbc.1.1.2⟩,
        BEq.trans hab.1.2 hbc.1.2⟩,
        BEq.trans hab.2 hbc.2⟩
    | .Impl .., .NoopDestruct, _, hab, _ | .Impl .., .UnknownDestruct, _, hab, _
    | .Impl .., .UnsupportedDynAssocBound _, _, hab, _ | .Impl .., .Builtin .., _, hab, _ | .Impl .., .Dyn .., _, hab, _
    | .NoopDestruct, .Impl .., _, hab, _ | .NoopDestruct, .UnknownDestruct, _, hab, _
    | .NoopDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .NoopDestruct, .Builtin .., _, hab, _ | .NoopDestruct, .Dyn .., _, hab, _
    | .UnknownDestruct, .Impl .., _, hab, _ | .UnknownDestruct, .NoopDestruct, _, hab, _
    | .UnknownDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .UnknownDestruct, .Builtin .., _, hab, _ | .UnknownDestruct, .Dyn .., _, hab, _
    | .UnsupportedDynAssocBound _, .Impl .., _, hab, _ | .UnsupportedDynAssocBound _, .NoopDestruct, _, hab, _
    | .UnsupportedDynAssocBound _, .UnknownDestruct, _, hab, _ | .UnsupportedDynAssocBound _, .Builtin .., _, hab, _
    | .UnsupportedDynAssocBound _, .Dyn .., _, hab, _
    | .Builtin .., .Impl .., _, hab, _ | .Builtin .., .NoopDestruct, _, hab, _ | .Builtin .., .UnknownDestruct, _, hab, _
    | .Builtin .., .UnsupportedDynAssocBound _, _, hab, _ | .Builtin .., .Dyn .., _, hab, _
    | .Dyn .., .Impl .., _, hab, _ | .Dyn .., .NoopDestruct, _, hab, _ | .Dyn .., .UnknownDestruct, _, hab, _
    | .Dyn .., .UnsupportedDynAssocBound _, _, hab, _ | .Dyn .., .Builtin .., _, hab, _ => by cases hab
    | .Impl .., .Impl .., .NoopDestruct, _, hbc | .Impl .., .Impl .., .UnknownDestruct, _, hbc
    | .Impl .., .Impl .., .UnsupportedDynAssocBound _, _, hbc | .Impl .., .Impl .., .Builtin .., _, hbc | .Impl .., .Impl .., .Dyn .., _, hbc
    | .NoopDestruct, .NoopDestruct, .Impl .., _, hbc | .NoopDestruct, .NoopDestruct, .UnknownDestruct, _, hbc
    | .NoopDestruct, .NoopDestruct, .UnsupportedDynAssocBound _, _, hbc | .NoopDestruct, .NoopDestruct, .Builtin .., _, hbc | .NoopDestruct, .NoopDestruct, .Dyn .., _, hbc
    | .UnknownDestruct, .UnknownDestruct, .Impl .., _, hbc | .UnknownDestruct, .UnknownDestruct, .NoopDestruct, _, hbc
    | .UnknownDestruct, .UnknownDestruct, .UnsupportedDynAssocBound _, _, hbc | .UnknownDestruct, .UnknownDestruct, .Builtin .., _, hbc | .UnknownDestruct, .UnknownDestruct, .Dyn .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Impl .., _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .NoopDestruct, _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .UnknownDestruct, _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Builtin .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Dyn .., _, hbc
    | .Builtin .., .Builtin .., .Impl .., _, hbc | .Builtin .., .Builtin .., .NoopDestruct, _, hbc | .Builtin .., .Builtin .., .UnknownDestruct, _, hbc
    | .Builtin .., .Builtin .., .UnsupportedDynAssocBound _, _, hbc | .Builtin .., .Builtin .., .Dyn .., _, hbc
    | .Dyn .., .Dyn .., .Impl .., _, hbc | .Dyn .., .Dyn .., .NoopDestruct, _, hbc | .Dyn .., .Dyn .., .UnknownDestruct, _, hbc
    | .Dyn .., .Dyn .., .UnsupportedDynAssocBound _, _, hbc | .Dyn .., .Dyn .., .Builtin .., _, hbc => by cases hbc

  theorem resolvedTraitRef_beqListExact_trans :
      ∀ (xs ys zs : List ResolvedTraitRef),
        ResolvedTraitRef.beqListExact xs ys = true → ResolvedTraitRef.beqListExact ys zs = true →
        ResolvedTraitRef.beqListExact xs zs = true
    | [], [], [], _, _ => rfl
    | x :: xs, y :: ys, z :: zs, hxy, hyz => by
      simp only [ResolvedTraitRef.beqListExact, Bool.and_eq_true] at hxy hyz ⊢
      exact ⟨resolvedTraitRef_beqExact_trans x y z hxy.1 hyz.1,
        resolvedTraitRef_beqListExact_trans xs ys zs hxy.2 hyz.2⟩
    | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by cases hxy
    | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by cases hyz
end

private theorem monoEnv_tyArgs_beq_self :
    ∀ (ts : List ResolvedTy), ({ tyArgs := ts, constArgs := [], traitArgs := [] } : MonoEnv) ==
      { tyArgs := ts, constArgs := [], traitArgs := [] }
  | [] => rfl
  | t :: ts => by
    have ih := monoEnv_tyArgs_beq_self ts
    change (((t.beqExact t && _) && decide True) && true) && true = true
    change ((_ && decide True) && true) && true = true at ih
    simp only [Bool.and_true, decide_true] at ih ⊢
    simp [resolvedTy_beqExact_self t, ih]

private theorem monoEnv_tyArgs_beq_symm :
    ∀ (ts1 ts2 : List ResolvedTy),
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts2, constArgs := [], traitArgs := [] }) = true →
      (({ tyArgs := ts2, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts1, constArgs := [], traitArgs := [] }) = true
  | [], [], _ => rfl
  | t1 :: ts1, t2 :: ts2, h => by
    change (((t1.beqExact t2 && _) && decide True) && true) && true = true at h
    simp only [Bool.and_true, decide_true, Bool.and_eq_true] at h
    have ih := monoEnv_tyArgs_beq_symm ts1 ts2 (by
      change ((_ && decide True) && true) && true = true; simp [h.2])
    change ((_ && decide True) && true) && true = true at ih
    simp only [Bool.and_true, decide_true] at ih
    change (((t2.beqExact t1 && _) && decide True) && true) && true = true
    simp only [Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_symm h.1, ih⟩
  | [], _ :: _, h | _ :: _, [], h => by
    change ((false && decide True) && true) && true = true at h; cases h

private theorem monoEnv_tyArgs_beq_trans :
    ∀ (ts1 ts2 ts3 : List ResolvedTy),
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts2, constArgs := [], traitArgs := [] }) = true →
      (({ tyArgs := ts2, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts3, constArgs := [], traitArgs := [] }) = true →
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts3, constArgs := [], traitArgs := [] }) = true
  | [], [], [], _, _ => rfl
  | t1 :: ts1, t2 :: ts2, t3 :: ts3, h12, h23 => by
    change (((t1.beqExact t2 && _) && decide True) && true) && true = true at h12
    change (((t2.beqExact t3 && _) && decide True) && true) && true = true at h23
    simp only [Bool.and_true, decide_true, Bool.and_eq_true] at h12 h23
    have ih := monoEnv_tyArgs_beq_trans ts1 ts2 ts3
      (by change ((_ && decide True) && true) && true = true; simp [h12.2])
      (by change ((_ && decide True) && true) && true = true; simp [h23.2])
    change ((_ && decide True) && true) && true = true at ih
    simp only [Bool.and_true, decide_true] at ih
    change (((t1.beqExact t3 && _) && decide True) && true) && true = true
    simp only [Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_trans h12.1 h23.1, ih⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => by
    change ((false && decide True) && true) && true = true at h12; cases h12
  | [], [], _ :: _, _, h23 | _ :: _, _ :: _, [], _, h23 => by
    change ((false && decide True) && true) && true = true at h23; cases h23

private theorem monoEnv_selfTraitRef_beq_self :
    ∀ (s : Option ResolvedTraitRef),
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s }) = true
  | none => rfl
  | some r => by
    change (((true && decide True) && true) && r.beqExact r) = true
    simp [resolvedTraitRef_beqExact_self r]

private theorem monoEnv_selfTraitRef_beq_symm :
    ∀ (s1 s2 : Option ResolvedTraitRef),
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 }) = true →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 }) = true
  | none, none, _ => rfl
  | some r1, some r2, h => by
    change (((true && decide True) && true) && r1.beqExact r2) = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true] at h
    change (((true && decide True) && true) && r2.beqExact r1) = true
    simp [resolvedTraitRef_beqExact_symm r1 r2 h]
  | none, some _, h | some _, none, h => by
    change (((true && decide True) && true) && false) = true at h; simp at h

private theorem monoEnv_selfTraitRef_beq_trans :
    ∀ (s1 s2 s3 : Option ResolvedTraitRef),
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 }) = true →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s3 }) = true →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s3 }) = true
  | none, none, none, _, _ => rfl
  | some r1, some r2, some r3, h12, h23 => by
    change (((true && decide True) && true) && r1.beqExact r2) = true at h12
    change (((true && decide True) && true) && r2.beqExact r3) = true at h23
    simp only [Bool.true_and, Bool.and_true, decide_true] at h12 h23
    change (((true && decide True) && true) && r1.beqExact r3) = true
    simp [resolvedTraitRef_beqExact_trans r1 r2 r3 h12 h23]
  | none, some _, _, h12, _ | some _, none, _, h12, _ => by
    change (((true && decide True) && true) && false) = true at h12; simp at h12
  | none, none, some _, _, h23 | some _, some _, none, _, h23 => by
    change (((true && decide True) && true) && false) = true at h23; simp at h23

instance : ReflBEq MonoEnv where
  rfl {a} := by
    cases a with | mk ts cs trs str =>
    have hts := monoEnv_tyArgs_beq_self ts
    change ((_ && decide True) && true) && true = true at hts
    simp only [Bool.and_true, decide_true] at hts
    have hs := monoEnv_selfTraitRef_beq_self str
    change (((true && decide True) && true) && _) = true at hs
    simp only [Bool.true_and, Bool.and_true, decide_true] at hs
    change (((_ && (cs == cs)) && ResolvedTraitRef.beqListExact trs trs) && _) = true
    simp [hts, resolvedTraitRef_beqListExact_self trs, hs]

instance : EquivBEq MonoEnv where
  symm {a b} h := by
    cases a with | mk ts1 cs1 trs1 str1 =>
    cases b with | mk ts2 cs2 trs2 str2 =>
    change (((_ && (cs1 == cs2)) && ResolvedTraitRef.beqListExact trs1 trs2) && _) = true at h
    simp only [Bool.and_eq_true] at h
    have hts := monoEnv_tyArgs_beq_symm ts1 ts2 (by
      change ((_ && decide True) && true) && true = true; simp [h.1.1.1])
    change ((_ && decide True) && true) && true = true at hts
    simp only [Bool.and_true, decide_true] at hts
    have hs := monoEnv_selfTraitRef_beq_symm str1 str2 (by
      change (((true && decide True) && true) && _) = true; simp [h.2])
    change (((true && decide True) && true) && _) = true at hs
    simp only [Bool.true_and, Bool.and_true, decide_true] at hs
    change (((_ && (cs2 == cs1)) && ResolvedTraitRef.beqListExact trs2 trs1) && _) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨hts, BEq.symm h.1.1.2⟩, resolvedTraitRef_beqListExact_symm trs1 trs2 h.1.2⟩, hs⟩
  trans {a b c} hab hbc := by
    cases a with | mk ts1 cs1 trs1 str1 =>
    cases b with | mk ts2 cs2 trs2 str2 =>
    cases c with | mk ts3 cs3 trs3 str3 =>
    change (((_ && (cs1 == cs2)) && ResolvedTraitRef.beqListExact trs1 trs2) && _) = true at hab
    change (((_ && (cs2 == cs3)) && ResolvedTraitRef.beqListExact trs2 trs3) && _) = true at hbc
    simp only [Bool.and_eq_true] at hab hbc
    have hts := monoEnv_tyArgs_beq_trans ts1 ts2 ts3
      (by change ((_ && decide True) && true) && true = true; simp [hab.1.1.1])
      (by change ((_ && decide True) && true) && true = true; simp [hbc.1.1.1])
    change ((_ && decide True) && true) && true = true at hts
    simp only [Bool.and_true, decide_true] at hts
    have hs := monoEnv_selfTraitRef_beq_trans str1 str2 str3
      (by change (((true && decide True) && true) && _) = true; simp [hab.2])
      (by change (((true && decide True) && true) && _) = true; simp [hbc.2])
    change (((true && decide True) && true) && _) = true at hs
    simp only [Bool.true_and, Bool.and_true, decide_true] at hs
    change (((_ && (cs1 == cs3)) && ResolvedTraitRef.beqListExact trs1 trs3) && _) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨hts, BEq.trans hab.1.1.2 hbc.1.1.2⟩,
      resolvedTraitRef_beqListExact_trans trs1 trs2 trs3 hab.1.2 hbc.1.2⟩, hs⟩

mutual
  private theorem cyclicTaintTree_beq_self :
      ∀ (t : CyclicTaintTree), CyclicTaintTree.beq t t = true
    | .clean | .leaf => rfl
    | .indPtr a => by simp [CyclicTaintTree.beq, cyclicTaintTree_beq_self a]
    | .fields fs => by simp [CyclicTaintTree.beq, cyclicTaintFieldsBeq_self fs]
    | .variants vs => by simp [CyclicTaintTree.beq, cyclicTaintVariantsBeq_self vs]

  private theorem cyclicTaintFieldsBeq_self :
      ∀ (fs : List (Nat × CyclicTaintTree)), cyclicTaintFieldsBeq fs fs = true
    | [] => rfl
    | (k, v) :: r => by
      simp [cyclicTaintFieldsBeq, cyclicTaintTree_beq_self v, cyclicTaintFieldsBeq_self r]

  private theorem cyclicTaintVariantsBeq_self :
      ∀ (vs : List (Int × CyclicTaintTree)), cyclicTaintVariantsBeq vs vs = true
    | [] => rfl
    | (k, v) :: r => by
      simp [cyclicTaintVariantsBeq, cyclicTaintTree_beq_self v, cyclicTaintVariantsBeq_self r]
end

mutual
  private theorem cyclicTaintTree_eq_of_beq :
      ∀ {a b : CyclicTaintTree}, CyclicTaintTree.beq a b = true → a = b
    | .clean, .clean, _ => rfl
    | .leaf, .leaf, _ => rfl
    | .indPtr a, .indPtr b, h => congrArg CyclicTaintTree.indPtr (cyclicTaintTree_eq_of_beq h)
    | .fields fs1, .fields fs2, h => congrArg CyclicTaintTree.fields (cyclicTaintFieldsBeq_eq h)
    | .variants vs1, .variants vs2, h => congrArg CyclicTaintTree.variants (cyclicTaintVariantsBeq_eq h)
    | .clean, .leaf, h | .clean, .indPtr _, h | .clean, .fields _, h | .clean, .variants _, h
    | .leaf, .clean, h | .leaf, .indPtr _, h | .leaf, .fields _, h | .leaf, .variants _, h
    | .indPtr _, .clean, h | .indPtr _, .leaf, h | .indPtr _, .fields _, h | .indPtr _, .variants _, h
    | .fields _, .clean, h | .fields _, .leaf, h | .fields _, .indPtr _, h | .fields _, .variants _, h
    | .variants _, .clean, h | .variants _, .leaf, h | .variants _, .indPtr _, h | .variants _, .fields _, h => by
      simp [CyclicTaintTree.beq] at h

  private theorem cyclicTaintFieldsBeq_eq :
      ∀ {xs ys : List (Nat × CyclicTaintTree)}, cyclicTaintFieldsBeq xs ys = true → xs = ys
    | [], [], _ => rfl
    | (k1, v1) :: r1, (k2, v2) :: r2, h => by
      simp only [cyclicTaintFieldsBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, cyclicTaintTree_eq_of_beq h.1.2, cyclicTaintFieldsBeq_eq h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [cyclicTaintFieldsBeq] at h

  private theorem cyclicTaintVariantsBeq_eq :
      ∀ {xs ys : List (Int × CyclicTaintTree)}, cyclicTaintVariantsBeq xs ys = true → xs = ys
    | [], [], _ => rfl
    | (k1, v1) :: r1, (k2, v2) :: r2, h => by
      simp only [cyclicTaintVariantsBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, cyclicTaintTree_eq_of_beq h.1.2, cyclicTaintVariantsBeq_eq h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [cyclicTaintVariantsBeq] at h
end

instance : LawfulBEq CyclicTaintTree where
  eq_of_beq h := cyclicTaintTree_eq_of_beq h
  rfl := cyclicTaintTree_beq_self _

instance : ReflBEq MonoKey where
  rfl {a} := by
    cases a with | mk f e i cg cn ct =>
    change (f == f && e == e && i == i && cg == cg && cn == cn && ct == ct) = true
    simp

instance : EquivBEq MonoKey where
  symm {a b} h := by
    cases a with | mk f1 e1 i1 cg1 cn1 ct1 =>
    cases b with | mk f2 e2 i2 cg2 cn2 ct2 =>
    change (f1 == f2 && e1 == e2 && i1 == i2 && cg1 == cg2 && cn1 == cn2 && ct1 == ct2) = true at h
    change (f2 == f1 && e2 == e1 && i2 == i1 && cg2 == cg1 && cn2 == cn1 && ct2 == ct1) = true
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨BEq.symm h.1.1.1.1.1, BEq.symm h.1.1.1.1.2⟩, BEq.symm h.1.1.1.2⟩,
      BEq.symm h.1.1.2⟩, BEq.symm h.1.2⟩, BEq.symm h.2⟩
  trans {a b c} hab hbc := by
    cases a with | mk f1 e1 i1 cg1 cn1 ct1 =>
    cases b with | mk f2 e2 i2 cg2 cn2 ct2 =>
    cases c with | mk f3 e3 i3 cg3 cn3 ct3 =>
    change (f1 == f2 && e1 == e2 && i1 == i2 && cg1 == cg2 && cn1 == cn2 && ct1 == ct2) = true at hab
    change (f2 == f3 && e2 == e3 && i2 == i3 && cg2 == cg3 && cn2 == cn3 && ct2 == ct3) = true at hbc
    change (f1 == f3 && e1 == e3 && i1 == i3 && cg1 == cg3 && cn1 == cn3 && ct1 == ct3) = true
    simp only [Bool.and_eq_true] at hab hbc ⊢
    exact ⟨⟨⟨⟨⟨BEq.trans hab.1.1.1.1.1 hbc.1.1.1.1.1, BEq.trans hab.1.1.1.1.2 hbc.1.1.1.1.2⟩,
      BEq.trans hab.1.1.1.2 hbc.1.1.1.2⟩, BEq.trans hab.1.1.2 hbc.1.1.2⟩,
      BEq.trans hab.1.2 hbc.1.2⟩, BEq.trans hab.2 hbc.2⟩

instance : ReflBEq VTableMonoKey where
  rfl {a} := by
    cases a with | mk g e =>
    change (g == g && e == e) = true
    simp

instance : EquivBEq VTableMonoKey where
  symm {a b} h := by
    cases a with | mk g1 e1 => cases b with | mk g2 e2 =>
    change (g1 == g2 && e1 == e2) = true at h
    change (g2 == g1 && e2 == e1) = true
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨BEq.symm h.1, BEq.symm h.2⟩
  trans {a b c} hab hbc := by
    cases a with | mk g1 e1 => cases b with | mk g2 e2 => cases c with | mk g3 e3 =>
    change (g1 == g2 && e1 == e2) = true at hab
    change (g2 == g3 && e2 == e3) = true at hbc
    change (g1 == g3 && e1 == e3) = true
    simp only [Bool.and_eq_true] at hab hbc ⊢
    exact ⟨BEq.trans hab.1 hbc.1, BEq.trans hab.2 hbc.2⟩

end LawfulBEqInstances

/-! ## Section 3: Private List / `Except` / Oracle Helpers -/

section Helpers

private theorem except_ite_ok_eq {α : Type} {c : Bool} {a b : Except String α} {r : α}
    (ha : ∀ e, a ≠ .ok e) (h : (if c = true then a else b) = .ok r) : b = .ok r := by
  cases c
  · simpa using h
  · exfalso; exact ha r h

private theorem except_bind_ok {α β : Type} {e : Except String α} {k : α → Except String β} {b : β}
    (h : (e >>= k) = .ok b) : ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ite_ok_mem {α : Type} {c : Bool} {a b r : α}
    (h : (if c = true then (pure a : Except String α) else pure b) = .ok r) :
    r = a ∨ r = b := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    exact Or.inr h.symm
  · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm

private theorem findSome?_mem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (b : β), xs.findSome? f = some b → ∃ x ∈ xs, f x = some b
  | [], _, h => by cases h
  | x :: xs, b, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some v =>
      rw [hx] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨x, List.Mem.head _, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := findSome?_mem f xs b h
      exact ⟨y, List.Mem.tail _ hy, hfy⟩

private theorem forIn_list_append_all {α β : Type} (xs : List α) (f : α → Except String β)
    (P : β → Prop) (hf : ∀ x ∈ xs, ∀ b, f x = .ok b → P b) :
    ∀ acc : List β, (∀ y ∈ acc, P y) → ∀ res,
      (forIn xs acc (fun x a => do let r ← f x; pure (ForInStep.yield (a ++ [r]))) : Except String _) = .ok res →
      ∀ y ∈ res, P y := by
  induction xs with
  | nil =>
    intro acc hacc res hfor
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; exact hacc
  | cons hd tl ih =>
    intro acc hacc res hfor
    simp only [List.forIn_cons, bind, Except.bind] at hfor
    cases hr : f hd with
    | error _ => rw [hr] at hfor; cases hfor
    | ok r =>
      rw [hr] at hfor; dsimp only [pure, Except.pure] at hfor
      refine ih (fun x hx => hf x (List.Mem.tail _ hx)) (acc ++ [r]) (fun y hy => ?_) res hfor
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact hacc y hy
      · rw [hy]; exact hf hd (List.Mem.head _) r hr

private theorem mapM_except_all {α β : Type} (xs : List α) (f : α → Except String β)
    (P : β → Prop) (hf : ∀ x ∈ xs, ∀ b, f x = .ok b → P b) :
    ∀ res, xs.mapM f = .ok res → ∀ y ∈ res, P y := by
  induction xs with
  | nil =>
    intro res hmap
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hmap
    subst hmap; intro _ h0; cases h0
  | cons hd tl ih =>
    intro res hmap y hy
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hmap
    cases hr : f hd with
    | error _ => rw [hr] at hmap; cases hmap
    | ok b =>
      rw [hr] at hmap; dsimp only at hmap
      cases htl : tl.mapM f with
      | error _ => rw [htl] at hmap; cases hmap
      | ok bs =>
        rw [htl] at hmap; simp only [Except.ok.injEq] at hmap; subst res
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hf hd (List.Mem.head _) y hr
        · exact ih (fun x hx => hf x (List.Mem.tail _ hx)) bs htl y hy

private theorem oracle_lookup?_mem {oracle : LayoutOracle} {declId : Nat}
    {typeArgKeys : List NominalTyKey} {constArgs : List Int}
    {traitArgKeys : List (Option TraitArgKey)} {entry : OracleEntry}
    (h : oracle.lookup? declId typeArgKeys constArgs traitArgKeys = some entry) :
    entry ∈ oracle.entries := by
  unfold LayoutOracle.lookup? at h
  exact List.mem_of_find?_eq_some h

private theorem scalarResolved_eq_ok (T : Type) [Target T] (ty : Ty) (inh : Bool) {r : ResolvedTy}
    (hr : ((do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return ({ ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy) = .ok r) :
    ∃ layout, ty.layout? T = some layout ∧
      r = { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay => simp only [hlay, pure, Except.pure, Except.ok.injEq] at hr; exact ⟨lay, rfl, hr.symm⟩

private theorem scalarResolved_toOption_some (T : Type) [Target T] (ty : Ty) (inh : Bool) {r : ResolvedTy}
    (hr : ((do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return ({ ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy).toOption = some r) :
    ∃ layout, ty.layout? T = some layout ∧
      r = { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw, Except.toOption] at hr
  | some lay =>
    simp only [hlay, pure, Except.pure, Except.toOption, Option.some.injEq] at hr
    exact ⟨lay, rfl, hr.symm⟩

private theorem option_forIn_list_inv {α σ : Type} (xs : List α) (init res : σ)
    (step : α → σ → Option (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ x ∈ xs, ∀ s st, Inv s → step x s = some st →
      Inv (match st with | .done s' => s' | .yield s' => s'))
    (hRun : (forIn xs init step : Option σ) = some res) :
    Inv res := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Option.some.injEq] at hRun
    subst hRun; exact hInit
  | cons x tl ih =>
    simp only [List.forIn_cons, bind] at hRun
    cases hs : step x init with
    | none => simp [hs] at hRun
    | some st =>
      have h1 := hStep x (List.Mem.head _) init st hInit hs
      simp only [hs, Option.bind_some] at hRun
      cases st with
      | done s' =>
        simp only [pure, Option.some.injEq] at hRun
        subst hRun; exact h1
      | yield s' =>
        exact ih s' h1 (fun y hy => hStep y (List.Mem.tail _ hy)) hRun

private theorem id_forIn_list_inv {α σ : Type} (xs : List α) (init : σ)
    (step : α → σ → Id (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ x ∈ xs, ∀ s, Inv s → Inv (Id.run (step x s)).value) :
    Inv (Id.run (forIn (m := Id) xs init step)) := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons x tl ih =>
    simp only [List.forIn_cons, bind]
    have h1 := hStep x (List.Mem.head _) init hInit
    cases hs : step x init with
    | done s' => simpa [hs, pure, Id.run, ForInStep.value] using h1
    | yield s' =>
      have h1' : Inv s' := by simpa [hs, Id.run, ForInStep.value] using h1
      exact ih s' h1' (fun y hy => hStep y (List.Mem.tail _ hy))

private theorem id_forIn_array_inv {α σ : Type} (arr : Array α) (init : σ)
    (step : α → σ → Id (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ x ∈ arr.toList, ∀ s, Inv s → Inv (Id.run (step x s)).value) :
    Inv (Id.run (forIn (m := Id) arr init step)) := by
  rw [← Array.forIn_toList]
  exact id_forIn_list_inv arr.toList init step Inv hInit hStep

private theorem id_forIn_range_inv {σ : Type} (range : Std.Legacy.Range) (init : σ)
    (step : Nat → σ → Id (ForInStep σ)) (Inv : σ → Prop)
    (hInit : Inv init)
    (hStep : ∀ i, ∀ s, Inv s → Inv (Id.run (step i s)).value) :
    Inv (Id.run (forIn (m := Id) range init step)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact id_forIn_list_inv _ init step Inv hInit (fun i _ s hs => hStep i s hs)

private theorem option_bind_some {α β : Type} {x : Option α} {k : α → Option β} {b : β}
    (h : (x >>= k) = some b) : ∃ a, x = some a ∧ k a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem option_orElse_some {α : Type} {a : Option α} {b : Unit → Option α} {r : α}
    (h : HOrElse.hOrElse a b = some r) : a = some r ∨ b () = some r := by
  cases a with
  | some v => simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h; exact Or.inl (congrArg some h)
  | none => simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h; exact Or.inr h

private theorem ite_none_some {α : Type} {c : Prop} [Decidable c] {k : Option α} {r : α}
    (h : (if c then none else k) = some r) : k = some r := by
  by_cases hc : c
  · simp [hc] at h
  · simpa [hc] using h

private theorem ite_some_elim {α : Type} {c : Prop} [Decidable c]
    {a b : Option α} {r : α} (h : (if c then a else b) = some r) :
    a = some r ∨ b = some r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private theorem array_setIfInBounds_some_mem {α : Type} {arr : Array (Option α)}
    {i : Nat} {v : α} {P : α → Prop}
    (harr : ∀ x, some x ∈ arr.toList → P x) (hv : P v) :
    ∀ x, some x ∈ (arr.set! i (some v)).toList → P x := by
  intro x hx
  have hx' : some x ∈ arr.toList.set i (some v) := by
    simpa [Array.set!_eq_setIfInBounds] using hx
  rcases List.mem_or_eq_of_mem_set hx' with hmem | heq
  · exact harr x hmem
  · injection heq with hxeq; subst hxeq; exact hv

end Helpers

/-! ## Section 4: Parametric Structural Invariant Preservation for `resolvePoly?` / `resolveTraitRef?` -/

section ParametricPreservation

private def TraitRefInv (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → Prop) : ResolvedTraitRef → Prop
  | .Impl _ tArgs _ trArgs =>
    (∀ r ∈ tArgs, P r) ∧ (∀ tr ∈ trArgs, TraitRefInv P Q tr)
  | .Builtin _ assocs _ =>
    ∀ p ∈ assocs, P p.2
  | .Dyn _ tArgs _ _ _ _ ak _ =>
    (∀ r ∈ tArgs, P r) ∧ Q ak
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => True

private def EnvInv (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → Prop) (env : MonoEnv) : Prop :=
  (∀ r ∈ env.tyArgs, P r) ∧
  (∀ tr ∈ env.traitArgs, TraitRefInv P Q tr) ∧
  (∀ tr, env.selfTraitRef? = some tr → TraitRefInv P Q tr)

private theorem EnvInv.empty (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → Prop) :
    EnvInv P Q { tyArgs := [], constArgs := [], traitArgs := [] } :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem assocDestructInfo_toResolvedTraitRef_inv (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → Prop) (info : AssocDestructInfo) :
    TraitRefInv P Q info.toResolvedTraitRef := by
  cases info <;> simp [AssocDestructInfo.toResolvedTraitRef, TraitRefInv]

private theorem resolveNominalTyKey?_inv (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop) (C : Bool → Prop) (M : Bool → Option Bool → Prop)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false) (hM_none : ∀ u, M u none) (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly isCycleStub nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, isCycleStub, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hDyn : ∀ tn pointee assocCyc dynAssocs dynAssocDestructs rawArgKeys nomKey rawUnpin? rawUnsafeUnpin?,
      C assocCyc → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty := .TraitObject tn, pointee, isCycleStub := assocCyc, dynAssocs, dynAssocDestructs,
          dynAssocTraitArgs := normDynAssocArgKeys rawArgKeys,
          nominalKey := nomKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nominalKey }) :
    ∀ (fuel : Nat) (nk : NominalTyKey) (allowPo : Bool) (r : ResolvedTy),
      resolveNominalTyKey? T bundle nk fuel allowPo = some r → P r
  | 0, _, _, _, h => by simp [resolveNominalTyKey?] at h
  | fuel' + 1, nk, allowPo, r, h => by
    have ih := resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hDyn hUpd fuel'
    unfold resolveNominalTyKey? at h
    cases nk with
    | int it ps =>
      dsimp only at h
      split at h <;> try cases h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T (.Int it) true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | bool =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T .Bool true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | char =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T IntType.charType true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | rawByte =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T rawByteTy true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | never =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T neverTy false hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | str =>
      dsimp only at h
      obtain ⟨lay, _, h1⟩ := option_bind_some h
      simp only [pure, Option.some.injEq] at h1; subst h1
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | dynMetadata pKey =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | vtablePtr tid =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T (.Ptr (.VTablePtr ⟨mkName tid⟩)) true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | fnDef k =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T unitTy true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | fnPtr abi ins out? br =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r0, hsr, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T (.Ptr .FnPtr) true hsr
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | ref mutbl pKey =>
      dsimp only at h
      obtain ⟨rPt, _, h1⟩ := option_bind_some h
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ rPt.pointee.inhabited hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | rawPtr mutbl pKey =>
      dsimp only at h
      obtain ⟨_, _, h1⟩ := option_bind_some h
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ true hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | box pKey allocKey? =>
      dsimp only at h
      split at h <;> try cases h
      obtain ⟨rPt, _, h1⟩ := option_bind_some h
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ rPt.pointee.inhabited hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | nonNull pKey =>
      dsimp only at h
      obtain ⟨_, _, h1⟩ := option_bind_some h
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ true hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | ptrMetadata pKey =>
      dsimp only at h
      obtain ⟨_, _, h1⟩ := option_bind_some h
      replace h1 := ite_none_some h1
      obtain ⟨r0, hsr, hret⟩ := option_bind_some h1
      obtain ⟨_, _, rfl⟩ := scalarResolved_toOption_some T _ true hsr
      simp only [pure, Option.some.injEq] at hret; subst hret
      exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
    | array elemKey mCount =>
      dsimp only at h
      replace h := ite_none_some h
      obtain ⟨rElem, hrE, h1⟩ := option_bind_some h
      have hEM := hP_M rElem (ih elemKey _ rElem hrE)
      replace h1 := ite_none_some h1
      obtain ⟨lay, _, h2⟩ := option_bind_some h1
      cases lay <;> try (cases h2; done)
      replace h2 := ite_none_some h2
      split at h2 <;> try (cases h2; done)
      split at h2 <;> try (cases h2; done)
      simp only [pure, Option.some.injEq] at h2; subst h2
      exact hBasic _ _ _ false _ _ _ hC_false hEM.1 hEM.2
    | slice elemKey =>
      dsimp only at h
      obtain ⟨rElem, hrE, h1⟩ := option_bind_some h
      have hEM := hP_M rElem (ih elemKey _ rElem hrE)
      replace h1 := ite_none_some h1
      obtain ⟨_, _, h2⟩ := option_bind_some h1
      split at h2 <;> try (cases h2; done)
      simp only [pure, Option.some.injEq] at h2; subst h2
      exact hBasic _ _ _ false _ _ _ hC_false hEM.1 hEM.2
    | pattern baseKey patOpt =>
      dsimp only at h
      obtain ⟨rBase, hrB, h1⟩ := option_bind_some h
      have hB := ih baseKey _ rBase hrB
      cases patOpt with
      | none =>
        simp only [pure, Option.some.injEq] at h1; subst h1
        exact hUpd rBase rBase.ty rBase.pointee _ rfl hB
      | some _ =>
        dsimp only at h1
        replace h1 := ite_none_some h1
        replace h1 := ite_none_some h1
        simp only [pure, Option.some.injEq] at h1; subst h1
        exact hUpd rBase _ _ _ rfl hB
    | dynTrait tid isFreeze isUnpin rawUnpin rawUnsafeUnpin ats assocs assocTraitArgs =>
      simp only [Option.some.injEq] at h; subst h
      exact hDyn ⟨mkName tid⟩ _ false _ _ assocTraitArgs _ _ _
        hC_false (hM_norm _ _) (hM_norm _ _)
    | adt declId subNoms subConsts =>
      dsimp only at h
      obtain ⟨_, _, h1⟩ := option_bind_some h
      split at h1
      · cases h1
      · rename_i entry rest _
        replace h1 := ite_none_some h1
        cases hpi : entry.pointeeInfo with
        | none => rw [hpi] at h1; cases h1
        | some pi =>
          rw [hpi] at h1; dsimp only at h1
          replace h1 := ite_none_some h1
          simp only [pure, Option.some.injEq] at h1; subst h1
          exact hBasic _ _ _ false _ _ _ hC_false (hM_norm _ _) (hM_norm _ _)
    | float _ | unsupported _ | unknown => cases h

private theorem toOption_eq_some_iff {α : Type} {e : Except String α} {a : α} :
    e.toOption = some a ↔ e = .ok a := by
  cases e <;> simp [Except.toOption]

private theorem unifyImplPolyPattern?_inv (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop) (Q : List (Option DynTraitArgKey) → Prop)
    (C : Bool → Prop) (M : Bool → Option Bool → Prop)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false) (hM_none : ∀ u, M u none) (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly isCycleStub nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, isCycleStub, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hDyn : ∀ tn pointee assocCyc dynAssocs dynAssocDestructs rawArgKeys nomKey rawUnpin? rawUnsafeUnpin?,
      C assocCyc → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty := .TraitObject tn, pointee, isCycleStub := assocCyc, dynAssocs, dynAssocDestructs,
          dynAssocTraitArgs := normDynAssocArgKeys rawArgKeys,
          nominalKey := nomKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nominalKey })
    (fuel : Nat)
    (hPoly : ∀ m ≤ fuel, ∀ env id allowPo r, EnvInv P Q env → resolvePoly? T bundle env id allowPo m = .ok r → P r) :
    ∀ (f : Nat), f ≤ fuel →
      ∀ (patId : PolyTyId) (rArg : ResolvedTy) (argHint? : Option (PolyTyId × MonoEnv))
        (tb tb' : Array (Option ResolvedTy)) (cb cb' : Array (Option Int)),
        P rArg →
        (∀ pid henv, argHint? = some (pid, henv) → EnvInv P Q henv) →
        (∀ x, some x ∈ tb.toList → P x) →
        unifyImplPolyPattern? T bundle patId rArg tb cb f argHint? = some (tb', cb') →
        ∀ x, some x ∈ tb'.toList → P x
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [unifyImplPolyPattern?] at h
  | f' + 1, hf, patId, rArg, argHint?, tb, tb', cb, cb', hrArg, hHint, htb, h => by
    have hf' : f' ≤ fuel := Nat.le_of_succ_le hf
    have ih := unifyImplPolyPattern?_inv T bundle P Q C M hP_M hC_false hM_none hM_norm hBasic hDyn hUpd fuel hPoly f' hf'
    have hNom := resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hDyn hUpd f'
    have hPoly_f' : ∀ env id allowPo r, EnvInv P Q env → resolvePoly? T bundle env id allowPo f' = .ok r → P r :=
      hPoly f' hf'
    conv at h => lhs; whnf
    split at h
    · cases h
    · split at h
      · rcases ite_some_elim h with h | h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact array_setIfInBounds_some_mem htb hrArg
          · rcases ite_some_elim h with h | h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩; exact htb
            · cases h
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · rcases ite_some_elim h with h | h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact htb
        · cases h
      · -- .Ref mutbl ptPat
        cases hnk : rArg.nominalKey <;> rw [hnk] at h <;> try (cases h; done)
        dsimp only at h
        replace h := ite_none_some h
        split at h <;> try (cases h; done)
        rename_i rPt subHint? hrPtPair
        have hSub : P rPt ∧ ∀ pid henv, subHint? = some (pid, henv) → EnvInv P Q henv := by
          rcases option_orElse_some hrPtPair with h1 | h2
          · cases harg : argHint? with
            | none => simp [harg] at h1
            | some pr =>
              rcases pr with ⟨hPid, hEnv⟩
              have hEnvInv := hHint hPid hEnv harg
              rw [harg] at h1; dsimp only at h1
              split at h1 <;> try (cases h1; done)
              split at h1 <;> try (cases h1; done)
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
              obtain ⟨r0, hr0, rfl, rfl⟩ := h1
              exact ⟨hPoly_f' _ _ true r0 hEnvInv (toOption_eq_some_iff.mp hr0),
                fun _ _ heq => by injection heq with heq; cases heq; exact hEnvInv⟩
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
            obtain ⟨r0, hr0, rfl, rfl⟩ := h2
            exact ⟨hNom _ true r0 hr0, fun _ _ hc => by cases hc⟩
        exact ih _ rPt subHint? tb tb' cb cb' hSub.1 hSub.2 htb h
      · -- .RawPtr mutbl ptPat
        cases hnk : rArg.nominalKey <;> rw [hnk] at h <;> try (cases h; done)
        dsimp only at h
        replace h := ite_none_some h
        split at h <;> try (cases h; done)
        rename_i rPt subHint? hrPtPair
        have hSub : P rPt ∧ ∀ pid henv, subHint? = some (pid, henv) → EnvInv P Q henv := by
          rcases option_orElse_some hrPtPair with h1 | h2
          · cases harg : argHint? with
            | none => simp [harg] at h1
            | some pr =>
              rcases pr with ⟨hPid, hEnv⟩
              have hEnvInv := hHint hPid hEnv harg
              rw [harg] at h1; dsimp only at h1
              split at h1 <;> try (cases h1; done)
              split at h1 <;> try (cases h1; done)
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
              obtain ⟨r0, hr0, rfl, rfl⟩ := h1
              exact ⟨hPoly_f' _ _ true r0 hEnvInv (toOption_eq_some_iff.mp hr0),
                fun _ _ heq => by injection heq with heq; cases heq; exact hEnvInv⟩
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
            obtain ⟨r0, hr0, rfl, rfl⟩ := h2
            refine ⟨?_, fun _ _ hc => by cases hc⟩
            rcases option_orElse_some hr0 with h2a | h2b
            · exact hNom _ true r0 h2a
            · simp only [Option.map_eq_some_iff] at h2b
              obtain ⟨mk, _, rfl⟩ := h2b
              exact hBasic _ _ true false _ none none hC_false (hM_none _) (hM_none _)
        exact ih _ rPt subHint? tb tb' cb cb' hSub.1 hSub.2 htb h
      · -- .Array elemPat countPat
        cases hnk : rArg.nominalKey <;> rw [hnk] at h <;> try (cases h; done)
        dsimp only at h
        split at h <;> try (cases h; done)
        rename_i cb1 rElem subHint? _ hrElemPair
        have hSub : P rElem ∧ ∀ pid henv, subHint? = some (pid, henv) → EnvInv P Q henv := by
          rcases option_orElse_some hrElemPair with h1 | h2
          · cases harg : argHint? with
            | none => simp [harg] at h1
            | some pr =>
              rcases pr with ⟨hPid, hEnv⟩
              have hEnvInv := hHint hPid hEnv harg
              rw [harg] at h1; dsimp only at h1
              split at h1 <;> try (cases h1; done)
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
              obtain ⟨r0, hr0, rfl, rfl⟩ := h1
              exact ⟨hPoly_f' _ _ _ r0 hEnvInv (toOption_eq_some_iff.mp hr0),
                fun _ _ heq => by injection heq with heq; cases heq; exact hEnvInv⟩
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
            obtain ⟨r0, hr0, rfl, rfl⟩ := h2
            exact ⟨hNom _ _ r0 hr0, fun _ _ hc => by cases hc⟩
        exact ih _ rElem subHint? tb tb' cb1 cb' hSub.1 hSub.2 htb h
      · -- .Slice elemPat
        cases hnk : rArg.nominalKey <;> rw [hnk] at h <;> try (cases h; done)
        dsimp only at h
        split at h <;> try (cases h; done)
        rename_i rElem subHint? hrElemPair
        have hSub : P rElem ∧ ∀ pid henv, subHint? = some (pid, henv) → EnvInv P Q henv := by
          rcases option_orElse_some hrElemPair with h1 | h2
          · cases harg : argHint? with
            | none => simp [harg] at h1
            | some pr =>
              rcases pr with ⟨hPid, hEnv⟩
              have hEnvInv := hHint hPid hEnv harg
              rw [harg] at h1; dsimp only at h1
              split at h1 <;> try (cases h1; done)
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
              obtain ⟨r0, hr0, rfl, rfl⟩ := h1
              exact ⟨hPoly_f' _ _ _ r0 hEnvInv (toOption_eq_some_iff.mp hr0),
                fun _ _ heq => by injection heq with heq; cases heq; exact hEnvInv⟩
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
            obtain ⟨r0, hr0, rfl, rfl⟩ := h2
            exact ⟨hNom _ _ r0 hr0, fun _ _ hc => by cases hc⟩
        exact ih _ rElem subHint? tb tb' cb cb' hSub.1 hSub.2 htb h
      · -- .Pattern basePat patOpt
        cases hnk : rArg.nominalKey with
        | nonNull ptNom =>
          rw [hnk] at h; dsimp only at h
          replace h := ite_none_some h
          cases hgb : getPolyTy? bundle _ with
          | error _ => rw [hgb] at h; cases h
          | ok defnB =>
            rw [hgb] at h; cases defnB <;> try (cases h; done)
            rename_i ptPat
            dsimp only at h
            split at h <;> try (cases h; done)
            rename_i rPt subHint? hrPtPair
            have hSub : P rPt ∧ ∀ pid henv, subHint? = some (pid, henv) → EnvInv P Q henv := by
              rcases option_orElse_some hrPtPair with h1 | h2
              · cases harg : argHint? with
                | none => simp [harg] at h1
                | some pr =>
                  rcases pr with ⟨hPid, hEnv⟩
                  have hEnvInv := hHint hPid hEnv harg
                  rw [harg] at h1; dsimp only at h1
                  split at h1 <;> try (cases h1; done)
                  split at h1 <;> try (cases h1; done)
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
                  obtain ⟨r0, hr0, rfl, rfl⟩ := h1
                  exact ⟨hPoly_f' _ _ true r0 hEnvInv (toOption_eq_some_iff.mp hr0),
                    fun _ _ heq => by injection heq with heq; cases heq; exact hEnvInv⟩
              · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
                obtain ⟨r0, hr0, rfl, rfl⟩ := h2
                exact ⟨hNom _ true r0 hr0, fun _ _ hc => by cases hc⟩
            exact ih ptPat rPt subHint? tb tb' cb cb' hSub.1 hSub.2 htb h
        | pattern baseNom patOpt2 =>
          rw [hnk] at h; dsimp only at h
          replace h := ite_none_some h
          split at h <;> try (cases h; done)
          rename_i rBase subHint? hrBasePair
          have hSub : P rBase ∧ ∀ pid henv, subHint? = some (pid, henv) → EnvInv P Q henv := by
            rcases option_orElse_some hrBasePair with h1 | h2
            · cases harg : argHint? with
              | none => simp [harg] at h1
              | some pr =>
                rcases pr with ⟨hPid, hEnv⟩
                have hEnvInv := hHint hPid hEnv harg
                rw [harg] at h1; dsimp only at h1
                split at h1 <;> try (cases h1; done)
                split at h1 <;> try (cases h1; done)
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
                obtain ⟨r0, hr0, rfl, rfl⟩ := h1
                exact ⟨hPoly_f' _ _ _ r0 hEnvInv (toOption_eq_some_iff.mp hr0),
                  fun _ _ heq => by injection heq with heq; cases heq; exact hEnvInv⟩
            · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
              obtain ⟨r0, hr0, rfl, rfl⟩ := h2
              exact ⟨hNom _ _ r0 hr0, fun _ _ hc => by cases hc⟩
          exact ih _ rBase subHint? tb tb' cb cb' hSub.1 hSub.2 htb h
        | _ => rw [hnk] at h; cases h
      · -- .Adt declId patTys patConsts _
        cases hnk : rArg.nominalKey with
        | adt d2 subNoms subConsts =>
          rw [hnk] at h; dsimp only at h
          replace h := ite_none_some h
          obtain ⟨cb0, _, hfor⟩ := option_bind_some h
          obtain ⟨⟨cbRes, tbRes⟩, hloop, hret⟩ := option_bind_some hfor
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at hret
          rcases hret with ⟨rfl, rfl⟩
          refine option_forIn_list_inv (_ : List ((PolyTyId × NominalTyKey) × Nat)) (cb0, tb) (cbRes, tbRes) _
            (fun p => ∀ x, some x ∈ p.2.toList → P x) htb ?_ hloop
          rintro ⟨⟨tPat, sNom⟩, i⟩ _ ⟨curCb, curTb⟩ st hcur hstep
          dsimp only at hstep
          obtain ⟨rSub, hrSubOpt, hstep2⟩ := option_bind_some hstep
          obtain ⟨⟨tbNxt, cbNxt⟩, hunif, hstep3⟩ := option_bind_some hstep2
          simp only [pure, Option.some.injEq] at hstep3; subst hstep3
          have hExtractSome : ∀ (hEnv : MonoEnv) (m : Option (List PolyTyId × MonoEnv))
              (hM : ∀ htys henv, m = some (htys, henv) → henv = hEnv)
              (hInv : EnvInv P Q hEnv) (pid : PolyTyId) (henv : MonoEnv),
              (m.bind fun p : List PolyTyId × MonoEnv => p.1[i]?.map (·, p.2)) = some (pid, henv) →
              EnvInv P Q henv := by
            intro hEnv m hM hInv pid henv hbind
            obtain ⟨⟨hTys, he0⟩, hsome, hmap⟩ := option_bind_some hbind
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hmap
            rcases hmap with ⟨_, _, rfl, rfl⟩
            rw [hM hTys he0 hsome]; exact hInv
          cases harg : argHint? with
          | none =>
            rw [harg] at hrSubOpt hunif; dsimp only at hrSubOpt hunif
            have hrSub : P rSub := by
              rcases option_orElse_some hrSubOpt with h1 | h23
              · exact hNom sNom true rSub h1
              · rcases option_orElse_some h23 with h2 | h3
                · simp at h2
                · simp only [Option.map_eq_some_iff] at h3
                  obtain ⟨mk, _, rfl⟩ := h3
                  exact hBasic _ _ true false _ none none hC_false (hM_none _) (hM_none _)
            exact ih tPat rSub _ curTb tbNxt curCb cbNxt hrSub (fun _ _ hc => by simp at hc) hcur hunif
          | some pr =>
            rcases pr with ⟨hPid, hEnv⟩
            rw [harg] at hrSubOpt hunif; dsimp only at hrSubOpt hunif
            have hEnvInv := hHint hPid hEnv harg
            have hrSub : P rSub := by
              rcases option_orElse_some hrSubOpt with h1 | h23
              · exact hNom sNom true rSub h1
              · rcases option_orElse_some h23 with h2 | h3
                · obtain ⟨⟨ht, he⟩, hsome, hopt⟩ := option_bind_some h2
                  have heEnv : EnvInv P Q he := hExtractSome hEnv _ (fun htys henv hm => by
                    split at hm <;> try (cases hm; done)
                    split at hm <;> try (cases hm; done)
                    simp only [Option.some.injEq, Prod.mk.injEq] at hm; exact hm.2.symm) hEnvInv ht he hsome
                  exact hPoly_f' he ht true rSub heEnv (toOption_eq_some_iff.mp hopt)
                · simp only [Option.map_eq_some_iff] at h3
                  obtain ⟨mk, _, rfl⟩ := h3
                  exact hBasic _ _ true false _ none none hC_false (hM_none _) (hM_none _)
            refine ih tPat rSub _ curTb tbNxt curCb cbNxt hrSub (fun pid henv hbind => ?_) hcur hunif
            exact hExtractSome hEnv _ (fun htys henv0 hm => by
              split at hm <;> try (cases hm; done)
              split at hm <;> try (cases hm; done)
              simp only [Option.some.injEq, Prod.mk.injEq] at hm; exact hm.2.symm) hEnvInv pid henv hbind
        | _ => rw [hnk] at h; cases h
      · cases h

local macro "solve_tier2BC"
    h2:ident T:ident bundle:ident P:ident Q:ident baseTid:ident
    rTargetTys:ident fuel':ident targetHints:ident tr:ident
    hrTys:ident hHints:ident hUnif:ident hPoly_f':ident ihB:ident hTier2C:ident : tactic => `(tactic| (
  have h2loc := $h2
  try dsimp only at h2loc
  cases hrun : (forIn (m := Id) ($bundle).traitImpls (none, PUnit.unit) _).1 with
  | none =>
    rw [hrun] at h2loc; dsimp only at h2loc
    exact ($hTier2C) h2loc
  | some res => sorry))

private theorem resolveBuiltinParentForTys?_step (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → Prop)
    (C : Bool → Prop) (M : Bool → Option Bool → Prop)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false) (hM_none : ∀ u, M u none) (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly isCycleStub nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, isCycleStub, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hDyn : ∀ tn pointee assocCyc dynAssocs dynAssocDestructs rawArgKeys nomKey rawUnpin? rawUnsafeUnpin?,
      C assocCyc → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty := .TraitObject tn, pointee, isCycleStub := assocCyc, dynAssocs, dynAssocDestructs,
          dynAssocTraitArgs := normDynAssocArgKeys rawArgKeys,
          nominalKey := nomKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nominalKey })
    (fuel' : Nat)
    (ihB : ∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir targetHints tr,
      (∀ r ∈ rTargetTys, P r) →
      (∀ p ∈ targetHints, ∀ pid henv, p = some (pid, henv) → EnvInv P Q henv) →
      resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? fuel' wantDk? isDir targetHints = some tr →
      TraitRefInv P Q tr)
    (ihT : ∀ env id tr, EnvInv P Q env → resolveTraitRef? T bundle env id fuel' = .ok tr → TraitRefInv P Q tr)
    (ihP : ∀ m ≤ fuel', ∀ env id allowPo r, EnvInv P Q env → resolvePoly? T bundle env id allowPo m = .ok r → P r) :
    ∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir targetHints tr,
      (∀ r ∈ rTargetTys, P r) →
      (∀ p ∈ targetHints, ∀ pid henv, p = some (pid, henv) → EnvInv P Q henv) →
      resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? (fuel' + 1) wantDk? isDir targetHints = some tr →
      TraitRefInv P Q tr := by
  intro baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir targetHints tr hrTys hHints h
  have hNom := resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hDyn hUpd fuel'
  have hUnif := unifyImplPolyPattern?_inv T bundle P Q C M hP_M hC_false hM_none hM_norm hBasic hDyn hUpd fuel' ihP fuel' (Nat.le_refl _)
  have hPoly_f' := ihP fuel' (Nat.le_refl _)
  conv at h => lhs; whnf
  have hTrivImpl0 : ∀ id0, TraitRefInv P Q (.Impl id0 [] [] []) := fun _ => by simp [TraitRefInv]
  have hTrivNoop : TraitRefInv P Q .NoopDestruct := by simp [TraitRefInv]
  have hTrivBuiltinNil : ∀ t b, TraitRefInv P Q (.Builtin t [] b) := fun _ _ => by simp [TraitRefInv]
  replace h := ite_none_some h
  dsimp only at h
  rcases ite_some_elim h with h | h
  · injection h with h; subst h; exact hTrivBuiltinNil _ _
  · have hIteJoin : ∀ {c : Prop} [Decidable c] {a b : Option ResolvedTraitRef},
        ((b = some tr → TraitRefInv P Q tr) → a = some tr → TraitRefInv P Q tr) →
        (b = some tr → TraitRefInv P Q tr) →
        (if c then a else b) = some tr →
        TraitRefInv P Q tr := by
      intro c _ a b ha hb h0
      rcases ite_some_elim h0 with h0 | h0
      · exact ha hb h0
      · exact hb h0
    have hCidJoin : ∀ (F : Option Nat → Option ResolvedTraitRef),
        ((F none = some tr → TraitRefInv P Q tr) → ∀ c, F (some c) = some tr → TraitRefInv P Q tr) →
        (F none = some tr → TraitRefInv P Q tr) →
        ∀ cOpt, F cOpt = some tr → TraitRefInv P Q tr := by
      intro F hS hN cOpt hm
      cases cOpt with
      | some c => exact hS hN c hm
      | none => exact hN hm
    have hTier2C : ∀ {c1 c2 c3 : Bool},
        (if c1 then if c2 then some (ResolvedTraitRef.Builtin tid [] true) else none
         else if c3 then some (ResolvedTraitRef.Builtin tid [] false) else none) = some tr →
        TraitRefInv P Q tr := by
      intro c1 c2 c3 hc
      rcases ite_some_elim hc with hc | hc
      · rcases ite_some_elim hc with hc | hc
        · injection hc with hc; subst hc; exact hTrivBuiltinNil _ _
        · cases hc
      · rcases ite_some_elim hc with hc | hc
        · injection hc with hc; subst hc; exact hTrivBuiltinNil _ _
        · cases hc
    refine hIteJoin (fun hRest1 hD => ?_) (fun h1 => ?_) h
    · cases rTargetTys with
      | nil => exact hRest1 hD
      | cons rSelf tl =>
        cases tl with
        | cons _ _ => exact hRest1 hD
        | nil =>
          dsimp only at hD
          rcases ite_some_elim hD with hD | hD
          · injection hD with hD; subst hD; exact hTrivNoop
          · cases hnk : rSelf.nominalKey <;> rw [hnk] at hD <;> dsimp only at hD <;> try (exact hRest1 hD)
            · rcases ite_some_elim hD with hD | hD
              · injection hD with hD; subst hD; exact hTrivNoop
              · cases hrn : resolveNominalTyKey? T bundle _ fuel' true with
                | none => rw [hrn] at hD; exact hRest1 hD
                | some rElem =>
                  rw [hrn] at hD; dsimp only at hD
                  rcases ite_some_elim hD with hD | hD
                  · injection hD with hD; subst hD; exact hTrivNoop
                  · exact hRest1 hD
            · cases hrn : resolveNominalTyKey? T bundle _ fuel' true with
              | none => rw [hrn] at hD; exact hRest1 hD
              | some rBase =>
                rw [hrn] at hD; dsimp only at hD
                cases hrib : resolveBuiltinParentForTys? T bundle baseTid none tid [rBase] [] none fuel' none false [] with
                | none => rw [hrib] at hD; exact hRest1 hD
                | some res =>
                  rw [hrib] at hD; dsimp only at hD
                  injection hD with hD; subst res
                  exact ihB baseTid none tid [rBase] [] none none false [] tr
                    (fun z hz => by simp only [List.mem_singleton] at hz; rw [hz]; exact hNom _ true rBase hrn)
                    (fun _ hp => by cases hp)
                    hrib
            · rcases ite_some_elim hD with hD | hD
              · injection hD with hD; subst hD; exact hTrivNoop
              · rcases ite_some_elim hD with hD | hD
                · cases hfind : bundle.traitImpls.find? _ with
                  | some cand =>
                    rw [hfind] at hD; dsimp only at hD
                    injection hD with hD; subst hD; exact hTrivImpl0 _
                  | none =>
                    rw [hfind] at hD; dsimp only at hD
                    rcases ite_some_elim hD with hD | hD
                    · injection hD with hD; subst hD; exact hTrivNoop
                    · exact hRest1 hD
                · rcases ite_some_elim hD with hD | hD
                  · injection hD with hD; subst hD; exact hTrivNoop
                  · exact hRest1 hD
    · generalize hcOpt : cid? = cOpt at h1
      clear hcOpt
      revert cOpt h1
      refine hCidJoin _ (fun hRest2 cid h1S => ?_) (fun h2 => ?_)
      · dsimp only [bind, Monad.toBind, Id.instMonad, pure, Id.run] at h1S
        cases hcm : (forIn (m := Id) bundle.traitRefs ([] : List ResolvedTraitRef) _) with
        | nil => rw [hcm] at h1S; exact hRest2 h1S
        | cons only tl =>
          rw [hcm] at h1S
          cases tl with
          | cons _ _ => exact hRest2 h1S
          | nil =>
            dsimp only at h1S
            injection h1S with h1S; subst only
            refine id_forIn_array_inv bundle.traitRefs ([] : List ResolvedTraitRef) _
              (fun cms => ∀ cm ∈ cms, TraitRefInv P Q cm)
              (fun _ hm0 => by cases hm0)
              (fun trDef _ cms hcms => ?_)
              tr (by dsimp only [Id.run]; rw [hcm]; exact List.Mem.head _)
            have hStepIte1 : ∀ {c : Bool} {a : ForInStep (List ResolvedTraitRef)},
                (∀ cm ∈ a.value, TraitRefInv P Q cm) →
                ∀ cm ∈ (if c then a else ForInStep.yield cms).value, TraitRefInv P Q cm := by
              intro c a ha; cases c
              · exact hcms
              · exact ha
            dsimp only [Id.run, pure, bind, Monad.toBind, Id.instMonad]
            split
            · rename_i bTid parents _ _ _ _
              refine hStepIte1 ?_
              cases parents[cid]? with
              | none => exact hcms
              | some pTrId =>
                refine hStepIte1 ?_
                cases hcand : resolveTraitRef? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } pTrId fuel' with
                | error _ => exact hcms
                | ok candRef =>
                  have hcandInv := ihT _ pTrId candRef (EnvInv.empty P Q) hcand
                  cases candRef <;> try exact hcms
                  rename_i implId iTys iConsts iTrs
                  dsimp only
                  cases findTraitImpl? bundle implId with
                  | error _ => exact hcms
                  | ok timpl =>
                    dsimp only
                    refine hStepIte1 (hStepIte1 (hStepIte1 ?_))
                    dsimp only [ForInStep.value]
                    intro cm hcm
                    rcases List.mem_append.mp hcm with hcm | hcm
                    · exact hcms cm hcm
                    · simp only [List.mem_singleton] at hcm; subst cm; exact hcandInv
            · exact hcms
      · dsimp only [bind, Monad.toBind, Id.instMonad, pure, Id.run] at h2
        cases hdk : wantDk? with
        | some wantDsk =>
          rw [hdk] at h2; dsimp only at h2
          cases hex : List.filter (fun (c : PolyTraitImpl) => c.discSelfKind? == some wantDsk) _ with
          | cons only tl =>
            rw [hex] at h2
            cases tl <;> (dsimp only at h2; injection h2 with h2; subst h2; exact hTrivImpl0 _)
          | nil =>
            rw [hex] at h2; dsimp only at h2
            cases hco : List.filter (fun (c : PolyTraitImpl) => c.discSelfKind?.isNone) _ with
            | nil => rw [hco] at h2; solve_tier2BC h2 T bundle P Q baseTid rTargetTys fuel' targetHints tr hrTys hHints hUnif hPoly_f' ihB hTier2C
            | cons o2 tl2 =>
              rw [hco] at h2
              cases tl2 with
              | nil => dsimp only at h2; injection h2 with h2; subst h2; exact hTrivImpl0 _
              | cons _ _ =>
                dsimp only at h2
                cases hpref : (if (wantDsk == DiscSelfKind.usize && _) = true then (_ : Option PolyTraitImpl) else _) with
                | some pref => rw [hpref] at h2; dsimp only at h2; injection h2 with h2; subst h2; exact hTrivImpl0 _
                | none => rw [hpref] at h2; solve_tier2BC h2 T bundle P Q baseTid rTargetTys fuel' targetHints tr hrTys hHints hUnif hPoly_f' ihB hTier2C
        | none =>
          rw [hdk] at h2; dsimp only at h2
          cases hzc : (forIn (m := Id) bundle.traitImpls ([] : List PolyTraitImpl) _) with
          | nil => rw [hzc] at h2; solve_tier2BC h2 T bundle P Q baseTid rTargetTys fuel' targetHints tr hrTys hHints hUnif hPoly_f' ihB hTier2C
          | cons only tl =>
            rw [hzc] at h2
            cases tl with
            | nil => dsimp only at h2; injection h2 with h2; subst h2; exact hTrivImpl0 _
            | cons hdTl tlTl =>
              dsimp only at h2
              split at h2
              · injection h2 with h2; subst h2; exact hTrivImpl0 _
              · split at h2
                · injection h2 with h2; subst h2; exact hTrivImpl0 _
                · solve_tier2BC h2 T bundle P Q baseTid rTargetTys fuel' targetHints tr hrTys hHints hUnif hPoly_f' ihB hTier2C

local macro "solve_box_alloc"
    hpty:ident T:ident bundle:ident env:ident allocId:ident allowPo:ident fuel':ident
    henv:ident ihP:ident hP_C:ident hbox_finish:ident : tactic => `(tactic| (
  have hptyloc := $hpty
  dsimp only [bind, Except.bind, pure, Except.pure] at hptyloc
  cases ha : resolvePoly? ($T) ($bundle) ($env) ($allocId) ($allowPo) ($fuel') with
  | error err =>
    rw [ha] at hptyloc; dsimp only at hptyloc
    cases hsw : err.startsWith "LayoutOracle missing entry" <;>
      simp [hsw, throw, throwThe, MonadExceptOf.throw] at hptyloc
  | ok rAlloc =>
    rw [ha] at hptyloc; dsimp only [pure, Except.pure] at hptyloc
    have hAlloc := ($hP_C) rAlloc (($ihP) ($env) ($allocId) ($allowPo) rAlloc ($henv) ha)
    replace hptyloc := except_ite_ok_eq (fun _ hc => by simp only [throw, throwThe, MonadExceptOf.throw] at hc; cases hc) hptyloc
    cases hcs : rAlloc.isCycleStub with
    | true =>
      simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hptyloc
      rw [hcs] at hAlloc
      exact ($hbox_finish) true rAlloc.pointee.inhabited _ hAlloc hptyloc
    | false =>
      simp only [hcs, Bool.not_false, ↓reduceIte] at hptyloc
      rw [hcs] at hAlloc
      replace hptyloc := except_ite_ok_eq (fun _ hc => by simp only [throw, throwThe, MonadExceptOf.throw] at hc; cases hc) hptyloc
      exact ($hbox_finish) false rAlloc.pointee.inhabited _ hAlloc hptyloc))

private theorem resolvePoly?_inv_aux (T : Type) [Target T] (bundle : PolyBundle)
    (P : ResolvedTy → Prop)
    (Q : List (Option DynTraitArgKey) → Prop)
    (C : Bool → Prop)
    (M : Bool → Option Bool → Prop)
    (hQ_nil : Q [])
    (hP_Q : ∀ r, P r → Q r.dynAssocTraitArgs)
    (hP_C : ∀ r, P r → C r.isCycleStub)
    (hP_M : ∀ r, P r → M r.pointee.unpin r.rawUnpin? ∧ M r.pointee.unpin r.rawUnsafeUnpin?)
    (hC_false : C false)
    (hC_or : ∀ a b, C a → C b → C (a || b))
    (hC_entry : ∀ e ∈ bundle.oracle.entries, C e.isCycleStub ∧ C e.isCycleScratch)
    (hM_none : ∀ u, M u none)
    (hM_norm : ∀ u x, M u (normRawMarker? u x))
    (hBasic : ∀ ty pointee isPointeeOnly isCycleStub nominalKey rawUnpin? rawUnsafeUnpin?,
      C isCycleStub → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty, pointee, isPointeeOnly, isCycleStub, nominalKey, rawUnpin?, rawUnsafeUnpin? })
    (hDyn : ∀ tn pointee assocCyc dynAssocs dynAssocDestructs rawArgKeys nomKey rawUnpin? rawUnsafeUnpin?,
      C assocCyc → M pointee.unpin rawUnpin? → M pointee.unpin rawUnsafeUnpin? →
      P { ty := .TraitObject tn, pointee, isCycleStub := assocCyc, dynAssocs, dynAssocDestructs,
          dynAssocTraitArgs := normDynAssocArgKeys rawArgKeys,
          nominalKey := nomKey, rawUnpin?, rawUnsafeUnpin? })
    (hUpd : ∀ r ty pointee nominalKey,
      pointee.unpin = r.pointee.unpin →
      P r → P { r with ty, pointee, nominalKey }) :
    ∀ fuel : Nat,
      (∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir targetHints tr,
        (∀ r ∈ rTargetTys, P r) →
        (∀ p ∈ targetHints, ∀ pid henv, p = some (pid, henv) → EnvInv P Q henv) →
        resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? fuel wantDk? isDir targetHints = some tr →
        TraitRefInv P Q tr) ∧
      (∀ env id tr,
        EnvInv P Q env →
        resolveTraitRef? T bundle env id fuel = .ok tr →
        TraitRefInv P Q tr) ∧
      (∀ env id allowPo r,
        EnvInv P Q env →
        resolvePoly? T bundle env id allowPo fuel = .ok r →
        P r) := by
  have hC_tv : ∀ env (pid : PolyTyId), EnvInv P Q env →
      ∀ b, (match bundle.polyTypes[pid]? with
         | some (PolyTyDef.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
         | _ => false) = b → C b := by
    intro env pid henv b hb
    subst b
    cases hpt : bundle.polyTypes[pid]? with
    | none => exact hC_false
    | some d =>
      cases d with
      | TypeVar depth vid =>
        cases depth with
        | succ _ => exact hC_false
        | zero =>
          cases hget : env.tyArgs[vid]? with
          | none => simp only [hget]; exact hC_false
          | some r1 => simp only [hget]; exact hP_C r1 (henv.1 r1 (List.mem_of_getElem? hget))
      | _ => exact hC_false
  intro fuel
  apply Nat.strongRecOn (motive := fun fuel =>
    (∀ baseTid cid? tid rTargetTys mTargetConsts wantPk? wantDk? isDir targetHints tr,
      (∀ r ∈ rTargetTys, P r) →
      (∀ p ∈ targetHints, ∀ pid henv, p = some (pid, henv) → EnvInv P Q henv) →
      resolveBuiltinParentForTys? T bundle baseTid cid? tid rTargetTys mTargetConsts wantPk? fuel wantDk? isDir targetHints = some tr →
      TraitRefInv P Q tr) ∧
    (∀ env id tr,
      EnvInv P Q env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefInv P Q tr) ∧
    (∀ env id allowPo r,
      EnvInv P Q env →
      resolvePoly? T bundle env id allowPo fuel = .ok r →
      P r)) fuel
  clear fuel
  intro fuel ih
  cases fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [resolveBuiltinParentForTys?] at h
    · intro _ _ _ _ h; simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at h
    · intro _ _ _ _ _ h; simp [resolvePoly?, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel' =>
    have ihLe : ∀ m ≤ fuel', ∀ env id allowPo r, EnvInv P Q env → resolvePoly? T bundle env id allowPo m = .ok r → P r :=
      fun m hm => (ih m (Nat.lt_of_le_of_lt hm (Nat.lt_succ_self _))).2.2
    obtain ⟨ihB, ihT, ihP⟩ := ih fuel' (Nat.lt_succ_self _)
    have hNom := resolveNominalTyKey?_inv T bundle P C M hP_M hC_false hM_none hM_norm hBasic hDyn hUpd fuel'
    have hforTys : ∀ env (xs : List PolyTyId) rTys,
        EnvInv P Q env →
        forIn xs ([] : List ResolvedTy) (fun t acc => do
          let r ← resolvePoly? T bundle env t true fuel'
          pure (ForInStep.yield (acc ++ [r]))) = .ok rTys →
        ∀ r ∈ rTys, P r := fun env xs rTys henv hfor =>
      forIn_list_append_all xs (fun t => resolvePoly? T bundle env t true fuel') P
        (fun x _ b hb => ihP env x true b henv hb) [] (fun _ h => by cases h) rTys hfor
    have hforTrs : ∀ env (xs : List TraitRefId) rTrs,
        EnvInv P Q env →
        forIn xs ([] : List ResolvedTraitRef) (fun tr acc => do
          let r ← resolveTraitRef? T bundle env tr fuel'
          pure (ForInStep.yield (acc ++ [r]))) = .ok rTrs →
        ∀ tr ∈ rTrs, TraitRefInv P Q tr := fun env xs rTrs henv hfor =>
      forIn_list_append_all xs (fun tr => resolveTraitRef? T bundle env tr fuel') (TraitRefInv P Q)
        (fun x _ b hb => ihT env x b henv hb) [] (fun _ h => by cases h) rTrs hfor
    have hFilterAssocs : ∀ env (assocTypes : List (Nat × PolyTyId)),
        EnvInv P Q env →
        ∀ p ∈ assocTypes.filterMap (fun x =>
          match resolvePoly? T bundle env x.2 false fuel' with
          | .ok r => some (x.1, r)
          | .error _ =>
            match resolvePoly? T bundle env x.2 true fuel' with
            | .ok r => some (x.1, r)
            | .error _ => none), P p.2 := by
      intro env assocTypes henv p hp
      obtain ⟨⟨aid, pty⟩, _, hfm⟩ := List.mem_filterMap.mp hp
      dsimp only at hfm
      cases hr1 : resolvePoly? T bundle env pty false fuel' with
      | ok r1 =>
        rw [hr1] at hfm; simp only [Option.some.injEq] at hfm; subst hfm
        exact ihP env pty false r1 henv hr1
      | error _ =>
        rw [hr1] at hfm; dsimp only at hfm
        cases hr2 : resolvePoly? T bundle env pty true fuel' with
        | ok r2 =>
          rw [hr2] at hfm; simp only [Option.some.injEq] at hfm; subst hfm
          exact ihP env pty true r2 henv hr2
        | error _ => rw [hr2] at hfm; cases hfm
    refine ⟨?_, ?_, ?_⟩
    · exact resolveBuiltinParentForTys?_step T bundle P Q C M
        hP_M hC_false hM_none hM_norm hBasic hDyn hUpd fuel' ihB ihT ihLe
    · intro env id tr henv h
      unfold resolveTraitRef? at h
      obtain ⟨trDef, _, hdef⟩ := except_bind_ok h
      cases trDef with
      | TraitImpl implId _ tArgs cArgs trArgs =>
        dsimp only at hdef
        obtain ⟨timpl, _, hneg⟩ := except_bind_ok hdef
        split at hneg
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hneg
        · obtain ⟨rTys, h1, hrest1⟩ := except_bind_ok hneg
          obtain ⟨_, _, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨mTrs, h3, hret⟩ := except_bind_ok hrest2
          simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
          simp only [TraitRefInv]
          exact ⟨hforTys env tArgs rTys henv h1, hforTrs env trArgs mTrs henv h3⟩
      | Clause depth cid _ =>
        dsimp only at hdef
        split at hdef
        · simp [throw, throwThe, MonadExceptOf.throw] at hdef
        · cases hget : env.traitArgs[cid]? with
          | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hdef
          | some tr0 =>
            simp only [hget, pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            exact henv.2.1 tr0 (List.mem_of_getElem? hget)
      | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
        dsimp only at hdef
        cases isNoop with
        | true =>
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
          simp [TraitRefInv]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hdef
          have hall1 := hFilterAssocs env assocTypes henv
          cases hps : pointeeSelfTy? with
          | none =>
            rw [hps] at hdef; simp only [Except.ok.injEq] at hdef; subst hdef
            simp only [TraitRefInv]; exact hall1
          | some selfPolyTy =>
            rw [hps] at hdef; dsimp only at hdef
            split at hdef
            · split at hdef
              · split at hdef
                · split at hdef
                  · split at hdef
                    · rename_i rDisc hsc
                      obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsc
                      simp only [Except.ok.injEq] at hdef; subst hdef
                      simp only [TraitRefInv]
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hp
                      · exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
                      · exact hall1 p hp
                    · simp only [Except.ok.injEq] at hdef; subst hdef; simp only [TraitRefInv]; exact hall1
                  · simp only [Except.ok.injEq] at hdef; subst hdef; simp only [TraitRefInv]; exact hall1
                · simp only [Except.ok.injEq] at hdef; subst hdef; simp only [TraitRefInv]; exact hall1
              · cases hmk : resolveMetaKind? T bundle env selfPolyTy fuel' with
                | error _ =>
                  rw [hmk] at hdef; simp only [Except.ok.injEq] at hdef; subst hdef
                  simp only [TraitRefInv]; exact hall1
                | ok mk =>
                  rw [hmk] at hdef; dsimp only at hdef
                  split at hdef
                  · rename_i rMeta hsc
                    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsc
                    simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [TraitRefInv]
                    intro p hp
                    rcases List.mem_cons.mp hp with rfl | hp
                    · exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
                    · exact hall1 p hp
                  · simp only [Except.ok.injEq] at hdef; subst hdef
                    simp only [TraitRefInv]; exact hall1
            · simp only [Except.ok.injEq] at hdef; subst hdef
              simp only [TraitRefInv]; exact hall1
      | SelfId tid =>
        dsimp only at hdef
        let matchSelf : ResolvedTraitRef → Option ResolvedTraitRef
          | tr@(.Dyn dynTid ..) => if dynTid == tid then some tr else none
          | tr@(.Impl implId _ _ _) =>
            match findTraitImpl? bundle implId with
            | .ok timpl => if timpl.traitId == tid then some tr else none
            | .error _ => none
          | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
          | _ => none
        have hmatchSelf : ∀ x tr0, TraitRefInv P Q x → matchSelf x = some tr0 → TraitRefInv P Q tr0 := by
          intro x tr0 hxAll hfx
          cases x with
          | Dyn dynTid _ _ _ _ _ _ _ =>
            dsimp only [matchSelf] at hfx
            split at hfx
            · simp only [Option.some.injEq] at hfx; subst hfx; exact hxAll
            · cases hfx
          | Impl implId _ _ _ =>
            dsimp only [matchSelf] at hfx
            cases htimpl : findTraitImpl? bundle implId with
            | error _ => rw [htimpl] at hfx; cases hfx
            | ok timpl =>
              rw [htimpl] at hfx; dsimp only at hfx
              split at hfx
              · simp only [Option.some.injEq] at hfx; subst hfx; exact hxAll
              · cases hfx
          | Builtin bTid _ _ =>
            dsimp only [matchSelf] at hfx
            split at hfx
            · simp only [Option.some.injEq] at hfx; subst hfx; exact hxAll
            · cases hfx
          | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ => cases hfx
        cases hself : env.selfTraitRef? with
        | some selfTr =>
          rw [hself] at hdef; dsimp only at hdef
          split at hdef
          · rename_i tr0 hms
            simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            exact hmatchSelf selfTr tr0 (henv.2.2 selfTr hself) hms
          · simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            simp [TraitRefInv]
        | none =>
          rw [hself] at hdef; dsimp only at hdef
          split at hdef
          · rename_i tr0 hfs
            simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            obtain ⟨x, hxMem, hfx⟩ := findSome?_mem _ _ _ hfs
            exact hmatchSelf x tr0 (henv.2.1 x hxMem) hfx
          · simp only [pure, Except.pure, Except.ok.injEq] at hdef; subst hdef
            simp [TraitRefInv]
      | Dyn tid tArgs cArgs =>
        dsimp only at hdef
        obtain ⟨rTys, h1, hrest1⟩ := except_bind_ok hdef
        obtain ⟨_, _, hrest2⟩ := except_bind_ok hrest1
        obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
        have hrTys := hforTys env tArgs rTys henv h1
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        simp only [TraitRefInv]
        cases hr0 : rTys[0]? with
        | none => dsimp only; exact ⟨hrTys, hQ_nil⟩
        | some r0 =>
          dsimp only
          have hr0P := hrTys r0 (List.mem_of_getElem? hr0)
          exact ⟨hrTys, hP_Q r0 hr0P⟩
      | ItemClause baseId assocId cid tid extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        dsimp only at hdef
        obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok hdef
        have hbaseAll := ihT env baseId baseTr henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨rExtraTrs, h3, hrest4⟩ := except_bind_ok hrest3
          have hExtraTrAll := hforTrs env extraTrs rExtraTrs henv h3
          split at hrest4
          · split at hrest4
            · rename_i clauseId _
              refine ihT _ clauseId tr ⟨?_, ?_, (fun _ h => by cases h)⟩ hrest4
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.1 y hy
                · exact hforTys env extraTys rExtra henv h1 y hy
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hbaseAll.2 y hy
                · exact hExtraTrAll y hy
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest4
        | Builtin _ _ _ | NoopDestruct | UnknownDestruct =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
        | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
          · split at hrest <;> (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
        | Dyn baseTid _ _ dynAssocs _ dynSuperPath dynArgKeys _ =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          split at hrest
          · split at hrest
            · cases hsp : resolvePoly? T bundle env _ true fuel' with
              | error _ =>
                rw [hsp] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                exact assocDestructInfo_toResolvedTraitRef_inv P Q _
              | ok rSelf =>
                rw [hsp] at hrest; dsimp only at hrest
                have hrSelf := ihP env _ true rSelf henv hsp
                cases hty : rSelf.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                case TraitObject =>
                  subst hrest; simp only [TraitRefInv]
                  exact ⟨fun z hz => by simp at hz; subst hz; exact hrSelf, hQ_nil⟩
                all_goals (subst hrest; exact assocDestructInfo_toResolvedTraitRef_inv P Q _)
            · split at hrest
              · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                exact assocDestructInfo_toResolvedTraitRef_inv P Q _
              · cases hlk : lookupDynAssocKey? dynAssocs dynArgKeys baseTid assocId dynSuperPath _ with
                | none =>
                  rw [hlk] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                | some nk =>
                  rw [hlk] at hrest; dsimp only at hrest
                  cases hrn : resolveNominalTyKey? T bundle nk fuel' true with
                  | none =>
                    rw [hrn] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                  | some r0 =>
                    rw [hrn] at hrest; dsimp only at hrest
                    have hr0 := hNom nk true r0 hrn
                    cases hty : r0.ty <;> simp only [hty, pure, Except.pure, Except.ok.injEq] at hrest
                    case TraitObject =>
                      subst hrest; simp only [TraitRefInv]
                      exact ⟨fun z hz => by simp at hz; subst hz; exact hr0, hQ_nil⟩
                    all_goals (subst hrest; simp [TraitRefInv])
          · split at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
            · split at hrest
              · cases hsp : resolvePoly? T bundle env _ true fuel' with
                | error _ =>
                  rw [hsp] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf := ihP env _ true rSelf henv hsp
                  cases hty : rSelf.ty <;> simp only [hty] at hrest
                  case TraitObject =>
                    obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
                    simp only [TraitRefInv]
                    refine ⟨forIn_list_append_all (traitTypeArgs.drop 1)
                      (fun t => resolvePoly? T bundle env t true fuel') P
                      (fun x _ b hb => ihP env x true b henv hb)
                      [rSelf] (fun z hz => by simp at hz; subst hz; exact hrSelf) supTys hsup,
                      hP_Q rSelf hrSelf⟩
                  all_goals (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
              · cases hlk : lookupDynAssocKey? dynAssocs dynArgKeys baseTid assocId dynSuperPath _ with
                | none =>
                  rw [hlk] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                | some nk =>
                  rw [hlk] at hrest; dsimp only at hrest
                  cases hrn : resolveNominalTyKey? T bundle nk fuel' true with
                  | none =>
                    rw [hrn] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                  | some r0 =>
                    rw [hrn] at hrest; dsimp only at hrest
                    have hr0 := hNom nk true r0 hrn
                    cases hty : r0.ty <;> simp only [hty] at hrest
                    case TraitObject =>
                      obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                      obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                      simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
                      simp only [TraitRefInv]
                      refine ⟨forIn_list_append_all (traitTypeArgs.drop 1)
                        (fun t => resolvePoly? T bundle env t true fuel') P
                        (fun x _ b hb => ihP env x true b henv hb)
                        [r0] (fun z hz => by simp at hz; subst hz; exact hr0) supTys hsup,
                        hP_Q r0 hr0⟩
                    all_goals (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
      | ParentClause baseId cid tid pTypeArgs pConstArgs =>
        dsimp only at hdef
        obtain ⟨baseTr, hbase, hrest⟩ := except_bind_ok hdef
        have hbaseAll := ihT env baseId baseTr henv hbase
        cases baseTr with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          split at hrest1
          · rename_i parentId _
            exact ihT _ parentId tr ⟨hbaseAll.1, hbaseAll.2, (fun _ h => by cases h)⟩ hrest1
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin baseTid assocTypes _ =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          obtain ⟨trDef0, _, hrest00⟩ := except_bind_ok hrest
          rcases (show (∃ pid, resolveTraitRef? T bundle env pid fuel' = .ok tr) ∨ _ from by
            cases trDef0 with
            | BuiltinOrAuto _ _ parents _ _ _ =>
              dsimp only [bind, Except.bind, pure, Except.pure] at hrest00
              cases hp : parents[cid]? with
              | some pid => rw [hp] at hrest00; exact Or.inl ⟨pid, hrest00⟩
              | none => rw [hp] at hrest00; exact Or.inr hrest00
            | _ =>
              dsimp only [bind, Except.bind, pure, Except.pure] at hrest00
              exact Or.inr hrest00) with ⟨parentId, hpar⟩ | hrest0
          · exact ihT env parentId tr henv hpar
          · dsimp only at hrest0
            obtain ⟨⟨rTargetTys0, tysOk0⟩, hforPTys, hrest1⟩ := except_bind_ok hrest0
            have hrTys0 : ∀ r0 ∈ rTargetTys0, P r0 := by
              have hloopPT : ∀ (xs : List PolyTyId) (acc res : List ResolvedTy × Bool),
                  (∀ r0 ∈ acc.1, P r0) →
                  (forIn xs acc (fun pt s =>
                    match resolvePoly? T bundle env pt true fuel' with
                    | .ok rt => pure (ForInStep.yield (s.1 ++ [rt], s.2))
                    | .error _ => pure (ForInStep.yield (s.1, false))) : Except String _) = .ok res →
                  ∀ r0 ∈ res.1, P r0 := by
                intro xs
                induction xs with
                | nil =>
                  intro acc res hacc hfor
                  simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
                  subst res; exact hacc
                | cons pt tl ihXs =>
                  intro acc res hacc hfor
                  simp only [List.forIn_cons, bind, Except.bind] at hfor
                  cases hrp : resolvePoly? T bundle env pt true fuel' with
                  | error _ =>
                    rw [hrp] at hfor; dsimp only [pure, Except.pure] at hfor
                    exact ihXs (acc.1, false) res hacc hfor
                  | ok rt =>
                    rw [hrp] at hfor; dsimp only [pure, Except.pure] at hfor
                    refine ihXs (acc.1 ++ [rt], acc.2) res (fun r0 hr0 => ?_) hfor
                    rcases List.mem_append.mp hr0 with hr0 | hr0
                    · exact hacc r0 hr0
                    · simp only [List.mem_singleton] at hr0; subst r0
                      exact ihP env pt true rt henv hrp
              exact hloopPT pTypeArgs ([], true) (rTargetTys0, tysOk0) (fun _ h0 => by cases h0) hforPTys
            have hThints : ∀ p ∈ pTypeArgs.map (fun pt => some (pt, env)), ∀ pid henv0, p = some (pid, henv0) → EnvInv P Q henv0 := by
              intro p hp pid henv0 hpEq
              obtain ⟨_, _, hpEq'⟩ := List.mem_map.mp hp
              rw [← hpEq'] at hpEq; cases hpEq; exact henv
            obtain ⟨⟨mTargetConsts, constsOk⟩, _, hrest2⟩ := except_bind_ok hrest1
            dsimp only at hrest2
            by_cases hfb : ((!tysOk0 || rTargetTys0.isEmpty) &&
                (((bundle.traits.find? (fun x => x.id == baseTid)).bind (fun x => x.langItem)) == some "PointeeTrait" ||
                 ((bundle.traits.find? (fun x => x.id == baseTid)).bind (fun x => x.langItem)) == some "DiscriminantKind")) = true
            · simp only [hfb, ↓reduceIte] at hrest2
              cases hfa : assocTypes.find? (fun p => p.1 == 0) with
              | some pr =>
                rw [hfa] at hrest2; rcases pr with ⟨_, rAssoc⟩; dsimp only at hrest2
                have hrAssoc : ∀ r0 ∈ [rAssoc], P r0 := by
                  intro r0 hr0; simp only [List.mem_singleton] at hr0; subst r0
                  exact hbaseAll _ (List.mem_of_find?_eq_some hfa)
                by_cases hc : (true && constsOk && ![rAssoc].isEmpty) = true
                · simp only [hc, ↓reduceIte] at hrest2
                  cases hrib : resolveBuiltinParentForTys? T bundle baseTid (some cid) tid [rAssoc] mTargetConsts _ fuel' _ true (pTypeArgs.map fun pt => some (pt, env)) with
                  | some rRes =>
                    rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst rRes
                    exact ihB baseTid (some cid) tid [rAssoc] mTargetConsts _ _ true _ tr hrAssoc hThints hrib
                  | none =>
                    rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst tr
                    simp [TraitRefInv]
                · simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hrest2
                  subst tr; simp [TraitRefInv]
              | none =>
                rw [hfa] at hrest2; dsimp only at hrest2
                by_cases hc : (tysOk0 && constsOk && !rTargetTys0.isEmpty) = true
                · simp only [hc, ↓reduceIte] at hrest2
                  cases hrib : resolveBuiltinParentForTys? T bundle baseTid (some cid) tid rTargetTys0 mTargetConsts _ fuel' _ true (pTypeArgs.map fun pt => some (pt, env)) with
                  | some rRes =>
                    rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst rRes
                    exact ihB baseTid (some cid) tid rTargetTys0 mTargetConsts _ _ true _ tr hrTys0 hThints hrib
                  | none =>
                    rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst tr
                    simp [TraitRefInv]
                · simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hrest2
                  subst tr; simp [TraitRefInv]
            · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hrest2
              by_cases hc : (tysOk0 && constsOk && !rTargetTys0.isEmpty) = true
              · simp only [hc, ↓reduceIte] at hrest2
                cases hrib : resolveBuiltinParentForTys? T bundle baseTid (some cid) tid rTargetTys0 mTargetConsts _ fuel' _ true (pTypeArgs.map fun pt => some (pt, env)) with
                | some rRes =>
                  rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst rRes
                  exact ihB baseTid (some cid) tid rTargetTys0 mTargetConsts _ _ true _ tr hrTys0 hThints hrib
                | none =>
                  rw [hrib] at hrest2; simp only [Except.ok.injEq] at hrest2; subst tr
                  simp [TraitRefInv]
              · simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hrest2
                subst tr; simp [TraitRefInv]
        | UnsupportedDynAssocBound _ =>
          dsimp only at hrest
          split at hrest
          · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
          · split at hrest <;> (simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv])
        | NoopDestruct | UnknownDestruct =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
        | Dyn baseTid dynTys _ _ _ _ _ _ =>
          dsimp only at hrest
          simp only [TraitRefInv] at hbaseAll
          split at hrest
          · cases hst : pTypeArgs[0]? with
            | none =>
              rw [hst] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
              simp only [TraitRefInv]; exact hbaseAll
            | some sp =>
              rw [hst] at hrest; dsimp only at hrest
              cases hsp : resolvePoly? T bundle env sp true fuel' with
              | error _ =>
                rw [hsp] at hrest; dsimp only at hrest
                split at hrest
                · rcases ite_ok_mem hrest with rfl | rfl
                  · simp only [TraitRefInv]; exact hbaseAll
                  · simp [TraitRefInv]
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                  exact assocDestructInfo_toResolvedTraitRef_inv P Q _
              | ok rSelf =>
                rw [hsp] at hrest; dsimp only at hrest
                have hrSelf := ihP env sp true rSelf henv hsp
                split at hrest
                · rcases ite_ok_mem hrest with rfl | rfl
                  · simp only [TraitRefInv]
                    refine ⟨fun x hx => ?_, hbaseAll.2⟩
                    simp only [List.mem_singleton] at hx; subst hx
                    cases hhd : dynTys[0]? with
                    | none => exact hrSelf
                    | some d0 => exact hbaseAll.1 d0 (List.mem_of_getElem? hhd)
                  · simp only [TraitRefInv]
                    exact ⟨fun z hz => by simp at hz; subst hz; exact hrSelf, hQ_nil⟩
                · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                  exact assocDestructInfo_toResolvedTraitRef_inv P Q _
          · split at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
            · cases hst : pTypeArgs[0]? with
              | none =>
                rw [hst] at hrest; simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                simp only [TraitRefInv]; exact hbaseAll
              | some sp =>
                rw [hst] at hrest; dsimp only at hrest
                cases hsp : resolvePoly? T bundle env sp true fuel' with
                | error _ =>
                  rw [hsp] at hrest; dsimp only at hrest
                  split at hrest
                  · rcases ite_ok_mem hrest with rfl | rfl
                    · simp only [TraitRefInv]; exact hbaseAll
                    · simp [TraitRefInv]
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
                | ok rSelf =>
                  rw [hsp] at hrest; dsimp only at hrest
                  have hrSelf := ihP env sp true rSelf henv hsp
                  split at hrest
                  · obtain ⟨supTys, hsup, hrest2⟩ := except_bind_ok hrest
                    obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
                    have hsupAll : ∀ x ∈ supTys, P x := by
                      refine forIn_list_append_all (pTypeArgs.drop 1)
                        (fun t => resolvePoly? T bundle env t true fuel') P
                        (fun x _ b hb => ihP env x true b henv hb) _ (fun z hz => ?_) supTys hsup
                      simp only [List.mem_singleton] at hz; subst hz
                      have hite : ∀ (b : Bool) (x y : ResolvedTy), P x → P y → P (if b = true then x else y) :=
                        fun b x y hx hy => by cases b <;> assumption
                      refine hite _ _ _ ?_ hrSelf
                      cases hhd : dynTys[0]? with
                      | none => exact hrSelf
                      | some d0 => exact hbaseAll.1 d0 (List.mem_of_getElem? hhd)
                    rcases ite_ok_mem hret with rfl | rfl
                    · simp only [TraitRefInv]; exact ⟨hsupAll, hbaseAll.2⟩
                    · simp only [TraitRefInv]; exact ⟨hsupAll, hP_Q rSelf hrSelf⟩
                  · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest; simp [TraitRefInv]
      | Unsupported _ =>
        dsimp only at hdef; simp [throw, throwThe, MonadExceptOf.throw] at hdef
    · intro env id allowPo r henv h
      unfold resolvePoly? at h
      obtain ⟨pty, _, hpty⟩ := except_bind_ok h
      cases pty with
      | Int it ps =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Int it) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | Bool =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T .Bool true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | Char =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T IntType.charType true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | RawByte =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T rawByteTy true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | Str =>
        dsimp only at hpty
        cases hlay : (Ty.Slice (.Int u8IntTy)).layout? T with
        | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hpty
        | some lay =>
          simp only [hlay, pure, Except.pure, Except.ok.injEq] at hpty; subst hpty
          exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | Never =>
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T neverTy false hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | FnDef callee? =>
        dsimp only at hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T unitTy true hsr
        cases callee? with
        | none =>
          simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hrest; subst hrest
          exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
        | some _ =>
          obtain ⟨_, _, hret⟩ := except_bind_ok hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
          exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | FnPtr abi inputs output? boundRegions =>
        dsimp only at hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr .FnPtr) true hsr
        obtain ⟨_, _, hrest2⟩ := except_bind_ok hrest
        cases output? with
        | none =>
          simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hrest2; subst hrest2
          exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
        | some _ =>
          obtain ⟨_, _, hret⟩ := except_bind_ok hrest2
          simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
          exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | VTablePtr tid =>
        dsimp only at hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.VTablePtr ⟨mkName tid⟩)) true hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false false _ none none hC_false (hM_none _) (hM_none _)
      | Ref mutbl pointee =>
        dsimp only at hpty
        obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h1
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Ref mutbl rPt.pointee)) rPt.pointee.inhabited hsr
        simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
        exact hBasic _ _ false _ _ none none (hP_C rPt (ihP env pointee true rPt henv hrPt)) (hM_none _) (hM_none _)
      | RawPtr mutbl pointee =>
        dsimp only at hpty
        obtain ⟨mk, _, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h1
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Raw mk)) true hsr
        obtain ⟨_, _, hret⟩ := except_bind_ok hrest
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        exact hBasic _ _ false _ _ none none (hC_tv env pointee henv _ rfl) (hM_none _) (hM_none _)
      | PtrMetadata pointee =>
        dsimp only at hpty
        obtain ⟨mk, _, h1⟩ := except_bind_ok hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok h1
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T _ true hsr
        obtain ⟨_, _, hret⟩ := except_bind_ok hrest
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        exact hBasic _ _ false _ _ none none (hC_tv env pointee henv _ rfl) (hM_none _) (hM_none _)
      | DynMetadata pointee =>
        dsimp only at hpty
        obtain ⟨r0, hsr, hrest⟩ := except_bind_ok hpty
        obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hsr
        obtain ⟨_, _, hret⟩ := except_bind_ok hrest
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        exact hBasic _ _ false _ _ none none (hC_tv env pointee henv _ rfl) (hM_none _) (hM_none _)
      | Box pointee alloc? =>
        dsimp only [bind, Except.bind] at hpty
        have hbox_finish : ∀ (allocCyc allocInhab : Bool) (allocKey? : Option NominalTyKey),
            C allocCyc →
            (do
              let rPt ← resolvePoly? T bundle env pointee true fuel'
              let r0 ← (do
                let some layout := (Ty.Ptr (.Box rPt.pointee)).layout? T
                  | throw s!"cannot compute layout for {repr (Ty.Ptr (.Box rPt.pointee))}"
                return ({ ty := .Ptr (.Box rPt.pointee), pointee := { layout := layout, inhabited := rPt.pointee.inhabited && allocInhab, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy))
              return { r0 with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }) = .ok r →
            P r := by
          intro allocCyc allocInhab allocKey? hcyc hrest
          obtain ⟨rPt, hrPt, h1⟩ := except_bind_ok hrest
          obtain ⟨r0, hsr, hrest2⟩ := except_bind_ok h1
          obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Box rPt.pointee)) (rPt.pointee.inhabited && allocInhab) hsr
          simp only [pure, Except.pure, Except.ok.injEq] at hrest2; subst hrest2
          exact hBasic _ _ false _ _ none none
            (hC_or _ _ hcyc (hP_C rPt (ihP env pointee true rPt henv hrPt)))
            (hM_none _) (hM_none _)
        cases alloc? with
        | none => exact hbox_finish false true none hC_false hpty
        | some allocId =>
          dsimp only at hpty
          split at hpty
          · split at hpty
            · replace hpty := except_ite_ok_eq (fun _ hc => by simp only [throw, throwThe, MonadExceptOf.throw] at hc; cases hc) hpty
              solve_box_alloc hpty T bundle env allocId allowPo fuel' henv ihP hP_C hbox_finish
            · solve_box_alloc hpty T bundle env allocId allowPo fuel' henv ihP hP_C hbox_finish
          · solve_box_alloc hpty T bundle env allocId allowPo fuel' henv ihP hP_C hbox_finish
      | Array elem count =>
        dsimp only [bind, Except.bind] at hpty
        obtain ⟨mCount, _, hrest1⟩ := except_bind_ok hpty
        split at hrest1
        · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        · obtain ⟨rElem, hrElem, hrest2⟩ := except_bind_ok hrest1
          have hrElem' := ihP env elem (allowPo || mCount == 0) rElem henv hrElem
          have hElem := hP_C rElem hrElem'
          have hElemM := hP_M rElem hrElem'
          cases hlay : (Ty.Array rElem.ty mCount).layout? T with
          | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest2
          | some lay =>
            rw [hlay] at hrest2
            cases lay with
            | Slice _ _ | TraitObject _ | Tuple _ _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest2
            | Sized arrSz arrAl =>
              dsimp only at hrest2
              split at hrest2
              · simp [throw, throwThe, MonadExceptOf.throw] at hrest2
              · cases hl2 : rElem.pointee.layout with
                | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hl2, throw, throwThe, MonadExceptOf.throw] at hrest2
                | Sized _ _ =>
                  rw [hl2] at hrest2; dsimp only at hrest2
                  cases huc : rElem.pointee.unsafe_cells with
                  | Slice _ | TraitObject | Tuple _ _ => simp [huc, throw, throwThe, MonadExceptOf.throw] at hrest2
                  | Sized _ =>
                    rw [huc] at hrest2; simp only [pure, Except.pure, Except.ok.injEq] at hrest2; subst hrest2
                    exact hBasic _ _ _ _ _ _ _ hElem hElemM.1 hElemM.2
      | Slice elem =>
        dsimp only at hpty
        obtain ⟨rElem, hrElem, hrest1⟩ := except_bind_ok hpty
        have hrElem' := ihP env elem allowPo rElem henv hrElem
        have hElem := hP_C rElem hrElem'
        have hElemM := hP_M rElem hrElem'
        cases hlay : (Ty.Slice rElem.ty).layout? T with
        | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hrest1
        | some lay =>
          rw [hlay] at hrest1; dsimp only at hrest1
          cases huc : rElem.pointee.unsafe_cells with
          | Slice _ | TraitObject | Tuple _ _ => simp [huc, throw, throwThe, MonadExceptOf.throw] at hrest1
          | Sized _ =>
            rw [huc] at hrest1; simp only [pure, Except.pure, Except.ok.injEq] at hrest1; subst hrest1
            exact hBasic _ _ _ _ _ _ _ hElem hElemM.1 hElemM.2
      | Pattern base patOpt =>
        dsimp only at hpty
        obtain ⟨rBase, hrBase, hrest⟩ := except_bind_ok hpty
        have hBase := ihP env base allowPo rBase henv hrBase
        cases patOpt with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
          exact hUpd rBase rBase.ty rBase.pointee _ rfl hBase
        | some pat =>
          dsimp only at hrest
          cases hwf : isWellFormedPatternedPrim T (applyPrimPattern rBase.ty pat) with
          | false => simp [hwf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
          | true =>
            simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              pure, Except.pure, Except.ok.injEq] at hrest
            subst hrest
            exact hUpd rBase _ _ _ rfl hBase
      | TypeVar depth vid =>
        dsimp only [bind, Except.bind] at hpty
        split at hpty
        · simp [throw, throwThe, MonadExceptOf.throw] at hpty
        · cases hget : env.tyArgs[vid]? with
          | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hpty
          | some r0 =>
            rw [hget] at hpty; dsimp only at hpty
            split at hpty
            · simp [throw, throwThe, MonadExceptOf.throw] at hpty
            · simp only [pure, Except.pure, Except.ok.injEq] at hpty; subst hpty
              exact henv.1 r0 (List.mem_of_getElem? hget)
      | DynTrait tid polyAssocs isFreeze isUnpin assocTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds =>
        dsimp only at hpty
        obtain ⟨⟨dynAssocs, dynAssocDestructs⟩, _, hret⟩ := except_bind_ok hpty
        simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
        exact hDyn ⟨mkName tid⟩ _ false dynAssocs dynAssocDestructs _ _
          (normRawMarker? isUnpin (some (rawUnpin || isUnpin)))
          (normRawMarker? isUnpin (some (rawUnsafeUnpin || isUnpin)))
          hC_false (hM_norm _ _) (hM_norm _ _)
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        dsimp only [bind, Except.bind] at hpty
        obtain ⟨resolvedRef, htr, hrest⟩ := except_bind_ok hpty
        have htrAll := ihT env trId resolvedRef henv htr
        cases resolvedRef with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest
          simp only [TraitRefInv] at htrAll
          obtain ⟨timpl, _, hrest1⟩ := except_bind_ok hrest
          split at hrest1
          · obtain ⟨rExtra, h1, hrest2⟩ := except_bind_ok hrest1
            obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
            obtain ⟨rExtraTrs, h3, hrec⟩ := except_bind_ok hrest3
            refine ihP _ _ allowPo r ⟨?_, ?_, (fun _ h0 => by cases h0)⟩ hrec
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact htrAll.1 y hy
              · exact hforTys env extraTys rExtra henv h1 y hy
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact htrAll.2 y hy
              · exact hforTrs env extraTrs rExtraTrs henv h3 y hy
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
        | Builtin _ assocTypes _ =>
          dsimp only at hrest
          simp only [TraitRefInv] at htrAll
          cases hf : assocTypes.find? (fun p => p.1 == assocId) with
          | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hrest
          | some p =>
            rw [hf] at hrest; dsimp only at hrest
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
              exact htrAll p (List.mem_of_find?_eq_some hf)
        | Dyn tid dynTys _ assocTypes _ superPath assocTraitArgs nonSelfArgKey? =>
          dsimp only at hrest
          simp only [TraitRefInv] at htrAll
          cases hlk : lookupDynAssocKey? _ _ tid assocId superPath nonSelfArgKey? with
          | none => rw [hlk] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some valKey =>
            rw [hlk] at hrest; dsimp only at hrest
            cases hrn : resolveNominalTyKey? T bundle valKey fuel' true with
            | none => rw [hrn] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
            | some r0 =>
              rw [hrn] at hrest; dsimp only at hrest
              split at hrest
              · simp [throw, throwThe, MonadExceptOf.throw] at hrest
              · simp only [pure, Except.pure, Except.ok.injEq] at hrest; subst hrest
                exact hNom valKey true r0 hrn
        | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
          simp [throw, throwThe, MonadExceptOf.throw] at hrest
      | Adt declId tArgs cArgs trArgs =>
        dsimp only at hpty
        obtain ⟨adt, _, hrest1⟩ := except_bind_ok hpty
        cases hk : adt.kind with
        | Alias inner =>
          rw [hk] at hrest1; dsimp only at hrest1
          obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨_, _, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨rTraits, hforTr, hrec⟩ := except_bind_ok hrest3
          have hrTysAll : ∀ x ∈ rTys, P x := by
            refine list_forIn_except_inv (tArgs.zipIdx) [] rTys _ (fun acc => ∀ x ∈ acc, P x)
              (fun _ h0 => by cases h0) ?_ hforT
            rintro ⟨t, idx⟩ _ acc hacc step hstep
            obtain ⟨r0, hr0, hret⟩ := except_bind_ok hstep
            simp only [pure, Except.pure, Except.ok.injEq] at hret; subst hret
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hacc x hx
            · simp only [List.mem_singleton] at hx; rw [hx]
              exact ihP env t _ r0 henv hr0
          exact ihP _ inner allowPo r ⟨hrTysAll,
            mapM_except_all trArgs (fun tr => resolveTraitRef? T bundle env tr fuel') (TraitRefInv P Q)
              (fun tr _ b hb => ihT env tr b henv hb) rTraits hforTr,
            fun _ h0 => by cases h0⟩ hrec
        | _ =>
          rw [hk] at hrest1; dsimp only at hrest1
          split at hrest1
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest1
          · obtain ⟨typeArgKeys, _, hrest2⟩ := except_bind_ok hrest1
            obtain ⟨mConsts, _, hrest3⟩ := except_bind_ok hrest2
            obtain ⟨traitArgKeys, _, hrest4⟩ := except_bind_ok hrest3
            cases hlook : bundle.oracle.lookup? declId typeArgKeys mConsts traitArgKeys with
            | some entry =>
              rw [hlook] at hrest4; dsimp only at hrest4
              have hmem := oracle_lookup?_mem hlook
              have hce := hC_entry entry hmem
              split at hrest4
              · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest4
              · cases hpi : entry.pointeeInfo with
                | none => rw [hpi] at hrest4; simp [throw, throwThe, MonadExceptOf.throw] at hrest4
                | some pi =>
                  rw [hpi] at hrest4
                  simp only [pure, Except.pure, Except.ok.injEq] at hrest4; subst hrest4
                  exact hBasic _ _ _ _ _ _ _ (hC_or _ _ hce.1 hce.2) (hM_norm _ _) (hM_norm _ _)
            | none =>
              rw [hlook] at hrest4; dsimp only at hrest4
              exfalso
              split at hrest4
              · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest4
              · obtain ⟨_, _, hrest5⟩ := except_bind_ok hrest4
                split at hrest5
                · obtain ⟨_, _, hrest6⟩ := except_bind_ok hrest5
                  obtain ⟨_, _, hrest7⟩ := except_bind_ok hrest6
                  obtain ⟨_, _, hrest8⟩ := except_bind_ok hrest7
                  cases hrest8
                · cases hrest5
      | Unsupported _ =>
        dsimp only at hpty; simp [throw, throwThe, MonadExceptOf.throw] at hpty

end ParametricPreservation

/-! ## Section 5: Cycle-Stub Freedom Preservation -/

section CycleStubFreedom

private theorem traitRefInv_true_iff (P : ResolvedTy → Prop) :
    ∀ tr : ResolvedTraitRef, TraitRefInv P (fun _ => True) tr ↔ TraitRefAllTy P tr
  | .Impl _ _ _ _ => by
    simp only [TraitRefInv, TraitRefAllTy]
    exact ⟨fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_true_iff P x).mp (htr x hx)⟩,
           fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_true_iff P x).mpr (htr x hx)⟩⟩
  | .Builtin _ _ _ => by simp only [TraitRefInv, TraitRefAllTy]
  | .Dyn _ _ _ _ _ _ _ _ => by simp only [TraitRefInv, TraitRefAllTy, and_true]
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => by
    simp only [TraitRefInv, TraitRefAllTy]

private theorem envInv_true_of_noCycleStubs {env : MonoEnv} (h : EnvNoCycleStubs env) :
    EnvInv (fun r => r.isCycleStub = false) (fun _ => True) env :=
  ⟨h.1, fun tr htr => (traitRefInv_true_iff _ tr).mpr (h.2.1 tr htr),
        fun tr htr => (traitRefInv_true_iff _ tr).mpr (h.2.2 tr htr)⟩

theorem EnvNoCycleStubs.empty : EnvNoCycleStubs { tyArgs := [], constArgs := [], traitArgs := [] } :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem resolvePoly?_noCycleStubs_aux (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (fuel : Nat) :
    (∀ env id tr,
      EnvNoCycleStubs env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefInv (fun r => r.isCycleStub = false) (fun _ => True) tr) ∧
    (∀ env id allowPo r,
      EnvNoCycleStubs env →
      resolvePoly? T bundle env id allowPo fuel = .ok r →
      r.isCycleStub = false) := by
  have h := resolvePoly?_inv_aux T bundle (fun r => r.isCycleStub = false) (fun _ => True)
    (fun b => b = false) (fun _ _ => True)
    trivial (fun _ _ => trivial) (fun _ hr => hr) (fun _ _ => ⟨trivial, trivial⟩) rfl
    (fun a b ha hb => by simp [ha, hb]) hOracle (fun _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ _ _ _ hcs _ _ => hcs)
    (fun _ _ _ _ _ _ _ _ _ hcyc _ _ => hcyc)
    (fun _ _ _ _ _ hr => hr) fuel
  exact ⟨fun env id tr hEnv => h.2.1 env id tr (envInv_true_of_noCycleStubs hEnv),
         fun env id allowPo r hEnv => h.2.2 env id allowPo r (envInv_true_of_noCycleStubs hEnv)⟩

theorem resolvePoly?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (id : PolyTyId) (allowPo : Bool) (fuel : Nat) (r : ResolvedTy)
    (h : resolvePoly? T bundle env id allowPo fuel = .ok r) :
    r.isCycleStub = false :=
  (resolvePoly?_noCycleStubs_aux T bundle hOracle fuel).2 env id allowPo r hEnv h

theorem resolveTraitRef?_noCycleStubs (T : Type) [Target T] (bundle : PolyBundle)
    (hOracle : OracleNoCycleStubs bundle) (env : MonoEnv) (hEnv : EnvNoCycleStubs env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef)
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    TraitRefAllTy (fun r => r.isCycleStub = false) tr :=
  (traitRefInv_true_iff _ tr).mp <|
    (resolvePoly?_noCycleStubs_aux T bundle hOracle fuel).1 env id tr hEnv h

end CycleStubFreedom

/-! ## Section 6: Canonical `dyn`-Key Normalization and Propositional `BEq` Equality -/

section DynKeyNormAndBeqEq

private theorem normDynAssocArgKeys_idem (xs : List (Option DynTraitArgKey)) :
    normDynAssocArgKeys (normDynAssocArgKeys xs) = normDynAssocArgKeys xs := by
  unfold normDynAssocArgKeys
  cases h : xs.all Option.isNone <;> simp [h]

private theorem normRawMarker?_ne_some (u : Bool) (x : Option Bool) :
    normRawMarker? u x ≠ some u := by
  cases x with
  | none => intro h; cases h
  | some b => cases u <;> cases b <;> simp [normRawMarker?]

private theorem optBool_eq_of_getD_eq_ne_some {u : Bool} {a b : Option Bool}
    (ha : a ≠ some u) (hb : b ≠ some u) (h : a.getD u = b.getD u) : a = b := by
  cases u <;> cases a <;> cases b <;> simp_all

private theorem traitRefInv_dynKeysNorm_iff :
    ∀ tr : ResolvedTraitRef,
      TraitRefInv ResolvedTyDynKeysNorm (fun ak => normDynAssocArgKeys ak = ak) tr ↔
      TraitRefDynKeysNorm tr
  | .Impl _ _ _ _ => by
    simp only [TraitRefInv, TraitRefDynKeysNorm]
    exact ⟨fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_dynKeysNorm_iff x).mp (htr x hx)⟩,
           fun ⟨ht, htr⟩ => ⟨ht, fun x hx => (traitRefInv_dynKeysNorm_iff x).mpr (htr x hx)⟩⟩
  | .Builtin _ _ _ => by simp only [TraitRefInv, TraitRefDynKeysNorm]
  | .Dyn _ _ _ _ _ _ _ _ => by simp only [TraitRefInv, TraitRefDynKeysNorm]
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => by
    simp only [TraitRefInv, TraitRefDynKeysNorm]

private theorem envInv_dynKeysNorm_of {env : MonoEnv} (h : EnvDynKeysNorm env) :
    EnvInv ResolvedTyDynKeysNorm (fun ak => normDynAssocArgKeys ak = ak) env :=
  ⟨h.1, fun tr htr => (traitRefInv_dynKeysNorm_iff tr).mpr (h.2.1 tr htr),
        fun tr htr => (traitRefInv_dynKeysNorm_iff tr).mpr (h.2.2 tr htr)⟩

theorem EnvDynKeysNorm.empty : EnvDynKeysNorm { tyArgs := [], constArgs := [], traitArgs := [] } :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem resolvePoly?_dynKeysNorm_aux (T : Type) [Target T] (bundle : PolyBundle)
    (fuel : Nat) :
    (∀ env id tr,
      EnvDynKeysNorm env →
      resolveTraitRef? T bundle env id fuel = .ok tr →
      TraitRefDynKeysNorm tr) ∧
    (∀ env id allowPo r,
      EnvDynKeysNorm env →
      resolvePoly? T bundle env id allowPo fuel = .ok r →
      ResolvedTyDynKeysNorm r) := by
  have h := resolvePoly?_inv_aux T bundle ResolvedTyDynKeysNorm
    (fun ak => normDynAssocArgKeys ak = ak)
    (fun _ => True) (fun u x => x ≠ some u)
    rfl (fun _ hr => hr.1) (fun _ _ => trivial)
    (fun _ hr => ⟨hr.2.1, hr.2.2⟩) trivial (fun _ _ _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ h => by cases h) normRawMarker?_ne_some
    (fun _ _ _ _ _ _ _ _ hru hruu => ⟨rfl, hru, hruu⟩)
    (fun _ _ _ _ _ rawAk _ _ _ _ hru hruu => ⟨normDynAssocArgKeys_idem rawAk, hru, hruu⟩)
    (fun r _ _ _ hunpin hr => ⟨hr.1, hunpin ▸ hr.2.1, hunpin ▸ hr.2.2⟩) fuel
  exact ⟨fun env id tr hEnv htr =>
           (traitRefInv_dynKeysNorm_iff tr).mp (h.2.1 env id tr (envInv_dynKeysNorm_of hEnv) htr),
         fun env id allowPo r hEnv hr =>
           h.2.2 env id allowPo r (envInv_dynKeysNorm_of hEnv) hr⟩

theorem resolvePoly?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (id : PolyTyId) (allowPo : Bool) (fuel : Nat) (r : ResolvedTy)
    (h : resolvePoly? T bundle env id allowPo fuel = .ok r) :
    ResolvedTyDynKeysNorm r :=
  (resolvePoly?_dynKeysNorm_aux T bundle fuel).2 env id allowPo r hEnv h

theorem resolveTraitRef?_dynKeysNorm (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (hEnv : EnvDynKeysNorm env)
    (id : TraitRefId) (fuel : Nat) (tr : ResolvedTraitRef)
    (h : resolveTraitRef? T bundle env id fuel = .ok tr) :
    TraitRefDynKeysNorm tr :=
  (resolvePoly?_dynKeysNorm_aux T bundle fuel).1 env id tr hEnv h

theorem resolvedTy_eq_of_beqExact_noCycleStubs_norm {a b : ResolvedTy}
    (hca : a.isCycleStub = false) (hcb : b.isCycleStub = false)
    (hna : ResolvedTyDynKeysNorm a) (hnb : ResolvedTyDynKeysNorm b)
    (h : a.beqExact b = true) : a = b := by
  cases a with | mk t1 p1 po1 cs1 da1 dd1 ak1 nk1 ru1 ruu1 =>
  cases b with | mk t2 p2 po2 cs2 da2 dd2 ak2 nk2 ru2 ruu2 =>
  dsimp only at hca hcb; subst hca; subst hcb
  change (t1 == t2 && p1 == p2 && po1 == po2 && da1 == da2 && dd1 == dd2 &&
    (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) && nk1 == nk2 &&
    ru1.getD p1.unpin == ru2.getD p2.unpin &&
    ruu1.getD p1.unpin == ruu2.getD p2.unpin) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hak⟩, rfl⟩, hru⟩, hruu⟩
  dsimp only [ResolvedTyDynKeysNorm] at hna hnb
  rw [hna.1, hnb.1] at hak
  have hruEq := optBool_eq_of_getD_eq_ne_some hna.2.1 hnb.2.1 hru
  have hruuEq := optBool_eq_of_getD_eq_ne_some hna.2.2 hnb.2.2 hruu
  rw [hak, hruEq, hruuEq]

private theorem resolvedTyList_eq_of_beqExact_norm :
    ∀ {xs ys : List ResolvedTy},
      (∀ r ∈ xs, r.isCycleStub = false) → (∀ r ∈ ys, r.isCycleStub = false) →
      (∀ r ∈ xs, ResolvedTyDynKeysNorm r) → (∀ r ∈ ys, ResolvedTyDynKeysNorm r) →
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 ys [] []) = true →
      xs = ys
  | [], [], _, _, _, _, _ => rfl
  | x :: xs, y :: ys, hcx, hcy, hnx, hny, h => by
    change (true && (x.beqExact y && _)) && decide True && true = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at h
    rw [resolvedTy_eq_of_beqExact_noCycleStubs_norm
          (hcx x (List.Mem.head _)) (hcy y (List.Mem.head _))
          (hnx x (List.Mem.head _)) (hny y (List.Mem.head _)) h.1,
        resolvedTyList_eq_of_beqExact_norm
          (fun r hr => hcx r (List.Mem.tail _ hr)) (fun r hr => hcy r (List.Mem.tail _ hr))
          (fun r hr => hnx r (List.Mem.tail _ hr)) (fun r hr => hny r (List.Mem.tail _ hr))
          (by change (true && _) && decide True && true = true; simp [h.2])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change (true && false) && decide True && true = true at h; cases h

private theorem assocList_eq_of_beqExact_norm :
    ∀ {xs ys : List (Nat × ResolvedTy)},
      (∀ p ∈ xs, p.2.isCycleStub = false) → (∀ p ∈ ys, p.2.isCycleStub = false) →
      (∀ p ∈ xs, ResolvedTyDynKeysNorm p.2) → (∀ p ∈ ys, ResolvedTyDynKeysNorm p.2) →
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 ys false) = true →
      xs = ys
  | [], [], _, _, _, _, _ => rfl
  | (k1, v1) :: xs, (k2, v2) :: ys, hcx, hcy, hnx, hny, h => by
    change (true && (k1 == k2 && v1.beqExact v2 && _)) && decide True = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, hv⟩, hr⟩
    have hvEq : v1 = v2 := resolvedTy_eq_of_beqExact_noCycleStubs_norm
      (hcx _ (List.Mem.head _)) (hcy _ (List.Mem.head _))
      (hnx _ (List.Mem.head _)) (hny _ (List.Mem.head _)) hv
    rw [hvEq, assocList_eq_of_beqExact_norm
          (fun p hp => hcx p (List.Mem.tail _ hp)) (fun p hp => hcy p (List.Mem.tail _ hp))
          (fun p hp => hnx p (List.Mem.tail _ hp)) (fun p hp => hny p (List.Mem.tail _ hp))
          (by change (true && _) && decide True = true; simp [hr])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change (true && false) && decide True = true at h; cases h

mutual
  theorem resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm :
      ∀ {a b : ResolvedTraitRef},
        TraitRefAllTy (fun r => r.isCycleStub = false) a →
        TraitRefAllTy (fun r => r.isCycleStub = false) b →
        TraitRefDynKeysNorm a → TraitRefDynKeysNorm b →
        ResolvedTraitRef.beqExact a b = true → a = b
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, hca, hcb, hna, hnb, h => by
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at hca hcb hna hnb
      change (i1 == i2 && _) && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, hts⟩, rfl⟩, htrs⟩
      rw [resolvedTyList_eq_of_beqExact_norm hca.1 hcb.1 hna.1 hnb.1
            (by change (true && _) && decide True && true = true; simp [hts]),
          resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm hca.2 hcb.2 hna.2 hnb.2 htrs]
    | .NoopDestruct, .NoopDestruct, _, _, _, _, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, _, _, _, _, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, _, _, _, _, h => by
      simp only [ResolvedTraitRef.beqExact, beq_iff_eq] at h; rw [h]
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, hca, hcb, hna, hnb, h => by
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at hca hcb hna hnb
      change (tid1 == tid2 && _ && cc1 == cc2) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, has⟩, rfl⟩
      rw [assocList_eq_of_beqExact_norm hca hcb hna hnb
            (by change (true && _) && decide True = true; simp [has])]
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 nsk1,
      .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 nsk2, hca, hcb, hna, hnb, h => by
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at hca hcb hna hnb
      change (tid1 == tid2 && _ && cs1 == cs2 && as1 == as2 && ad1 == ad2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) && nsk1 == nsk2) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, hts⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hak⟩, rfl⟩
      rw [hna.2, hnb.2] at hak
      rw [hak, resolvedTyList_eq_of_beqExact_norm hca hcb hna.1 hnb.1
            (by change (true && _) && decide True && true = true; simp [hts])]
    | .Impl .., .NoopDestruct, _, _, _, _, h | .Impl .., .UnknownDestruct, _, _, _, _, h
    | .Impl .., .UnsupportedDynAssocBound _, _, _, _, _, h | .Impl .., .Builtin .., _, _, _, _, h | .Impl .., .Dyn .., _, _, _, _, h
    | .NoopDestruct, .Impl .., _, _, _, _, h | .NoopDestruct, .UnknownDestruct, _, _, _, _, h
    | .NoopDestruct, .UnsupportedDynAssocBound _, _, _, _, _, h | .NoopDestruct, .Builtin .., _, _, _, _, h | .NoopDestruct, .Dyn .., _, _, _, _, h
    | .UnknownDestruct, .Impl .., _, _, _, _, h | .UnknownDestruct, .NoopDestruct, _, _, _, _, h
    | .UnknownDestruct, .UnsupportedDynAssocBound _, _, _, _, _, h | .UnknownDestruct, .Builtin .., _, _, _, _, h | .UnknownDestruct, .Dyn .., _, _, _, _, h
    | .UnsupportedDynAssocBound _, .Impl .., _, _, _, _, h | .UnsupportedDynAssocBound _, .NoopDestruct, _, _, _, _, h
    | .UnsupportedDynAssocBound _, .UnknownDestruct, _, _, _, _, h | .UnsupportedDynAssocBound _, .Builtin .., _, _, _, _, h | .UnsupportedDynAssocBound _, .Dyn .., _, _, _, _, h
    | .Builtin .., .Impl .., _, _, _, _, h | .Builtin .., .NoopDestruct, _, _, _, _, h
    | .Builtin .., .UnknownDestruct, _, _, _, _, h | .Builtin .., .UnsupportedDynAssocBound _, _, _, _, _, h | .Builtin .., .Dyn .., _, _, _, _, h
    | .Dyn .., .Impl .., _, _, _, _, h | .Dyn .., .NoopDestruct, _, _, _, _, h
    | .Dyn .., .UnknownDestruct, _, _, _, _, h | .Dyn .., .UnsupportedDynAssocBound _, _, _, _, _, h | .Dyn .., .Builtin .., _, _, _, _, h =>
      by cases h

  theorem resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm :
      ∀ {xs ys : List ResolvedTraitRef},
        (∀ tr ∈ xs, TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
        (∀ tr ∈ ys, TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
        (∀ tr ∈ xs, TraitRefDynKeysNorm tr) →
        (∀ tr ∈ ys, TraitRefDynKeysNorm tr) →
        ResolvedTraitRef.beqListExact xs ys = true → xs = ys
    | [], [], _, _, _, _, _ => rfl
    | x :: xs, y :: ys, hcx, hcy, hnx, hny, h => by
      simp only [ResolvedTraitRef.beqListExact, Bool.and_eq_true] at h
      rw [resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm
            (hcx x (List.Mem.head _)) (hcy y (List.Mem.head _))
            (hnx x (List.Mem.head _)) (hny y (List.Mem.head _)) h.1,
          resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm
            (fun tr ht => hcx tr (List.Mem.tail _ ht)) (fun tr ht => hcy tr (List.Mem.tail _ ht))
            (fun tr ht => hnx tr (List.Mem.tail _ ht)) (fun tr ht => hny tr (List.Mem.tail _ ht)) h.2]
    | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by cases h
end

private theorem monoEnv_tyArgs_eq_of_beq_norm :
    ∀ {ts1 ts2 : List ResolvedTy},
      (∀ r ∈ ts1, r.isCycleStub = false) → (∀ r ∈ ts2, r.isCycleStub = false) →
      (∀ r ∈ ts1, ResolvedTyDynKeysNorm r) → (∀ r ∈ ts2, ResolvedTyDynKeysNorm r) →
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts2, constArgs := [], traitArgs := [] }) = true →
      ts1 = ts2
  | [], [], _, _, _, _, _ => rfl
  | t1 :: ts1, t2 :: ts2, hc1, hc2, hn1, hn2, h => by
    change (((t1.beqExact t2 && _) && decide True) && true) && true = true at h
    simp only [Bool.and_true, decide_true, Bool.and_eq_true] at h
    rw [resolvedTy_eq_of_beqExact_noCycleStubs_norm
          (hc1 t1 (List.Mem.head _)) (hc2 t2 (List.Mem.head _))
          (hn1 t1 (List.Mem.head _)) (hn2 t2 (List.Mem.head _)) h.1,
        monoEnv_tyArgs_eq_of_beq_norm
          (fun r hr => hc1 r (List.Mem.tail _ hr)) (fun r hr => hc2 r (List.Mem.tail _ hr))
          (fun r hr => hn1 r (List.Mem.tail _ hr)) (fun r hr => hn2 r (List.Mem.tail _ hr))
          (by change ((_ && decide True) && true) && true = true; simp [h.2])]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    change ((false && decide True) && true) && true = true at h; cases h

private theorem monoEnv_selfTraitRef_eq_of_beq_norm :
    ∀ {s1 s2 : Option ResolvedTraitRef},
      (∀ tr, s1 = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
      (∀ tr, s2 = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr) →
      (∀ tr, s1 = some tr → TraitRefDynKeysNorm tr) →
      (∀ tr, s2 = some tr → TraitRefDynKeysNorm tr) →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 }) = true →
      s1 = s2
  | none, none, _, _, _, _, _ => rfl
  | some a, some b, hca, hcb, hna, hnb, h => by
    change (((true && decide True) && true) && a.beqExact b) = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true] at h
    exact congrArg some (resolvedTraitRef_eq_of_beqExact_noCycleStubs_norm
      (hca a rfl) (hcb b rfl) (hna a rfl) (hnb b rfl) h)
  | none, some _, _, _, _, _, h | some _, none, _, _, _, _, h => by
    change (((true && decide True) && true) && false) = true at h; cases h

theorem monoEnv_eq_of_beq_noCycleStubs_norm {env1 env2 : MonoEnv}
    (hEnv1 : EnvNoCycleStubs env1) (hEnv2 : EnvNoCycleStubs env2)
    (hNorm1 : EnvDynKeysNorm env1) (hNorm2 : EnvDynKeysNorm env2)
    (hbeq : (env1 == env2) = true) : env1 = env2 := by
  cases env1 with | mk ts1 cs1 trs1 self1 =>
  cases env2 with | mk ts2 cs2 trs2 self2 =>
  change (((_ && (cs1 == cs2)) && ResolvedTraitRef.beqListExact trs1 trs2) && _) = true at hbeq
  simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
  rcases hbeq with ⟨⟨⟨hts, rfl⟩, htrs⟩, hself⟩
  dsimp only [EnvNoCycleStubs, EnvDynKeysNorm] at hEnv1 hEnv2 hNorm1 hNorm2
  have htsEq : ts1 = ts2 :=
    monoEnv_tyArgs_eq_of_beq_norm hEnv1.1 hEnv2.1 hNorm1.1 hNorm2.1
      (by change ((_ && decide True) && true) && true = true; simp [hts])
  have htrsEq : trs1 = trs2 :=
    resolvedTraitRefList_eq_of_beqExact_noCycleStubs_norm
      hEnv1.2.1 hEnv2.2.1 hNorm1.2.1 hNorm2.2.1 htrs
  subst htsEq; subst htrsEq
  have hselfEq : self1 = self2 :=
    monoEnv_selfTraitRef_eq_of_beq_norm hEnv1.2.2 hEnv2.2.2 hNorm1.2.2 hNorm2.2.2
      (by change (((true && decide True) && true) && _) = true; simp [hself])
  rw [hselfEq]

theorem resolvePolyTy?_eq_of_beq_noCycleStubs_norm (T : Type) [Target T] (bundle : PolyBundle)
    {env1 env2 : MonoEnv}
    (hEnv1 : EnvNoCycleStubs env1) (hEnv2 : EnvNoCycleStubs env2)
    (hNorm1 : EnvDynKeysNorm env1) (hNorm2 : EnvDynKeysNorm env2)
    (hbeq : (env1 == env2) = true) (id : PolyTyId) {ty1 ty2 : Ty}
    (h1 : resolvePolyTy? T bundle env1 id = .ok ty1)
    (h2 : resolvePolyTy? T bundle env2 id = .ok ty2) :
    ty1 = ty2 := by
  rw [monoEnv_eq_of_beq_noCycleStubs_norm hEnv1 hEnv2 hNorm1 hNorm2 hbeq] at h1
  rw [h1] at h2
  exact Except.ok.inj h2

end DynKeyNormAndBeqEq

end LLBC.Poly
