/-
  Phase-2 Pure Crate/Lowering Instantiation of `CharonRvalStaticWf` (`Aeneas.IrisWP.EvalRvalSoundInstPure`,
  Milestone `M58` Part 2 / Instantiation Bridge).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundInstPure`
  Discharges the pure compatibility, lowering/typing/layout, and vacuous fields of
  `CharonRvalStaticWf sc ctx` from:
  - `hwf  : CharonFunStaticWf sc ctx`
  - `hbase : CharonEvalStaticWf sc ctx`
  - `hcompat : CrateBundleCompat krate sc.opaqueAdts ctx.ptrSize pc.bundle`

  Contents:
  - Computable `checkCrateBundleCompat` (`Bool`), `CrateBundleCompat` (`Prop`),
    `crateBundleCompat_of_check`, computable `checkOverflowTuplesCompat` (`Bool`),
    `WithOverflowTupleCompat` (`Prop`), `withOverflowTupleCompat_of_check`.
  - Pure `SymTy.substRegion` / `eqUpToRegions` inversions.
  - Pure `CharonRvalStaticWf` fields: `#2` (`evalOperandRange_scalar_ty`), `#3` (`rvalWellTyped_of_lowers`),
    `#4` (`rvalAggregateLayoutWf_of_lowers`), `#10` (`orderingTransmute_ok_p2`, vacuous),
    `#13..#15` (`aggregateTransmuteStruct_*`, vacuous), `#26` (`unsizeArray_lowers_inv`),
    `#31` & `#33` (`discriminant*_nonEnum_p2`, vacuous).
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundCore
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceStep

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks UnsizingMetadata isNonNullTypeDecl isDynMetadataTypeDecl
  isBoxTypeDecl isNonNullRef isDynMetadataRef isDynMetadataTy isLoweredBoxTy needsRawPtrWrap
  isLeafPtrTy derefPointeeTy? operandTy unwrapPatternTy llbcTyEq)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CrateBundleCompat`, Pure `SymTy` Inversions, & Pure `CharonRvalStaticWf` Fields -/

section PureCrateCompatAndFields

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

private def compatAll2Bool {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => p x y && compatAll2Bool p xs ys
  | _, _ => false

private theorem compatAll2Bool_spec {α β : Type} (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      compatAll2Bool p xs ys = true →
      xs.length = ys.length ∧
      ∀ (k : Nat) (a : α) (b : β), xs[k]? = some a → ys[k]? = some b → p a b = true
  | [], [], _ => ⟨rfl, fun _ _ _ h _ => by simp at h⟩
  | [], _ :: _, h => by simp [compatAll2Bool] at h
  | _ :: _, [], h => by simp [compatAll2Bool] at h
  | x :: xs, y :: ys, h => by
    simp only [compatAll2Bool, Bool.and_eq_true] at h
    have ih := compatAll2Bool_spec p xs ys h.2
    refine ⟨by simp [ih.1], fun k a b ha hb => ?_⟩
    cases k with
    | zero => simp at ha hb; subst ha hb; exact h.1
    | succ k' => exact ih.2 k' a b ha hb

/-- Computable per-`TypeDecl` compatibility check between `krate` and `bundle`.
    Permits pruned ADTs (`findAdt? = .error _`), enforcing exact structural alignment
    on every ADT retained in `bundle`. -/
def checkTypeDeclCompat (krate : MiniRust.LLBC.Crate) (opaqueAdts : List TypeDeclId)
    (ptrSize : Nat) (bundle : PolyBundle) (td : MiniRust.LLBC.TypeDecl) : Bool :=
  let isBoxDecl := td.isBox && td.generics.numTypes > 0
  let isNnDecl := (isNonNullTypeDecl td || isDynMetadataTypeDecl td) && td.generics.numTypes > 0
  if isBoxDecl then
    match findAdt? bundle td.id with
    | .ok adt => adt.isBox
    | .error _ => true
  else if isNnDecl then
    true
  else
    match td.kind with
    | .Struct fs =>
      match findAdt? bundle td.id with
      | .error _ => true
      | .ok adt =>
        !adt.isBox && adt.isUnsafeCell == td.isUnsafeCell &&
        adt.isUnsafePinned == td.isUnsafePinned &&
        match adt.kind with
        | .Struct fieldIds =>
          fieldIds.length == fs.length &&
          (if td.isUnsafeCell || td.isUnsafePinned then true
           else compatAll2Bool (fun f fid => checkTyLowers krate ptrSize bundle f.ty fid) fs fieldIds)
        | _ => false
    | .Enum vs =>
      match findAdt? bundle td.id with
      | .error _ => true
      | .ok adt =>
        !adt.isBox && !adt.isUnsafeCell && !adt.isUnsafePinned &&
        match adt.kind with
        | .Enum pvs =>
          pvs.length == vs.length &&
          compatAll2Bool (fun vd pv =>
            pv.2.1 == vd.discriminant.value &&
            pv.2.2.length == vd.fields.length &&
            compatAll2Bool (fun f fid => checkTyLowers krate ptrSize bundle f.ty fid) vd.fields pv.2.2)
            vs pvs
        | _ => false
    | .Alias inner =>
      if opaqueAdts.contains td.id then true
      else
        match findAdt? bundle td.id with
        | .error _ => true
        | .ok adt =>
          !adt.isBox &&
          match adt.kind with
          | .Alias innerId => checkTyLowers krate ptrSize bundle inner innerId
          | _ => false
    | .Union _ | .Opaque | .Error _ => true

/-- Computable crate-wide `Crate ↔ PolyBundle` structural compatibility check (`by decide`). -/
def checkCrateBundleCompat (krate : MiniRust.LLBC.Crate) (opaqueAdts : List TypeDeclId)
    (ptrSize : Nat) (bundle : PolyBundle) : Bool :=
  (List.range krate.typeDecls.size).all fun i =>
    match krate.typeDecls[i]? with
    | some (some td) => td.id == i && checkTypeDeclCompat krate opaqueAdts ptrSize bundle td
    | _ => true

/-- Prop-level crate-bundle structural compatibility certificate produced by
    `crateBundleCompat_of_check`. -/
structure CrateBundleCompat (krate : MiniRust.LLBC.Crate) (opaqueAdts : List TypeDeclId)
    (ptrSize : Nat) (bundle : PolyBundle) : Prop where
  typeDecl_id_eq :
    ∀ (i : Nat) (td : MiniRust.LLBC.TypeDecl),
      krate.typeDecls[i]? = some (some td) → td.id = i
  boxDecl_compat :
    ∀ (td : MiniRust.LLBC.TypeDecl) (adt : PolyAdtDecl),
      _root_.MiniRust.LLBC.getTypeDecl? krate td.id = some td →
      td.isBox = true → 0 < td.generics.numTypes →
      findAdt? bundle td.id = .ok adt →
      adt.isBox = true
  struct_compat :
    ∀ (td : MiniRust.LLBC.TypeDecl) (fs : List MiniRust.LLBC.FieldDecl) (adt : PolyAdtDecl),
      _root_.MiniRust.LLBC.getTypeDecl? krate td.id = some td →
      (td.isBox && decide (0 < td.generics.numTypes)) = false →
      ((isNonNullTypeDecl td || isDynMetadataTypeDecl td) && decide (0 < td.generics.numTypes)) = false →
      td.kind = .Struct fs →
      findAdt? bundle td.id = .ok adt →
      adt.isBox = false ∧ adt.isUnsafeCell = td.isUnsafeCell ∧
      adt.isUnsafePinned = td.isUnsafePinned ∧
      ∃ fieldIds : List PolyTyId,
        adt.kind = .Struct fieldIds ∧ fieldIds.length = fs.length ∧
        ((td.isUnsafeCell || td.isUnsafePinned) = false →
          ∀ (k : Nat) (f : MiniRust.LLBC.FieldDecl) (fid : PolyTyId),
            fs[k]? = some f → fieldIds[k]? = some fid →
            TyLowers krate ptrSize bundle f.ty fid)
  enum_compat :
    ∀ (td : MiniRust.LLBC.TypeDecl) (vs : List MiniRust.LLBC.VariantDecl) (adt : PolyAdtDecl),
      _root_.MiniRust.LLBC.getTypeDecl? krate td.id = some td →
      (td.isBox && decide (0 < td.generics.numTypes)) = false →
      ((isNonNullTypeDecl td || isDynMetadataTypeDecl td) && decide (0 < td.generics.numTypes)) = false →
      td.kind = .Enum vs →
      findAdt? bundle td.id = .ok adt →
      adt.isBox = false ∧ adt.isUnsafeCell = false ∧ adt.isUnsafePinned = false ∧
      ∃ pvs : List (String × Int × List PolyTyId),
        adt.kind = .Enum pvs ∧ pvs.length = vs.length ∧
        ∀ (k : Nat) (vd : MiniRust.LLBC.VariantDecl) (pv : String × Int × List PolyTyId),
          vs[k]? = some vd → pvs[k]? = some pv →
          pv.2.1 = vd.discriminant.value ∧ pv.2.2.length = vd.fields.length ∧
          ∀ (j : Nat) (f : MiniRust.LLBC.FieldDecl) (fid : PolyTyId),
            vd.fields[j]? = some f → pv.2.2[j]? = some fid →
            TyLowers krate ptrSize bundle f.ty fid
  alias_compat :
    ∀ (td : MiniRust.LLBC.TypeDecl) (inner : MiniRust.LLBC.Ty) (adt : PolyAdtDecl),
      _root_.MiniRust.LLBC.getTypeDecl? krate td.id = some td →
      (td.isBox && decide (0 < td.generics.numTypes)) = false →
      ((isNonNullTypeDecl td || isDynMetadataTypeDecl td) && decide (0 < td.generics.numTypes)) = false →
      opaqueAdts.contains td.id = false →
      td.kind = .Alias inner →
      findAdt? bundle td.id = .ok adt →
      adt.isBox = false ∧
      ∃ innerId : PolyTyId, adt.kind = .Alias innerId ∧ TyLowers krate ptrSize bundle inner innerId

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_getTypeDecl?_some_lt {krate : MiniRust.LLBC.Crate} {id : TypeDeclId}
    {td : MiniRust.LLBC.TypeDecl} (h : _root_.MiniRust.LLBC.getTypeDecl? krate id = some td) :
    id < krate.typeDecls.size ∧ krate.typeDecls[id]? = some (some td) := by
  unfold _root_.MiniRust.LLBC.getTypeDecl? at h
  cases hk : krate.typeDecls[id]? with
  | none => simp [hk] at h
  | some opt =>
    cases opt with
    | none => simp [hk] at h
    | some td' =>
      simp only [hk, Option.join_some, Option.some.injEq] at h
      subst h
      have hlt : id < krate.typeDecls.size := by
        by_cases hlt' : id < krate.typeDecls.size
        · exact hlt'
        · exfalso; rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt')] at hk; cases hk
      exact ⟨hlt, by simp⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem crateBundleCompat_of_check {krate : MiniRust.LLBC.Crate} {opaqueAdts : List TypeDeclId}
    {ptrSize : Nat} {bundle : PolyBundle}
    (h : checkCrateBundleCompat krate opaqueAdts ptrSize bundle = true) :
    CrateBundleCompat krate opaqueAdts ptrSize bundle := by
  have hall : ∀ i, i < krate.typeDecls.size →
      match krate.typeDecls[i]? with
      | some (some td) => td.id = i ∧ checkTypeDeclCompat krate opaqueAdts ptrSize bundle td = true
      | _ => True := by
    intro i hi
    have hmem := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
    cases hget : krate.typeDecls[i]? with
    | none => trivial
    | some opt =>
      cases opt with
      | none => trivial
      | some td =>
        simp only [hget, Bool.and_eq_true, beq_iff_eq] at hmem
        exact hmem
  have htd : ∀ {td : MiniRust.LLBC.TypeDecl},
      _root_.MiniRust.LLBC.getTypeDecl? krate td.id = some td →
      checkTypeDeclCompat krate opaqueAdts ptrSize bundle td = true := by
    intro td hget
    obtain ⟨hlt, hk⟩ := ers_getTypeDecl?_some_lt hget
    have hcell := hall td.id hlt
    rw [hk] at hcell
    exact hcell.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i td hk
    have hlt : i < krate.typeDecls.size := by
      by_cases hlt' : i < krate.typeDecls.size
      · exact hlt'
      · exfalso; rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt')] at hk; cases hk
    have hcell := hall i hlt
    rw [hk] at hcell; exact hcell.1
  · intro td adt hget hbox hpos hadt
    have hc := htd hget
    have hisBox : (td.isBox && decide (0 < td.generics.numTypes)) = true := by simp [hbox, hpos]
    dsimp only [checkTypeDeclCompat] at hc
    simp only [hisBox, ↓reduceIte, hadt] at hc
    exact hc
  · intro td fs adt hget hnb hnnn hkind hadt
    have hc := htd hget
    dsimp only [checkTypeDeclCompat] at hc
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnnn, hkind, hadt] at hc
    cases hkind_adt : adt.kind <;> simp only [hkind_adt, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hc <;> try exact False.elim (Bool.false_ne_true hc.2)
    · rename_i fieldIds
      refine ⟨hc.1.1.1, hc.1.1.2, hc.1.2, fieldIds, rfl, hc.2.1, fun hno k f fid hf hfid => ?_⟩
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hc
      exact (compatAll2Bool_spec _ fs fieldIds hc.2.2).2 k f fid hf hfid
  · intro td vs adt hget hnb hnnn hkind hadt
    have hc := htd hget
    dsimp only [checkTypeDeclCompat] at hc
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnnn, hkind, hadt] at hc
    cases hkind_adt : adt.kind <;> simp only [hkind_adt, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hc <;> try exact False.elim (Bool.false_ne_true hc.2)
    · rename_i pvs
      refine ⟨hc.1.1.1, hc.1.1.2, hc.1.2, pvs, rfl, hc.2.1, fun k vd pv hvd hpv => ?_⟩
      have hrow := (compatAll2Bool_spec _ vs pvs hc.2.2).2 k vd pv hvd hpv
      simp only [Bool.and_eq_true, beq_iff_eq] at hrow
      exact ⟨hrow.1.1, hrow.1.2, fun j f fid hf hfid =>
        (compatAll2Bool_spec _ vd.fields pv.2.2 hrow.2).2 j f fid hf hfid⟩
  · intro td inner adt hget hnb hnnn hopq hkind hadt
    have hc := htd hget
    dsimp only [checkTypeDeclCompat] at hc
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnnn, hkind, hopq,
      hadt] at hc
    cases hkind_adt : adt.kind <;> simp only [hkind_adt, Bool.and_eq_true, Bool.not_eq_true'] at hc <;>
      try exact False.elim (Bool.false_ne_true hc.2)
    · rename_i innerId
      exact ⟨hc.1, innerId, rfl, hc.2⟩

/-- Recognizes standard 64-bit pointer MiniRust integer types (`u8..u128`, `usize`, `i8..i128`, `isize`). -/
def isStdIntType (ptrBytes : Nat) (it : _root_.MiniRust.IntType) : Bool :=
  [ IntegerTy.Unsigned .U8, IntegerTy.Unsigned .U16, IntegerTy.Unsigned .U32,
    IntegerTy.Unsigned .U64, IntegerTy.Unsigned .U128, IntegerTy.Unsigned .Usize,
    IntegerTy.Signed .I8, IntegerTy.Signed .I16, IntegerTy.Signed .I32,
    IntegerTy.Signed .I64, IntegerTy.Signed .I128, IntegerTy.Signed .Isize ].any
    (fun ity => decide (_root_.Aeneas.Std.IntegerTy.toMiniTy ptrBytes ity = it))

/-- Checks that any non-packed `(Int int_ty, Bool)` tuple layout in `bundle.oracle` matches
    `IntType.withOverflow T int_ty` (exact layout alignment for `checkedBinaryOut_repack_p2`). -/
def checkOverflowTuplesCompat (T : Type) [Target T] (bundle : PolyBundle) : Bool :=
  bundle.oracle.entries.all fun e =>
    match e.monoTy with
    | .Tuple [(off0, .Int int_ty), (off1, .Bool)] head none =>
      if NonPackedTy T e.monoTy && isStdIntType (Target.ptrSize T).bytesNat int_ty then
        match int_ty.align? T with
        | some wtAl =>
          match Size.fromBytes wtAl.bytes with
          | some alBytes =>
            decide (off0 = Size.ZERO ∧ off1 = int_ty.size ∧ head = ⟨int_ty.size + alBytes, wtAl, none⟩)
          | none => false
        | none => false
      else true
    | _ => true

def WithOverflowTupleCompat (T : Type) [Target T] (bundle : PolyBundle) : Prop :=
  ∀ e ∈ bundle.oracle.entries,
    ∀ off0 off1 (int_ty : _root_.MiniRust.IntType) head,
      e.monoTy = .Tuple [(off0, .Int int_ty), (off1, .Bool)] head none →
      NonPackedTy T e.monoTy = true →
      isStdIntType (Target.ptrSize T).bytesNat int_ty = true →
      ∀ tupTy : Ty, int_ty.withOverflow T = .ret tupTy → e.monoTy = tupTy

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem withOverflowTupleCompat_of_check {T : Type} [Target T] {bundle : PolyBundle}
    (h : checkOverflowTuplesCompat T bundle = true) :
    WithOverflowTupleCompat T bundle := by
  intro e he off0 off1 int_ty head hty hnp hstd tupTy hwith
  have hmem := (List.all_eq_true.mp h) e he
  rw [hty] at hmem
  dsimp only at hmem
  have hflag : (NonPackedTy T (.Tuple [(off0, .Int int_ty), (off1, .Bool)] head none) &&
      isStdIntType (Target.ptrSize T).bytesNat int_ty) = true := by
    rw [← hty]; simp [hnp, hstd]
  simp only [hflag, ↓reduceIte] at hmem
  unfold IntType.withOverflow at hwith
  cases hal? : int_ty.align? T with
  | none =>
    unfold IntType.align at hwith
    simp [hal?, liftM, monadLift, MonadLift.monadLift, Option.unwrapM, Specr.ITree.bind, Specr.ITree.trigger] at hwith
  | some wtAl =>
    rw [hal?] at hmem
    dsimp only at hmem
    cases hsb? : Size.fromBytes wtAl.bytes with
    | none => simp [hsb?] at hmem
    | some alBytes =>
      rw [hsb?] at hmem
      simp only [decide_eq_true_eq] at hmem
      obtain ⟨rfl, rfl, rfl⟩ := hmem
      have hal_ret : int_ty.align T = .ret wtAl := IntType.align_eq_ret_of_align? hal?
      have hwith' : _root_.MiniRust.Ty.Tuple [(Size.ZERO, .Int int_ty), (int_ty.size, .Bool)]
          ⟨int_ty.size + alBytes, wtAl, none⟩ none = tupTy := by
        simpa [hal_ret, hsb?, Option.unwrapM, Specr.ITree.bind, Pure.pure, Specr.ITree.pure] using hwith
      rw [hty, hwith']

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem substRegion_eq_scalar {f : RegionVar → RegionVar} {t : SymTy} {s : ScalarTy}
    (h : t.substRegion f = .scalar s) : t = .scalar s := by
  cases t <;> simp [SymTy.substRegion] at h
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem substRegion_eq_ref {f : RegionVar → RegionVar} {t : SymTy}
    {ρ : RegionVar} {inner : SymTy} {rk : RefKind}
    (h : t.substRegion f = .ref ρ inner rk) :
    ∃ ρ₀ inner₀, t = .ref ρ₀ inner₀ rk ∧ f ρ₀ = ρ ∧ inner₀.substRegion f = inner := by
  cases t <;> simp [SymTy.substRegion] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact ⟨_, _, rfl, rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem substRegion_eq_array {f : RegionVar → RegionVar} {t : SymTy}
    {elem : SymTy} {len : Nat}
    (h : t.substRegion f = .array elem len) :
    ∃ elem₀, t = .array elem₀ len ∧ elem₀.substRegion f = elem := by
  cases t <;> simp [SymTy.substRegion] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨_, rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem substRegion_eq_tuple {f : RegionVar → RegionVar} {t : SymTy} {ts : List SymTy}
    (h : t.substRegion f = .tuple ts) :
    ∃ ts₀, t = .tuple ts₀ ∧ ts₀.map (·.substRegion f) = ts := by
  cases t <;> simp [SymTy.substRegion] at h
  rename_i ts₀
  exact ⟨ts₀, rfl, by rw [← h]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem substRegion_eq_adt {f : RegionVar → RegionVar} {t : SymTy}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    (h : t.substRegion f = .adt id rs ts cs trs) :
    ∃ rs₀ ts₀ trs₀, t = .adt id rs₀ ts₀ cs trs₀ ∧
      rs₀.map f = rs ∧ ts₀.map (·.substRegion f) = ts := by
  cases t <;> simp [SymTy.substRegion] at h
  rcases h with ⟨rfl, rfl, hts, rfl, _⟩
  exact ⟨_, _, _, rfl, rfl, by rw [← hts]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem scalarTy_eq_of_beq {a b : ScalarTy} (h : (a == b) = true) : a = b := by
  cases a with
  | Bool => cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)
  | Char => cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)
  | Integer ia =>
    cases b with
    | Integer ib =>
      cases ia with
      | Unsigned ua =>
        cases ib with
        | Unsigned ub =>
          cases ua <;> cases ub <;> first | rfl | exact False.elim (Bool.false_ne_true h)
        | Signed _ => exact False.elim (Bool.false_ne_true h)
      | Signed sa =>
        cases ib with
        | Signed sb =>
          cases sa <;> cases sb <;> first | rfl | exact False.elim (Bool.false_ne_true h)
        | Unsigned _ => exact False.elim (Bool.false_ne_true h)
    | _ => exact False.elim (Bool.false_ne_true h)
  | Float fa =>
    cases b with
    | Float fb =>
      have hstr : (fa == fb) = true := h
      obtain rfl : fa = fb := eq_of_beq hstr
      rfl
    | _ => exact False.elim (Bool.false_ne_true h)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem refKind_eq_of_beq {a b : RefKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_scalar_right {s : ScalarTy} {τ : SymTy}
    (h : (SymTy.scalar s).eqUpToRegions τ = true) : τ = .scalar s := by
  cases τ <;> rw [SymTy.eqUpToRegions.eq_def] at h <;> try cases h
  rename_i s'
  have heq : s = s' := scalarTy_eq_of_beq h
  subst heq; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_ref_right {ρ : RegionVar} {inner : SymTy} {rk : RefKind} {τ : SymTy}
    (h : (SymTy.ref ρ inner rk).eqUpToRegions τ = true) :
    ∃ ρ' inner', τ = .ref ρ' inner' rk ∧ inner.eqUpToRegions inner' = true := by
  cases τ <;> rw [SymTy.eqUpToRegions.eq_def] at h <;> try cases h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hrk, hi⟩ := h
  obtain rfl := refKind_eq_of_beq hrk
  exact ⟨_, _, rfl, hi⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_array_right {elem : SymTy} {len : Nat} {τ : SymTy}
    (h : (SymTy.array elem len).eqUpToRegions τ = true) :
    ∃ elem', τ = .array elem' len ∧ elem.eqUpToRegions elem' = true := by
  cases τ <;> rw [SymTy.eqUpToRegions.eq_def] at h <;> try cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨he, rfl⟩
  exact ⟨_, rfl, he⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_tuple_right {ts : List SymTy} {τ : SymTy}
    (h : (SymTy.tuple ts).eqUpToRegions τ = true) :
    ∃ ts', τ = .tuple ts' ∧ ts.length = ts'.length ∧
      ∀ k a b, ts[k]? = some a → ts'[k]? = some b → a.eqUpToRegions b = true := by
  cases τ <;> rw [SymTy.eqUpToRegions.eq_def] at h <;> try cases h
  rename_i ts'
  suffices aux : ∀ (as bs : List SymTy),
      SymTy.eqUpToRegionsList as bs = true →
      as.length = bs.length ∧
      ∀ k a b, as[k]? = some a → bs[k]? = some b → a.eqUpToRegions b = true from
    ⟨ts', rfl, aux ts ts' h⟩
  intro as; induction as with
  | nil =>
    intro bs hb; cases bs <;> simp [SymTy.eqUpToRegionsList] at hb
    exact ⟨rfl, fun _ _ _ ha _ => by simp at ha⟩
  | cons a₀ as' ih =>
    intro bs hb; cases bs <;> simp [SymTy.eqUpToRegionsList] at hb
    rename_i b₀ bs'
    obtain ⟨hl, hm⟩ := ih bs' hb.2
    refine ⟨by simp [hl], fun k a b ha hb' => ?_⟩
    cases k with
    | zero => simp at ha hb'; subst ha hb'; exact hb.1
    | succ k' => exact hm k' a b ha hb'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem llbcTyEq_scalar_eq {ty : MiniRust.LLBC.Ty} {s : ScalarTy}
    (h : llbcTyEq ty (.Scalar s) = true) : ty = .Scalar s := by
  cases ty with
  | Scalar s' =>
    have heq : s' = s := scalarTy_eq_of_beq h
    subst heq; rfl
  | _ => simp [llbcTyEq] at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem regTy_erase_eq_scalar {ty : MiniRust.LLBC.Reg.Ty} {s : ScalarTy}
    (h : ty.erase = .Scalar s) : ty = .Scalar s := by
  cases ty <;> simp [MiniRust.LLBC.Reg.Ty.erase, MiniRust.LLBC.Reg.eraseTy] at h
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem checkScalarTyMatchesSym_eq_scalar {aliasFuel : Nat} {ty : MiniRust.LLBC.Reg.Ty} {s : ScalarTy}
    (hchk : checkScalarTyMatchesSym krate aliasFuel ty = true)
    (hdest : RvalDestTyMatches krate aliasFuel ty (.scalar s)) :
    ty = .Scalar s := by
  rcases hdest with ⟨τ_dest, hmap, heq⟩
  obtain rfl := symTy_eqUpToRegions_scalar_right heq
  simp only [Option.map_eq_some_iff] at hmap
  rcases hmap with ⟨τ₀, hof, hsub⟩
  obtain rfl := substRegion_eq_scalar hsub
  unfold checkScalarTyMatchesSym at hchk
  rw [hof] at hchk
  exact regTy_erase_eq_scalar (llbcTyEq_scalar_eq hchk)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem symTy_ofLLBCTy_scalar_place {aliasFuel : Nat} {pl : MiniRust.LLBC.Reg.Place} {s : ScalarTy}
    (hpl : placeSymTy? krate aliasFuel pl = some (.scalar s)) :
    SymTy.ofLLBCTy? krate aliasFuel pl.ty 0 = some (.scalar s) := by
  unfold placeSymTy? at hpl
  simp only [Option.map_eq_some_iff] at hpl
  rcases hpl with ⟨τ₀, hof, hsub⟩
  obtain rfl := substRegion_eq_scalar hsub
  exact hof

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_evalOperandRange_scalar_ty
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hbase : CharonEvalStaticWf sc ctx)
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand}
    {v : SymVal} {s : ScalarTy} {mOp : PolyValueExpr}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s))}
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op v (.scalar s) Ω₁ it_op)
    (hopWf : checkOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (_hmOp : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp) :
    unwrapPatternTy (operandTy op.erase) = .Scalar s := by
  let _ := hbase
  rcases hop with ⟨n, hn⟩
  cases hn with
  | copy _ _ _ _ _ htyPl _ _ _ _ _ _ =>
    rcases htyPl with ⟨ty_pl, hpl, heq⟩
    obtain rfl := symTy_eqUpToRegions_scalar_right heq
    have hof := symTy_ofLLBCTy_scalar_place hpl
    simp only [checkOperandAstWf, checkPlaceAstWf, Bool.and_eq_true] at hopWf
    have hsm := hopWf.1.1
    unfold checkScalarTyMatchesSym at hsm
    rw [hof] at hsm
    have hsc := llbcTyEq_scalar_eq hsm
    dsimp only [MiniRust.LLBC.Reg.Operand.erase, operandTy]; rw [hsc]; rfl
  | copyStatic _ _ _ _ _ htyPl _ _ _ =>
    rcases htyPl with ⟨ty_pl, hpl, heq⟩
    obtain rfl := symTy_eqUpToRegions_scalar_right heq
    have hof := symTy_ofLLBCTy_scalar_place hpl
    simp only [checkOperandAstWf, checkPlaceAstWf, Bool.and_eq_true] at hopWf
    have hsm := hopWf.1.1
    unfold checkScalarTyMatchesSym at hsm
    rw [hof] at hsm
    have hsc := llbcTyEq_scalar_eq hsm
    dsimp only [MiniRust.LLBC.Reg.Operand.erase, operandTy]; rw [hsc]; rfl
  | copyDynStatic _ _ _ _ _ htyPl _ _ _ =>
    rcases htyPl with ⟨ty_pl, hpl, heq⟩
    obtain rfl := symTy_eqUpToRegions_scalar_right heq
    have hof := symTy_ofLLBCTy_scalar_place hpl
    simp only [checkOperandAstWf, checkPlaceAstWf, Bool.and_eq_true] at hopWf
    have hsm := hopWf.1.1
    unfold checkScalarTyMatchesSym at hsm
    rw [hof] at hsm
    have hsc := llbcTyEq_scalar_eq hsm
    dsimp only [MiniRust.LLBC.Reg.Operand.erase, operandTy]; rw [hsc]; rfl
  | move _ _ _ _ _ _ _ _ _ _ hty _ _ _ =>
    have hof := symTy_ofLLBCTy_scalar_place hty
    simp only [checkOperandAstWf, checkPlaceAstWf, Bool.and_eq_true] at hopWf
    have hsm := hopWf.1.1
    unfold checkScalarTyMatchesSym at hsm
    rw [hof] at hsm
    have hsc := llbcTyEq_scalar_eq hsm
    dsimp only [MiniRust.LLBC.Reg.Operand.erase, operandTy]; rw [hsc]; rfl
  | constBool _ _ ty hty =>
    dsimp only [MiniRust.LLBC.Reg.Operand.erase, MiniRust.LLBC.Reg.ConstExpr.erase, operandTy, unwrapPatternTy]
    rw [hty]; rfl
  | constUInt _ uty _ ty _ _ =>
    simp only [checkOperandAstWf, checkConstExprAstWf, Bool.and_eq_true] at hopWf
    exact llbcTyEq_scalar_eq hopWf.1.2
  | constSInt _ ity _ ty _ _ =>
    simp only [checkOperandAstWf, checkConstExprAstWf, Bool.and_eq_true] at hopWf
    exact llbcTyEq_scalar_eq hopWf.1.2
  | constChar _ _ ty hty =>
    dsimp only [MiniRust.LLBC.Reg.Operand.erase, MiniRust.LLBC.Reg.ConstExpr.erase, operandTy, unwrapPatternTy]
    rw [hty]; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_rvalWellTyped_of_lowers
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hbase : CharonEvalStaticWf sc ctx)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : MiniRust.LLBC.Reg.Rvalue}
    {v : SymVal} {τ : SymTy} {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
    (hrv_eval : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v τ Ω' it)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel rv destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv.erase destTy.erase mRval) :
    RvalWellTyped ctx.krate ctx.ptrSize rv destTy τ := by
  cases hrv_eval with
  | unaryScalar hop hunop hs_eq _ _ =>
    simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
    obtain ⟨hopWf, hunWf⟩ := hrvWf
    rcases hunop with rfl | ⟨mode, rfl⟩ | ⟨dst, rfl⟩
    · dsimp only [hs_eq] at *
      dsimp only [RvalWellTyped]
      rcases Bool.or_eq_true _ _ |>.mp hunWf with hbool | hint
      · have hb_eq := llbcTyEq_scalar_eq hbool
        have hs_op : unwrapPatternTy (operandTy _) = .Scalar _ := by
          obtain ⟨mOp, hmOp⟩ : ∃ mOp, OperandLowers ctx.krate ctx.ptrSize pc.bundle _ mOp := by
            dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase, RvalueLowers, checkRvalueLowers] at hrv
            rw [hb_eq] at hrv
            cases mRval with | UnOp u mOp => _ | _ => simp at hrv
            cases u with | BoolNot => exact ⟨mOp, hrv⟩ | _ => simp at hrv
          exact ers_inst_evalOperandRange_scalar_ty hbase hop hopWf hmOp
        rw [hb_eq] at hs_op
        cases hs_op; exact Or.inl ⟨hb_eq, rfl⟩
      · cases hty : operandTy _ with
        | Scalar s_op =>
          cases s_op with
          | Integer it_op =>
            rw [hty] at hint
            have hmOp : ∃ mOp, OperandLowers ctx.krate ctx.ptrSize pc.bundle _ mOp := by
              dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase, RvalueLowers, checkRvalueLowers] at hrv
              rw [hty] at hrv
              cases mRval with | UnOp u mOp => _ | _ => simp at hrv
              cases u with | Int iop => cases iop with | BitNot => exact ⟨mOp, hrv⟩ | _ => simp at hrv | _ => simp at hrv
            obtain ⟨mOp, hmOp⟩ := hmOp
            have hs_op := ers_inst_evalOperandRange_scalar_ty hbase hop hopWf hmOp
            rw [hty] at hs_op; cases hs_op
            exact Or.inr ⟨it_op, hty, rfl⟩
          | _ => rw [hty] at hint; cases hint
        | _ => rw [hty] at hint; cases hint
    · dsimp only [hs_eq] at *
      cases mode with
      | Wrap =>
        dsimp only [RvalWellTyped]
        cases hty : operandTy _ with
        | Scalar s_op =>
          cases s_op with
          | Integer it_op =>
            have hmOp : ∃ mOp, OperandLowers ctx.krate ctx.ptrSize pc.bundle _ mOp := by
              dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase, RvalueLowers, checkRvalueLowers] at hrv
              cases mRval with | UnOp u mOp => _ | _ => simp at hrv
              cases u with | Int iop => cases iop with | Neg => exact ⟨mOp, hrv⟩ | _ => simp at hrv | _ => simp at hrv
            obtain ⟨mOp, hmOp⟩ := hmOp
            have hs_op := ers_inst_evalOperandRange_scalar_ty hbase hop hopWf hmOp
            rw [hty] at hs_op; cases hs_op
            exact ⟨it_op, hty, rfl⟩
          | _ => rw [hty] at hunWf; cases hunWf
        | _ => rw [hty] at hunWf; cases hunWf
      | UB =>
        dsimp only [RvalWellTyped]
        cases hty : unwrapPatternTy (operandTy _) with
        | Scalar s_op =>
          cases s_op with
          | Integer it_op =>
            have hmOp : ∃ mOp, OperandLowers ctx.krate ctx.ptrSize pc.bundle _ mOp := by
              dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase, RvalueLowers, checkRvalueLowers] at hrv
              rw [hty] at hrv
              cases mRval with | BinOp bop l mOp => _ | _ => simp at hrv
              cases bop with | Int iop => cases iop with
                | SubUnchecked =>
                  cases l with | Constant c ity => _ | _ => simp at hrv
                  cases c with | Int n mt =>
                    cases n with
                    | ofNat nz =>
                      cases nz with
                      | zero => simp only [Bool.and_eq_true] at hrv; exact ⟨mOp, hrv.2⟩
                      | succ _ => simp at hrv
                    | negSucc _ => simp at hrv
                  | _ => simp at hrv
                | _ => simp at hrv
              | _ => simp at hrv
            obtain ⟨mOp, hmOp⟩ := hmOp
            have hs_op := ers_inst_evalOperandRange_scalar_ty hbase hop hopWf hmOp
            rw [hty] at hs_op; cases hs_op
            exact ⟨it_op, hty, rfl⟩
          | _ => rw [hty] at hunWf; cases hunWf
        | _ => rw [hty] at hunWf; cases hunWf
      | Panic => cases hunWf
    · dsimp only [hs_eq] at *
      dsimp only [RvalWellTyped]
      cases dst with
      | Bool | Float _ => cases hunWf
      | Char =>
        rcases Bool.or_eq_true _ _ |>.mp hunWf with hu8 | hch
        · exact ⟨Or.inl (llbcTyEq_scalar_eq hu8), rfl⟩
        · exact ⟨Or.inr (llbcTyEq_scalar_eq hch), rfl⟩
      | Integer dst_it =>
        cases hty : operandTy _ with
        | Scalar s_in =>
          cases s_in with
          | Float _ => rw [hty] at hunWf; cases hunWf
          | Bool => exact ⟨⟨.Bool, hty, fun _ h => by cases h⟩, rfl⟩
          | Char => exact ⟨⟨.Char, hty, fun _ h => by cases h⟩, rfl⟩
          | Integer it' => exact ⟨⟨.Integer it', hty, fun _ h => by cases h⟩, rfl⟩
        | _ => rw [hty] at hunWf; cases hunWf
  | binaryScalar hlhs hrhs hnotChk _ _ =>
    simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
    obtain ⟨⟨hl_wf, hr_wf⟩, hbinWf⟩ := hrvWf
    rename_i binop lhsOp rhsOp _ _ _ s_l_ty s_r_ty s_out _ _ _
    cases binop with
    | AddChecked | SubChecked | MulChecked | Offset =>
      rcases hnotChk with ⟨h1, h2, h3, h4⟩
      first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4
    | BitAnd | BitOr | BitXor =>
      dsimp only [RvalWellTyped]
      rcases Bool.or_eq_true _ _ |>.mp hbinWf with hbool | hint
      · simp only [Bool.and_eq_true] at hbool
        have hl_eq := llbcTyEq_scalar_eq hbool.1.1.1
        have hr_eq := llbcTyEq_scalar_eq hbool.1.1.2
        have hd_eq := checkScalarTyMatchesSym_eq_scalar hbool.1.2 hdest
        rw [hd_eq] at hbool
        have hs_eq := llbcTyEq_scalar_eq hbool.2
        cases hs_eq
        exact Or.inl ⟨hl_eq, hr_eq, rfl⟩
      · cases hl_t : unwrapPatternTy (operandTy lhsOp.erase) with
        | Scalar sl =>
          cases sl with
          | Integer it1 =>
            cases hr_t : unwrapPatternTy (operandTy rhsOp.erase) with
            | Scalar sr =>
              cases sr with
              | Integer it2 =>
                rw [hl_t, hr_t] at hint
                simp only [Bool.and_eq_true, beq_iff_eq] at hint
                obtain ⟨⟨rfl, hsm⟩, hd_b⟩ := hint
                have hd_eq := checkScalarTyMatchesSym_eq_scalar hsm hdest
                rw [hd_eq] at hd_b
                have hs_eq := llbcTyEq_scalar_eq hd_b
                cases hs_eq
                exact Or.inr ⟨it1, hl_t, hr_t, rfl⟩
              | _ => rw [hl_t, hr_t] at hint; cases hint
            | _ => rw [hl_t, hr_t] at hint; cases hint
          | _ => rw [hl_t] at hint; cases hint
        | _ => rw [hl_t] at hint; cases hint
    | Add _ | Sub _ | Mul _ | Div _ | Rem _ =>
      dsimp only [RvalWellTyped]
      cases hl_t : unwrapPatternTy (operandTy lhsOp.erase) with
      | Scalar sl =>
        cases sl with
        | Integer it1 =>
          cases hr_t : unwrapPatternTy (operandTy rhsOp.erase) with
          | Scalar sr =>
            cases sr with
            | Integer it2 =>
              rw [hl_t, hr_t] at hbinWf
              simp only [Bool.and_eq_true, beq_iff_eq] at hbinWf
              obtain ⟨⟨rfl, hsm⟩, hd_b⟩ := hbinWf
              have hd_eq := checkScalarTyMatchesSym_eq_scalar hsm hdest
              rw [hd_eq] at hd_b
              have hs_eq := llbcTyEq_scalar_eq hd_b
              cases hs_eq
              exact ⟨it1, hl_t, hr_t, rfl⟩
            | _ => rw [hl_t, hr_t] at hbinWf; cases hbinWf
          | _ => rw [hl_t, hr_t] at hbinWf; cases hbinWf
        | _ => rw [hl_t] at hbinWf; cases hbinWf
      | _ => rw [hl_t] at hbinWf; cases hbinWf
    | Shl _ | Shr _ =>
      dsimp only [RvalWellTyped]
      cases hl_t : unwrapPatternTy (operandTy lhsOp.erase) with
      | Scalar sl =>
        cases sl with
        | Integer it1 =>
          cases hr_t : unwrapPatternTy (operandTy rhsOp.erase) with
          | Scalar sr =>
            cases sr with
            | Integer it2 =>
              rw [hl_t, hr_t] at hbinWf
              simp only [Bool.and_eq_true] at hbinWf
              have hd_eq := checkScalarTyMatchesSym_eq_scalar hbinWf.1 hdest
              rw [hd_eq] at hbinWf
              have hs_eq := llbcTyEq_scalar_eq hbinWf.2
              cases hs_eq
              exact ⟨it1, it2, hl_t, hr_t, rfl⟩
            | _ => rw [hl_t, hr_t] at hbinWf; cases hbinWf
          | _ => rw [hl_t, hr_t] at hbinWf; cases hbinWf
        | _ => rw [hl_t] at hbinWf; cases hbinWf
      | _ => rw [hl_t] at hbinWf; cases hbinWf
    | Eq | Ne | Lt | Le | Gt | Ge =>
      dsimp only [RvalWellTyped]
      cases hl_t : unwrapPatternTy (operandTy lhsOp.erase) with
      | Scalar s1 =>
        cases hr_t : unwrapPatternTy (operandTy rhsOp.erase) with
        | Scalar s2 =>
          rw [hl_t, hr_t] at hbinWf
          simp only [Bool.and_eq_true] at hbinWf
          obtain ⟨⟨⟨hs_eq12, hnf⟩, hsm⟩, hd_b⟩ := hbinWf
          have rfl12 : s1 = s2 := scalarTy_eq_of_beq hs_eq12
          subst rfl12
          have hd_eq := checkScalarTyMatchesSym_eq_scalar hsm hdest
          rw [hd_eq] at hd_b
          have hs_eq := llbcTyEq_scalar_eq hd_b
          cases hs_eq
          refine ⟨s1, fun f hf => by subst hf; cases hnf, hl_t, hr_t, rfl⟩
        | _ => rw [hl_t, hr_t] at hbinWf; cases hbinWf
      | _ => rw [hl_t] at hbinWf; cases hbinWf
    | Cmp =>
      dsimp only [RvalWellTyped]
      cases hl_t : unwrapPatternTy (operandTy lhsOp.erase) with
      | Scalar s1 =>
        cases hr_t : unwrapPatternTy (operandTy rhsOp.erase) with
        | Scalar s2 =>
          rw [hl_t, hr_t] at hbinWf
          simp only [Bool.and_eq_true] at hbinWf
          obtain ⟨⟨⟨hs_eq12, hnf⟩, hsm⟩, hd_b⟩ := hbinWf
          have rfl12 : s1 = s2 := scalarTy_eq_of_beq hs_eq12
          subst rfl12
          have hd_eq := checkScalarTyMatchesSym_eq_scalar hsm hdest
          rw [hd_eq] at hd_b
          have hs_eq := llbcTyEq_scalar_eq hd_b
          cases hs_eq
          refine ⟨s1, fun f hf => by subst hf; cases hnf, hl_t, hr_t, rfl⟩
        | _ => rw [hl_t, hr_t] at hbinWf; cases hbinWf
      | _ => rw [hl_t] at hbinWf; cases hbinWf
  | binaryChecked hchk hlhs hrhs _ _ _ _ _ heqProd =>
    simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
    obtain ⟨_, hbinWf⟩ := hrvWf
    rename_i binop lhsOp rhsOp _ _ ity _ _ _ _
    have hlt_eq : unwrapPatternTy (operandTy lhsOp.erase) = .Scalar (.Integer ity) ∧
        unwrapPatternTy (operandTy rhsOp.erase) = .Scalar (.Integer ity) := by
      have hmOp : ∃ mL mR,
          OperandLowers ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL ∧
          OperandLowers ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR := by
        dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, RvalueLowers, checkRvalueLowers] at hrv
        have hnotB : (match unwrapPatternTy (operandTy lhsOp.erase) with | .Scalar .Bool => true | _ => false) = false := by
          cases h1 : unwrapPatternTy (operandTy lhsOp.erase) <;> try rfl
          rename_i s1; cases s1 <;> try rfl
          rw [h1] at hbinWf
          rcases hchk with rfl | rfl | rfl <;> cases hbinWf
        have hnotC : (match unwrapPatternTy (operandTy lhsOp.erase) with | .Scalar .Char => true | _ => false) = false := by
          cases h1 : unwrapPatternTy (operandTy lhsOp.erase) <;> try rfl
          rename_i s1; cases s1 <;> try rfl
          rw [h1] at hbinWf
          rcases hchk with rfl | rfl | rfl <;> cases hbinWf
        rw [hnotB, hnotC] at hrv
        cases mRval with | BinOp pop mL mR => _ | _ => simp at hrv
        simp only [↓reduceIte, Bool.and_eq_true] at hrv
        exact ⟨_, _, ers_checkPatOp_has_operandLowers hrv.2.1,
          ers_checkPatOp_has_operandLowers hrv.2.2⟩
      obtain ⟨mL, mR, hmL, hmR⟩ := hmOp
      exact ⟨ers_inst_evalOperandRange_scalar_ty hbase hlhs hrvWf.1.1 hmL,
        ers_inst_evalOperandRange_scalar_ty hbase hrhs hrvWf.1.2 hmR⟩
    rcases hchk with rfl | rfl | rfl <;> exact ⟨ity, hlt_eq.1, hlt_eq.2, rfl⟩
  | lenArray _ _ _ _ hsz =>
    subst hsz
    simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
    dsimp only [RvalWellTyped]
    intro b hb
    rw [hb] at hrvWf
    cases hrvWf.2.1
  | _ => trivial

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_resolvePolyTy?_to_resolvePoly? {bundle : PolyBundle}
    {env : MonoEnv} {id : PolyTyId} {mTy : Ty}
    (h : resolvePolyTy? T bundle env id = .ok mTy) :
    ∃ r : ResolvedTy, MiniRust.Poly.resolvePoly? T bundle env id false 64 = .ok r ∧ r.ty = mTy := by
  unfold resolvePolyTy? at h
  cases hr : MiniRust.Poly.resolvePoly? T bundle env id false 64 with
  | error _ => simp [hr, Functor.map, Except.map] at h
  | ok r =>
    simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
    exact ⟨r, rfl, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_reg_getTypeDecl?_erase {krate : MiniRust.LLBC.Reg.Crate} {id : TypeDeclId} :
    _root_.MiniRust.LLBC.getTypeDecl? krate.erase id =
      ((krate.typeDecls[id]?).join).map MiniRust.LLBC.Reg.TypeDecl.erase := by
  unfold _root_.MiniRust.LLBC.getTypeDecl? MiniRust.LLBC.Reg.Crate.erase
  dsimp only
  rw [Array.getElem?_mk, List.getElem?_map, ← Array.getElem?_toList]
  cases krate.typeDecls[id]? with
  | none => rfl
  | some o => cases o <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_poly_const_int_of_constNat {ptrSize : Nat} {bundle : PolyBundle}
    {env : MonoEnv} {cLen : MiniRust.LLBC.Reg.ConstExpr} {pcLen : PolyConst} {n : Nat} {mCount : Int}
    (hk : ∃ iv, cLen.kind = .Integer iv)
    (hnat : constNatVal? cLen = some n)
    (hcl : checkConstLowers krate.erase ptrSize bundle cLen.erase pcLen = true)
    (hres : resolveConstInt? T pc.bundle env pcLen = .ok mCount) :
    mCount = Int.ofNat n := by
  rcases hk with ⟨iv, hck⟩
  have hcl' : checkConstLowersAux krate.erase ptrSize bundle cLen.erase pcLen 64 = true := hcl
  unfold checkConstLowersAux at hcl'
  have hck_er : cLen.erase.kind = .Integer iv := by
    rcases cLen with ⟨ck, _⟩; simp at hck; subst hck; rfl
  rw [hck_er] at hcl'
  cases pcLen <;> simp at hcl'
  rcases hcl' with ⟨rfl, _⟩
  have hiv : iv.value = Int.ofNat n := by
    rcases cLen with ⟨ck, _⟩; simp at hck; subst hck
    unfold constNatVal? constIntVal? at hnat
    cases hv : iv.value <;> simp [hv] at hnat; rw [hnat]
  unfold resolveConstInt? at hres
  simp only [Except.ok.injEq] at hres
  rw [← hres, hiv]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_poly_const_of_constNat_noKind {ptrSize : Nat} {bundle : PolyBundle}
    {env : MonoEnv} {cLen : MiniRust.LLBC.Reg.ConstExpr} {pcLen : PolyConst} {n : Nat} {mCount : Int}
    (hnat : constNatVal? cLen = some n)
    (hcl : checkConstLowers krate.erase ptrSize bundle cLen.erase pcLen = true)
    (hres : resolveConstInt? T bundle env pcLen = .ok mCount) :
    mCount = Int.ofNat n := by
  cases hck : cLen.kind with
  | Integer iv =>
    have hcl' : checkConstLowersAux krate.erase ptrSize bundle cLen.erase pcLen 64 = true := hcl
    unfold checkConstLowersAux at hcl'
    have hck_er : cLen.erase.kind = .Integer iv := by rcases cLen with ⟨ck, _⟩; simp at hck; subst hck; rfl
    rw [hck_er] at hcl'
    cases pcLen <;> simp at hcl'
    have hiv : iv.value = Int.ofNat n := by
      rcases cLen with ⟨ck, _⟩; simp at hck; subst hck
      unfold constNatVal? constIntVal? at hnat
      cases hv : iv.value <;> simp [hv] at hnat; rw [hnat]
    unfold resolveConstInt? at hres
    simp only [Except.ok.injEq] at hres
    rw [← hres, ← hcl'.1, hiv]
  | Char ch =>
    have hcl' : checkConstLowersAux krate.erase ptrSize bundle cLen.erase pcLen 64 = true := hcl
    unfold checkConstLowersAux at hcl'
    have hck_er : cLen.erase.kind = .Char ch := by rcases cLen with ⟨ck, _⟩; simp at hck; subst hck; rfl
    rw [hck_er] at hcl'
    cases pcLen <;> simp at hcl'
    have hch : (ch.val.toNat : Int) = Int.ofNat n := by
      rcases cLen with ⟨ck, _⟩; simp at hck; subst hck
      unfold constNatVal? constIntVal? at hnat
      simp at hnat; rw [← hnat]; rfl
    unfold resolveConstInt? at hres
    simp only [Except.ok.injEq] at hres
    rw [← hres, ← hcl'.1, hch]
  | Bool b =>
    have hcl' : checkConstLowersAux krate.erase ptrSize bundle cLen.erase pcLen 64 = true := hcl
    unfold checkConstLowersAux at hcl'
    have hck_er : cLen.erase.kind = .Bool b := by rcases cLen with ⟨ck, _⟩; simp at hck; subst hck; rfl
    rw [hck_er] at hcl'
    cases pcLen <;> simp at hcl'
    unfold resolveConstInt? at hres; simp at hres
  | Cast inner =>
    have hcl' : checkConstLowersAux krate.erase ptrSize bundle cLen.erase pcLen 64 = true := hcl
    unfold checkConstLowersAux at hcl'
    have hck_er : cLen.erase.kind = .Cast inner.erase := by rcases cLen with ⟨ck, _⟩; simp at hck; subst hck; rfl
    rw [hck_er] at hcl'
    cases pcLen <;> simp at hcl'
    unfold resolveConstInt? at hres; simp at hres
  | Var _ | SizeOf _ | AlignOf _ | TypeId _ | OffsetOf _ _ _ | PtrNoProvenance _
  | FnDef _ | FnPtr _ | Global _ _ | Discriminant _ _ | TraitConst _ _ | Adt _ _
  | Float _ | Str _ | ByteStr _ | RawMemory _ _ | RefGlobal _ _ | VTableRef _
  | Repeat _ _ | Call _ _ | Opaque _ =>
    rcases cLen with ⟨ck, _⟩; simp at hck; subst hck
    unfold constNatVal? constIntVal? at hnat; simp at hnat

private theorem ers_inst_tyLowers_adt_def
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    {tref : MiniRust.LLBC.TypeDeclRef} {tyId : PolyTyId}
    (hnb_tref : isNonNullRef krate.erase tref = false)
    (hnb_box : isLoweredBoxTy krate.erase (.Adt tref) = false)
    (hnb_dm : isDynMetadataTy krate.erase (.Adt tref) = false)
    (hnotStr : tref.builtin ≠ some .Str)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle (.Adt tref) tyId)
    (hkrate : ctx.krate = krate.erase) :
    ∃ tArgs cArgs trArgs,
      pc.bundle.polyTypes[tyId]? = some (.Adt tref.id tArgs cArgs trArgs) := by
  have hty' : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle (.Adt tref) tyId 64 = true := by
    rw [← hkrate]; exact hty
  unfold checkTyLowersAux at hty'
  cases hget : pc.bundle.polyTypes[tyId]? with
  | none => rw [hget] at hty'; simp at hty'
  | some def_ =>
    rw [hget] at hty'; dsimp only at hty'
    have hbox_f : ((tref.builtin == some .Box ||
        ((_root_.MiniRust.LLBC.getTypeDecl? krate.erase tref.id).map isBoxTypeDecl |>.getD false)) &&
        tref.generics.types.head?.isSome) = false := by
      simpa [isLoweredBoxTy] using hnb_box
    have hnn_f : isNonNullRef krate.erase tref = false := hnb_tref
    have hdm_f : isDynMetadataRef krate.erase tref = false := by simpa [isDynMetadataTy] using hnb_dm
    have hstr_f : (tref.builtin == some .Str) = false := Bool.eq_false_iff.mpr (fun heq =>
      hnotStr (by simpa using heq))
    simp only [hbox_f, Bool.false_eq_true, ↓reduceIte, hnn_f, hdm_f, hstr_f] at hty'
    cases def_ <;> simp at hty'
    rename_i did tArgs cArgs trArgs
    obtain rfl : tref.id = did := by simpa using hty'.1.1.1
    exact ⟨tArgs, cArgs, trArgs, rfl⟩

theorem ers_inst_rvalAggregateLayoutWf_of_lowers
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hcompat : CrateBundleCompat krate.erase sc.opaqueAdts ctx.ptrSize pc.bundle)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : MiniRust.LLBC.Reg.Rvalue}
    {v : SymVal} {τ : SymTy} {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
    (hrv_eval : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v τ Ω' it)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel rv destTy = true)
    (_hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv.erase destTy.erase mRval) :
    RvalAggregateLayoutWf T pc.bundle ctx.κ.monoEnv ctx.krate ctx.ptrSize rv destTy := by
  have hkrate := hwf.hkrate
  cases hrv_eval with
  | aggregateTuple htup hops _ =>
    rename_i tref ops vs τs _
    rcases htup with ⟨ar, har⟩
    simp only [checkRvalAstWf, Bool.and_eq_true, Bool.not_eq_true'] at hrvWf
    obtain ⟨_, ⟨⟨⟨⟨hdest_m, htd_chk⟩, hnn⟩, hlb⟩, hdm⟩, _hnu⟩ := hrvWf
    cases destTy with
    | Adt dref =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hdest_m
      obtain ⟨rfl, hblt⟩ := hdest_m
      rw [har] at htd_chk hblt
      cases htd_g : (krate.typeDecls[tref.id]?).join with
      | none => rw [htd_g] at htd_chk; cases htd_chk
      | some td =>
        rw [htd_g] at htd_chk
        have htd_er : _root_.MiniRust.LLBC.getTypeDecl? krate.erase tref.id = some td.erase := by
          rw [ers_reg_getTypeDecl?_erase, htd_g]; rfl
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at htd_chk
        obtain ⟨⟨⟨⟨⟨hnbox, hnuc⟩, hnup⟩, hnn_td⟩, hstr_td⟩, hfs_chk⟩ := htd_chk
        cases hkind_td : td.kind with
        | Struct fs =>
          rw [hkind_td] at hfs_chk
          simp only [Bool.and_eq_true, beq_iff_eq] at hfs_chk
          obtain ⟨hfs_len, _⟩ := hfs_chk
          refine ⟨fun _ tyId mTy hty hres => ?_, fun _ => by simpa [hkrate] using ⟨hnn, hlb, hdm⟩⟩
          have hnn_d : isNonNullRef krate.erase dref.erase = false := by
            simpa [isNonNullRef, htd_er] using hnn
          have hdm_d : isDynMetadataTy krate.erase (.Adt dref.erase) = false := by
            simpa [isDynMetadataTy, isDynMetadataRef, htd_er] using hdm
          have hlb_d : isLoweredBoxTy krate.erase (.Adt dref.erase) = false := by
            simpa [isLoweredBoxTy, htd_er, hnbox, hblt, MiniRust.LLBC.Reg.TypeDeclRef.erase] using hlb
          have hnotStr : dref.erase.builtin ≠ some .Str := by
            dsimp only [MiniRust.LLBC.Reg.TypeDeclRef.erase]; rw [hblt]; simp
          obtain ⟨tArgs, cArgs, trArgs, hget_p⟩ :=
            ers_inst_tyLowers_adt_def hnn_d hlb_d hdm_d hnotStr hty hkrate
          have htd_id : td.erase.id = dref.id := by
            obtain ⟨_, hk⟩ := ers_getTypeDecl?_some_lt htd_er
            exact hcompat.typeDecl_id_eq dref.id td.erase hk
          obtain ⟨rRes, hrp, hm_r⟩ := ers_resolvePolyTy?_to_resolvePoly? hres
          subst hm_r
          cases hadt_find : findAdt? pc.bundle dref.id with
          | error err =>
            exfalso
            unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp
            simp only [hget_p, hadt_find, bind, Except.bind, pure, Except.pure] at hrp
            cases hrp
          | ok adt =>
            have hnbox_er : td.erase.isBox = false := by
              simpa [isBoxTypeDecl, MiniRust.LLBC.TypeDecl.isBox, MiniRust.LLBC.Reg.TypeDecl.erase] using hnbox
            have hnb_d : (td.erase.isBox && decide (0 < td.erase.generics.numTypes)) = false := by simp [hnbox_er]
            have hnnn_d : ((isNonNullTypeDecl td.erase || isDynMetadataTypeDecl td.erase) &&
                decide (0 < td.erase.generics.numTypes)) = false := by
              have hnn0 : (isNonNullTypeDecl td.erase || isDynMetadataTypeDecl td.erase) = false := by
                simpa using hnn_td
              simp [hnn0]
            have hkind_er : td.erase.kind = .Struct (fs.map MiniRust.LLBC.Reg.FieldDecl.erase) := by
              simp [MiniRust.LLBC.Reg.TypeDecl.erase, MiniRust.LLBC.Reg.TypeDeclKind.erase, hkind_td]
            obtain ⟨hnbox_a, _, _, fieldIds, hkind_a, hlen_fid, _⟩ :=
              hcompat.struct_compat td.erase (fs.map MiniRust.LLBC.Reg.FieldDecl.erase) adt
                (htd_id.symm ▸ htd_er) hnb_d hnnn_d hkind_er
                (htd_id.symm ▸ hadt_find)
            simp only [List.length_map] at hlen_fid
            have hres' : ctx.κ.resolvePoly? tyId false (63 + 1) = .ok rRes := hrp
            obtain ⟨_, _, _, rFields, sizedFields, head, uf, _, hmapF, hty_m, _, _, _,
                huf_n, huf_s, _⟩ :=
              ctx.κ.resolvePoly?_struct_inv (getPolyTy?_of_getElem? hget_p) hadt_find hnbox_a hkind_a hres'
            have hlen_rf : rFields.length = fieldIds.length := list_mapM_except_length hmapF
            refine ⟨sizedFields, head, uf, hty_m, ?_⟩
            cases uf with
            | none => simp [huf_n rfl, hlen_rf, hlen_fid, hfs_len]
            | some uft =>
              obtain ⟨_, hsf_len, _⟩ := huf_s uft rfl
              simp [hsf_len, hlen_rf, hlen_fid, hfs_len]
        | _ => rw [hkind_td] at hfs_chk; cases hfs_chk
    | _ => simp at hdest_m
  | aggregateStruct hbuiltin hnotOp hadtTy hfields hops =>
    rename_i tref ops rs ts cs trs fieldTys vs _
    simp only [checkRvalAstWf, Bool.and_eq_true, Bool.not_eq_true'] at hrvWf
    obtain ⟨_, ⟨⟨⟨⟨hdest_m, _⟩, hnn⟩, hlb⟩, hdm⟩, _⟩ := hrvWf
    cases destTy with
    | Adt dref =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hdest_m
      obtain ⟨rfl, hblt⟩ := hdest_m
      rw [hbuiltin] at hblt
      have hsf_un := hfields
      unfold structAdtFields? at hsf_un
      simp only [hnotOp, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hsf_un
      cases htd_g : (krate.typeDecls[tref.id]?).join with
      | none => rw [htd_g] at hsf_un; simp at hsf_un
      | some td =>
        rw [htd_g] at hsf_un
        have htd_er : _root_.MiniRust.LLBC.getTypeDecl? krate.erase tref.id = some td.erase := by
          rw [ers_reg_getTypeDecl?_erase, htd_g]; rfl
        cases hopq : isReorgOpaqueOrPackedAdt td <;> simp [hopq] at hsf_un
        cases hlen_g : (rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
            cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses) <;>
          simp [hlen_g] at hsf_un
        cases hkind_td : td.kind <;> simp [hkind_td] at hsf_un
        rename_i fs
        obtain ⟨_, hft_eq⟩ := hsf_un
        have hlen_ts : ts.length = td.generics.numTypes := by
          by_contra hne; simp [hne] at hlen_g
        have hlen_fs_ft : fs.length = fieldTys.length := by
          cases hm : mapMOptionLocal (fun f : MiniRust.LLBC.Reg.FieldDecl =>
              SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (substLLBCConsts cs f.ty)) fs with
          | none => rw [hm] at hft_eq; simp at hft_eq
          | some raw =>
            rw [hm] at hft_eq; simp only [Option.some.injEq] at hft_eq
            have hraw := mapMOptionLocal_length (f := fun f : MiniRust.LLBC.Reg.FieldDecl =>
              SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (substLLBCConsts cs f.ty)) fs raw hm
            have hl := congrArg List.length hft_eq
            simp only [List.length_map] at hl
            exact hraw.symm.trans hl
        have hlen_ops : ops.length = fs.length :=
          (ers_evalOperandsRange_pure_extra_zst hops).2.symm.trans hlen_fs_ft.symm
        refine ⟨fun _ tyId mTy hty hres => ?_, fun _ => by simpa [hkrate] using ⟨hnn, hlb, hdm⟩⟩
        have hnn_d : isNonNullRef krate.erase dref.erase = false := by
          simpa [isNonNullRef, htd_er] using hnn
        have hdm_d : isDynMetadataTy krate.erase (.Adt dref.erase) = false := by
          simpa [isDynMetadataTy, isDynMetadataRef, htd_er] using hdm
        have hlb_d : isLoweredBoxTy krate.erase (.Adt dref.erase) = false := by
          simpa [isLoweredBoxTy, htd_er] using hlb
        have hnotStr : dref.erase.builtin ≠ some .Str := by
          dsimp only [MiniRust.LLBC.Reg.TypeDeclRef.erase]; rw [hblt]; simp
        obtain ⟨tArgs, cArgs, trArgs, hget_p⟩ :=
          ers_inst_tyLowers_adt_def hnn_d hlb_d hdm_d hnotStr hty hkrate
        have htd_id : td.erase.id = dref.id := by
          obtain ⟨_, hk⟩ := ers_getTypeDecl?_some_lt htd_er
          exact hcompat.typeDecl_id_eq dref.id td.erase hk
        obtain ⟨rRes, hrp, hm_r⟩ := ers_resolvePolyTy?_to_resolvePoly? hres
        subst hm_r
        cases hadt_find : findAdt? pc.bundle dref.id with
        | error err =>
          exfalso
          unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp
          simp only [hget_p, hadt_find, bind, Except.bind, pure, Except.pure] at hrp
          cases hrp
        | ok adt =>
          have hnbox : td.isBox = false := by
            by_contra hbx
            have : isReorgOpaqueOrPackedAdt td = true := by
              unfold isReorgOpaqueOrPackedAdt
              have hbx' : td.itemMeta.langItem == some "OwnedBox" := by
                simpa [MiniRust.LLBC.Reg.TypeDecl.isBox] using hbx
              simp [hbx']
            rw [this] at hopq; cases hopq
          have hnbox_er : td.erase.isBox = false := by
            simpa [MiniRust.LLBC.TypeDecl.isBox, MiniRust.LLBC.Reg.TypeDecl.isBox, MiniRust.LLBC.Reg.TypeDecl.erase] using hnbox
          have hnum_er : td.erase.generics.numTypes = td.generics.numTypes := by
            simp [MiniRust.LLBC.Reg.TypeDecl.erase, MiniRust.LLBC.Reg.GenericParams.erase,
              MiniRust.LLBC.GenericParams.numTypes, MiniRust.LLBC.Reg.GenericParams.numTypes]
          have hnb_d : (td.erase.isBox && decide (0 < td.erase.generics.numTypes)) = false := by simp [hnbox_er]
          have hnnn_d : ((isNonNullTypeDecl td.erase || isDynMetadataTypeDecl td.erase) &&
              decide (0 < td.erase.generics.numTypes)) = false := by
            rw [hnum_er]
            by_cases hnt0 : 0 < td.generics.numTypes
            · have hhead : dref.erase.generics.types.head?.isSome = true := by
                have hadt_un := hadtTy
                unfold SymTy.ofLLBCTy? at hadt_un
                simp only [hblt, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hadt_un
                rcases hadt_un with ⟨τ₀, hof, hsub⟩
                obtain ⟨_, ts₀, _, rfl, _, hmap_ts⟩ := substRegion_eq_adt hsub
                simp only [htd_g, Option.map_some, MiniRust.LLBC.Reg.TypeDecl.isBox,
                  show (td.itemMeta.langItem == some "OwnedBox") = false from by simpa [MiniRust.LLBC.Reg.TypeDecl.isBox] using hnbox,
                  hkind_td, bind, Option.bind, pure, Option.pure] at hof
                cases hm_t : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel dref.generics.types 0 <;>
                  simp [hm_t] at hof
                rename_i ts_l
                cases hm_c : mapMOption constIntVal? dref.generics.constGenerics <;> simp [hm_c] at hof
                cases hm_tr : SymTraitRef.ofLLBCTraitRefList? krate sc.ctx.aliasFuel dref.generics.traitRefs 0 <;>
                  simp [hm_tr] at hof
                rcases hof with ⟨_, _, hts_eq, _, _⟩
                have hl_ts : dref.generics.types.length = ts.length := by
                  have h1 := SymTy.ofLLBCTyList?_length hm_t
                  have h2 : ts_l.length = ts.length := by
                    have := congrArg List.length hmap_ts; simp only [List.length_map] at this
                    rw [← this, hts_eq]
                  exact h1.trans h2
                rw [hlen_ts] at hl_ts
                cases hgt : dref.generics.types with
                | nil => simp [hgt] at hl_ts; omega
                | cons _ _ =>
                  simp [MiniRust.LLBC.Reg.TypeDeclRef.erase, MiniRust.LLBC.Reg.GenericArgs.erase, hgt]
              have h1 : isNonNullTypeDecl td.erase = false := by
                by_contra h1t
                have : isNonNullRef krate.erase dref.erase = true := by
                  simp [isNonNullRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, h1t, hhead]
                rw [this] at hnn_d; cases hnn_d
              have h2 : isDynMetadataTypeDecl td.erase = false := by
                by_contra h2t
                have : isDynMetadataTy krate.erase (.Adt dref.erase) = true := by
                  simp [isDynMetadataTy, isDynMetadataRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, h2t, hhead]
                rw [this] at hdm_d; cases hdm_d
              simp [h1, h2]
            · simp [hnt0]
          have hkind_er : td.erase.kind = .Struct (fs.map MiniRust.LLBC.Reg.FieldDecl.erase) := by
            simp [MiniRust.LLBC.Reg.TypeDecl.erase, MiniRust.LLBC.Reg.TypeDeclKind.erase, hkind_td]
          obtain ⟨hnbox_a, _, _, fieldIds, hkind_a, hlen_fid, _⟩ :=
            hcompat.struct_compat td.erase (fs.map MiniRust.LLBC.Reg.FieldDecl.erase) adt
              (htd_id.symm ▸ htd_er) hnb_d hnnn_d hkind_er
              (htd_id.symm ▸ hadt_find)
          simp only [List.length_map] at hlen_fid
          have hres' : ctx.κ.resolvePoly? tyId false (63 + 1) = .ok rRes := hrp
          obtain ⟨_, _, _, rFields, sizedFields, head, uf, _, hmapF, hty_m, _, _, _,
              huf_n, huf_s, _⟩ :=
            ctx.κ.resolvePoly?_struct_inv (getPolyTy?_of_getElem? hget_p) hadt_find hnbox_a hkind_a hres'
          have hlen_rf : rFields.length = fieldIds.length := list_mapM_except_length hmapF
          refine ⟨sizedFields, head, uf, hty_m, ?_⟩
          cases uf with
          | none => simp [huf_n rfl, hlen_rf, hlen_fid, hlen_ops]
          | some uft =>
            obtain ⟨_, hsf_len, _⟩ := huf_s uft rfl
            simp [hsf_len, hlen_rf, hlen_fid, hlen_ops]
    | _ => simp at hdest_m
  | aggregateEnum hbuiltin hnotOp hadtTy hfields hops =>
    rename_i tref vid ops rs ts cs trs vd fieldTys vs _
    simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
    obtain ⟨_, hdest_m⟩ := hrvWf
    cases destTy with
    | Adt dref =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hdest_m
      obtain ⟨rfl, hblt⟩ := hdest_m
      have hev_un := hfields
      unfold enumAdtVariantFields? at hev_un
      simp only [hnotOp, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hev_un
      cases htd_g : (krate.typeDecls[tref.id]?).join with
      | none => rw [htd_g] at hev_un; simp at hev_un
      | some td =>
        rw [htd_g] at hev_un
        have htd_er : _root_.MiniRust.LLBC.getTypeDecl? krate.erase tref.id = some td.erase := by
          rw [ers_reg_getTypeDecl?_erase, htd_g]; rfl
        cases hopq : semIsOpaqueOrPackedAdt td <;> simp [hopq] at hev_un
        cases hlen_g : (rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
            cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses) <;>
          simp [hlen_g] at hev_un
        cases hkind_td : td.kind <;> simp [hkind_td] at hev_un
        rename_i vs_td
        cases hvid_g : vs_td[vid]? <;> simp [hvid_g] at hev_un
        rename_i vd'
        obtain ⟨rfl, hft_eq⟩ : vd' = vd ∧ vd'.fields.length = fieldTys.length := by
          cases hraw : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel
              (vd'.fields.map (semSubstLLBCConsts cs ∘ MiniRust.LLBC.Reg.FieldDecl.ty)) 0 with
          | none => rw [hraw] at hev_un; simp at hev_un
          | some raw =>
            rw [hraw] at hev_un; simp only [Option.some.injEq, Prod.mk.injEq] at hev_un
            have h1 := SymTy.ofLLBCTyList?_length hraw
            simp only [List.length_map] at h1
            have h2 := congrArg List.length hev_un.2
            simp only [List.length_map] at h2
            exact ⟨hev_un.1, h1.trans h2⟩
        have hlen_ops : ops.length = vd.fields.length :=
          (ers_evalOperandsRange_pure_extra_zst hops).2.symm.trans hft_eq.symm
        intro tyId2 disc mEnumTy variants dt d sz al var hty hvd hres hm_eq hget_v
        subst hm_eq
        obtain ⟨rRes, hrp, he_r⟩ := ers_resolvePolyTy?_to_resolvePoly? hres
        have hnbox : td.isBox = false := by
          by_contra hbx
          have : semIsOpaqueOrPackedAdt td = true := by
            unfold semIsOpaqueOrPackedAdt
            have hbx' : td.itemMeta.langItem == some "OwnedBox" := by
              simpa [MiniRust.LLBC.Reg.TypeDecl.isBox] using hbx
            simp [hbx']
          rw [this] at hopq; cases hopq
        have hnbox_er : td.erase.isBox = false := by
          simpa [MiniRust.LLBC.TypeDecl.isBox, MiniRust.LLBC.Reg.TypeDecl.isBox, MiniRust.LLBC.Reg.TypeDecl.erase] using hnbox
        have hblt_er : dref.erase.builtin = none := by
          simp [MiniRust.LLBC.Reg.TypeDeclRef.erase, hblt]
        have hnn_d : isNonNullRef krate.erase dref.erase = false := by
          by_contra hnt; simp only [isNonNullRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, Bool.and_eq_true] at hnt
          have hrp0 := hrp
          have hty' : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle (.Adt dref.erase) tyId2 64 = true := by
            rw [← hkrate]; exact hty
          unfold checkTyLowersAux at hty'
          have hbx_f : ((dref.erase.builtin == some .Box ||
              ((_root_.MiniRust.LLBC.getTypeDecl? krate.erase dref.erase.id).map isBoxTypeDecl |>.getD false)) &&
              dref.erase.generics.types.head?.isSome) = false := by
            simp [hblt_er, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, isBoxTypeDecl,
              show (td.erase.itemMeta.langItem == some "OwnedBox") = false from
                by simpa [MiniRust.LLBC.TypeDecl.isBox] using hnbox_er]
          rw [hbx_f] at hty'; simp only [Bool.false_eq_true, ↓reduceIte] at hty'
          have hnn_t : isNonNullRef krate.erase dref.erase = true := by
            simpa [isNonNullRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er] using hnt
          rw [hnn_t] at hty'; simp only [↓reduceIte] at hty'
          cases hgp : pc.bundle.polyTypes[tyId2]? with
          | none => rw [hgp] at hty'; simp at hty'
          | some def_ =>
            rw [hgp] at hty'; cases def_ <;> try simp at hty'
            rename_i base pat; cases pat <;> try simp at hty'
            rename_i pp; cases pp <;> try simp at hty'
            unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp0
            simp only [hgp, bind, Except.bind] at hrp0
            cases hsub : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv base false 63 <;>
              simp [hsub] at hrp0
            rename_i rb
            cases hl : rb.ty <;> simp [hl, pure, Except.pure] at hrp0
            all_goals (try split at hrp0 <;> simp [pure, Except.pure] at hrp0; rw [← hrp0] at he_r; simp [hl] at he_r)
        have hdm_d : isDynMetadataTy krate.erase (.Adt dref.erase) = false := by
          by_contra hnt; simp only [isDynMetadataTy, isDynMetadataRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, Bool.and_eq_true] at hnt
          have hrp0 := hrp
          have hty' : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle (.Adt dref.erase) tyId2 64 = true := by
            rw [← hkrate]; exact hty
          unfold checkTyLowersAux at hty'
          have hbx_f : ((dref.erase.builtin == some .Box ||
              ((_root_.MiniRust.LLBC.getTypeDecl? krate.erase dref.erase.id).map isBoxTypeDecl |>.getD false)) &&
              dref.erase.generics.types.head?.isSome) = false := by
            simp [hblt_er, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, isBoxTypeDecl,
              show (td.erase.itemMeta.langItem == some "OwnedBox") = false from
                by simpa [MiniRust.LLBC.TypeDecl.isBox] using hnbox_er]
          rw [hbx_f] at hty'; simp only [Bool.false_eq_true, ↓reduceIte, hnn_d] at hty'
          have hdm_t : isDynMetadataRef krate.erase dref.erase = true := by
            simpa [isDynMetadataRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er] using hnt
          rw [hdm_t] at hty'; simp only [↓reduceIte] at hty'
          cases hgp : pc.bundle.polyTypes[tyId2]? with
          | none => rw [hgp] at hty'; simp at hty'
          | some def_ =>
            rw [hgp] at hty'; cases def_ <;> try simp at hty'
            unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp0
            simp only [hgp, bind, Except.bind] at hrp0
            cases hmk : resolveMetaKind? T pc.bundle ctx.κ.monoEnv _ 63 <;> simp [hmk] at hrp0
            obtain ⟨r_sc, hr_sc, hr_tail⟩ := ers_except_bind_ok hrp0
            obtain ⟨_, _, hr_ret⟩ := ers_except_bind_ok hr_tail
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr_ret
            unfold scalarResolved? at hr_sc; split at hr_sc <;> simp [pure, Except.pure] at hr_sc
            rw [← hr_ret, ← hr_sc] at he_r; simp at he_r
        have hlb_d : isLoweredBoxTy krate.erase (.Adt dref.erase) = false := by
          simp [isLoweredBoxTy, hblt_er, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, isBoxTypeDecl,
            show (td.erase.itemMeta.langItem == some "OwnedBox") = false from
              by simpa [MiniRust.LLBC.TypeDecl.isBox] using hnbox_er]
        have hnotStr : dref.erase.builtin ≠ some .Str := by rw [hblt_er]; simp
        obtain ⟨tArgs, cArgs, trArgs, hget_p⟩ :=
          ers_inst_tyLowers_adt_def hnn_d hlb_d hdm_d hnotStr hty hkrate
        have htd_id : td.erase.id = dref.id := by
          obtain ⟨_, hk⟩ := ers_getTypeDecl?_some_lt htd_er
          exact hcompat.typeDecl_id_eq dref.id td.erase hk
        have hv_f : ∃ adt, findAdt? pc.bundle dref.id = .ok adt := by
          unfold variantDiscriminant? at hvd
          cases hf : findAdt? pc.bundle dref.id with
          | error _ => simp [hf] at hvd
          | ok adt => exact ⟨adt, rfl⟩
        obtain ⟨adt, hadt_find⟩ := hv_f
        have hnum_er : td.erase.generics.numTypes = td.generics.numTypes := by
          simp [MiniRust.LLBC.Reg.TypeDecl.erase, MiniRust.LLBC.Reg.GenericParams.erase,
            MiniRust.LLBC.GenericParams.numTypes, MiniRust.LLBC.Reg.GenericParams.numTypes]
        have hnb_d : (td.erase.isBox && decide (0 < td.erase.generics.numTypes)) = false := by simp [hnbox_er]
        have hnnn_d : ((isNonNullTypeDecl td.erase || isDynMetadataTypeDecl td.erase) &&
            decide (0 < td.erase.generics.numTypes)) = false := by
          rw [hnum_er]
          by_cases hnt0 : 0 < td.generics.numTypes
          · have hlen_ts : ts.length = td.generics.numTypes := by
              by_contra hne; simp [hne] at hlen_g
            have hhead : dref.erase.generics.types.head?.isSome = true := by
              have hadt_un := hadtTy
              unfold SymTy.ofLLBCTy? at hadt_un
              simp only [hblt, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hadt_un
              rcases hadt_un with ⟨τ₀, hof, hsub⟩
              obtain ⟨_, ts₀, _, rfl, _, hmap_ts⟩ := substRegion_eq_adt hsub
              simp only [htd_g, Option.map_some, MiniRust.LLBC.Reg.TypeDecl.isBox,
                show (td.itemMeta.langItem == some "OwnedBox") = false from by simpa [MiniRust.LLBC.Reg.TypeDecl.isBox] using hnbox,
                hkind_td, bind, Option.bind, pure, Option.pure] at hof
              cases hm_t : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel dref.generics.types 0 <;>
                simp [hm_t] at hof
              rename_i ts_l
              cases hm_c : mapMOption constIntVal? dref.generics.constGenerics <;> simp [hm_c] at hof
              cases hm_tr : SymTraitRef.ofLLBCTraitRefList? krate sc.ctx.aliasFuel dref.generics.traitRefs 0 <;>
                simp [hm_tr] at hof
              rcases hof with ⟨_, _, hts_eq, _, _⟩
              have hl_ts : dref.generics.types.length = ts.length := by
                have h1 := SymTy.ofLLBCTyList?_length hm_t
                have h2 : ts_l.length = ts.length := by
                  have := congrArg List.length hmap_ts; simp only [List.length_map] at this
                  rw [← this, hts_eq]
                exact h1.trans h2
              rw [hlen_ts] at hl_ts
              cases hgt : dref.generics.types with
              | nil => simp [hgt] at hl_ts; omega
              | cons _ _ =>
                simp [MiniRust.LLBC.Reg.TypeDeclRef.erase, MiniRust.LLBC.Reg.GenericArgs.erase, hgt]
            have h1 : isNonNullTypeDecl td.erase = false := by
              by_contra h1t
              have : isNonNullRef krate.erase dref.erase = true := by
                simp [isNonNullRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, h1t, hhead]
              rw [this] at hnn_d; cases hnn_d
            have h2 : isDynMetadataTypeDecl td.erase = false := by
              by_contra h2t
              have : isDynMetadataTy krate.erase (.Adt dref.erase) = true := by
                simp [isDynMetadataTy, isDynMetadataRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, h2t, hhead]
              rw [this] at hdm_d; cases hdm_d
            simp [h1, h2]
          · simp [hnt0]
        have hkind_er : td.erase.kind = .Enum (vs_td.map MiniRust.LLBC.Reg.VariantDecl.erase) := by
          simp [MiniRust.LLBC.Reg.TypeDecl.erase, MiniRust.LLBC.Reg.TypeDeclKind.erase, hkind_td]
        obtain ⟨hnbox_a, _, _, pvs, hkind_a, _, hrow_p⟩ :=
          hcompat.enum_compat td.erase (vs_td.map MiniRust.LLBC.Reg.VariantDecl.erase) adt
            (htd_id.symm ▸ htd_er) hnb_d hnnn_d hkind_er
            (htd_id.symm ▸ hadt_find)
        have hpv_g : ∃ pv, pvs[vid]? = some pv ∧ pv.2.1 = disc := by
          unfold variantDiscriminant? at hvd
          rw [hadt_find, hkind_a] at hvd
          dsimp only at hvd
          cases hp : pvs[vid]? with
          | none => simp [hp] at hvd
          | some pv => simp only [hp, Except.ok.injEq] at hvd; exact ⟨pv, rfl, hvd⟩
        obtain ⟨pv, hpv, hdisc_eq⟩ := hpv_g
        have hvid_er : (vs_td.map MiniRust.LLBC.Reg.VariantDecl.erase)[vid]? = some vd.erase := by
          rw [List.getElem?_map, hvid_g]; rfl
        have ⟨_, hlen_pvf, _⟩ := hrow_p vid vd.erase pv hvid_er hpv
        have hlen_vd_er : vd.erase.fields.length = vd.fields.length := by
          simp [MiniRust.LLBC.Reg.VariantDecl.erase]
        rw [hlen_vd_er] at hlen_pvf
        have hres' : ctx.κ.resolvePoly? tyId2 false (63 + 1) = .ok rRes := hrp
        obtain ⟨_, _, _, rVariants, vmap, _, _, _, _, _, hmapV, he_eq, _, _, _, _, _,
            hvar_spec, _⟩ :=
          ctx.κ.resolvePoly?_enum_inv (getPolyTy?_of_getElem? hget_p) hadt_find hnbox_a hkind_a hres'
        rw [he_r] at he_eq
        cases he_eq
        obtain ⟨rFs, hrFs_mem, hlen_rfs⟩ : ∃ rFs, (disc, rFs) ∈ rVariants ∧ rFs.length = pv.2.2.length := by
          have haux : ∀ (xs : List (String × Int × List PolyTyId)) (ys : List (Int × List ResolvedTy))
              (f : (String × Int × List PolyTyId) → Except String (Int × List ResolvedTy)),
              (∀ x y, f x = .ok y → y.1 = x.2.1 ∧ y.2.length = x.2.2.length) →
              xs.mapM f = .ok ys →
              ∀ k x, xs[k]? = some x → ∃ y, y ∈ ys ∧ y.1 = x.2.1 ∧ y.2.length = x.2.2.length := by
            intro xs ys f hf hm
            induction xs generalizing ys with
            | nil => intro k x hx; simp at hx
            | cons x₀ xs' ih =>
              intro k x hx
              simp only [List.mapM_cons, bind, Except.bind] at hm
              cases hf0 : f x₀ with
              | error _ => simp [hf0] at hm
              | ok y₀ =>
                simp only [hf0] at hm
                cases hm' : xs'.mapM f with
                | error _ => simp [hm'] at hm
                | ok ys' =>
                  simp only [hm', pure, Except.pure, Except.ok.injEq] at hm
                  subst hm
                  cases k with
                  | zero =>
                    simp at hx; subst hx
                    exact ⟨y₀, .head _, hf _ _ hf0⟩
                  | succ k' =>
                    obtain ⟨y, hy, hy1, hy2⟩ := ih ys' hm' k' x hx
                    exact ⟨y, .tail _ hy, hy1, hy2⟩
          obtain ⟨y, hy, hy1, hy2⟩ := haux pvs rVariants
            (fun (_, disc', fs) => do
              let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle _)
              pure (disc', rFs))
            (fun x y hy => by
              simp only [bind, Except.bind] at hy
              cases hm_f : x.2.2.mapM (MiniRust.Poly.resolvePoly? T pc.bundle _) with
              | error _ => simp [hm_f] at hy
              | ok rfs =>
                simp only [hm_f, pure, Except.pure, Except.ok.injEq] at hy
                rw [← hy]; exact ⟨rfl, list_mapM_except_length hm_f⟩)
            hmapV vid pv hpv
          exact ⟨y.2, hdisc_eq ▸ hy, hy2⟩
        obtain ⟨var', vSized, vHead, hvmap, hvty, _, _, hlen_vs, _⟩ := hvar_spec disc rFs hrFs_mem
        rw [hget_v] at hvmap; cases hvmap
        exact ⟨vSized, vHead, hvty, by rw [hlen_vs, hlen_rfs, hlen_pvf, ← hlen_ops]⟩
    | _ => simp at hdest_m
  | aggregateArray hlen hops =>
    simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
    obtain ⟨_, hdest_m⟩ := hrvWf
    cases destTy with
    | Array llbcElem lenConst =>
      intro tyId mTy hty hres
      have hty' : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle (.Array llbcElem.erase lenConst.erase) tyId 64 = true := by
        rw [← hkrate]; exact hty
      unfold checkTyLowersAux at hty'
      cases hget : pc.bundle.polyTypes[tyId]? with
      | none => rw [hget] at hty'; simp at hty'
      | some def_ =>
        rw [hget] at hty'; cases def_ <;> simp at hty'
        rename_i e c
        have hnat : constNatVal? lenConst = some _ := by
          rcases hdest with ⟨τ_d, hmap, heq⟩
          obtain ⟨elem', rfl, _⟩ := symTy_eqUpToRegions_array_right heq
          simp only [Option.map_eq_some_iff] at hmap
          rcases hmap with ⟨τ₀, hof, hsub⟩
          obtain ⟨elem₀, rfl, _⟩ := substRegion_eq_array hsub
          unfold SymTy.ofLLBCTy? at hof
          cases hn : constNatVal? lenConst <;> simp [hn, bind, Option.bind] at hof
          rcases hof with ⟨_, _, _, rfl⟩
          exact hn
        obtain ⟨rRes, hrp, hm_r⟩ := ers_resolvePolyTy?_to_resolvePoly? hres
        subst hm_r
        unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp
        simp only [hget, bind, Except.bind, pure, Except.pure] at hrp
        cases hci : resolveConstInt? T pc.bundle ctx.κ.monoEnv c 63 with
        | error _ => simp [hci] at hrp
        | ok mCount =>
          simp only [hci] at hrp
          split at hrp <;> try cases hrp
          cases hre : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv e _ 63 with
          | error _ => simp [hre] at hrp
          | ok rElem =>
            simp only [hre] at hrp
            cases hl : (Ty.Array rElem.ty mCount).layout? T with
            | none => simp [hl] at hrp
            | some lay =>
              cases lay <;> simp [hl] at hrp
              split at hrp <;> try cases hrp
              cases hrl : rElem.pointee.layout <;> simp [hrl] at hrp
              cases hrc : rElem.pointee.unsafe_cells <;> simp [hrc] at hrp
              simp only [Except.ok.injEq] at hrp
              have hm_eq : rRes.ty = .Array rElem.ty mCount := by rw [← hrp]
              have hmc := ers_inst_poly_const_of_constNat_noKind hnat hty'.2 hci
              rw [hm_eq, hmc, hlen]
              exact ⟨rElem.ty, rfl⟩
    | _ => cases hdest_m
  | repeatArray hop hcnt hcopy =>
    simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
    obtain ⟨_, hdest_m⟩ := hrvWf
    cases destTy with
    | Array llbcElem lenConst =>
      intro tyId mTy len hcnt' hty hres
      rw [hcnt] at hcnt'; cases hcnt'
      have hty' : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle (.Array llbcElem.erase lenConst.erase) tyId 64 = true := by
        rw [← hkrate]; exact hty
      unfold checkTyLowersAux at hty'
      cases hget : pc.bundle.polyTypes[tyId]? with
      | none => rw [hget] at hty'; simp at hty'
      | some def_ =>
        rw [hget] at hty'; cases def_ <;> simp at hty'
        rename_i e c
        have hnat : constNatVal? lenConst = some len := by
          rcases hdest with ⟨τ_d, hmap, heq⟩
          obtain ⟨elem', rfl, _⟩ := symTy_eqUpToRegions_array_right heq
          simp only [Option.map_eq_some_iff] at hmap
          rcases hmap with ⟨τ₀, hof, hsub⟩
          obtain ⟨elem₀, rfl, _⟩ := substRegion_eq_array hsub
          unfold SymTy.ofLLBCTy? at hof
          cases hn : constNatVal? lenConst <;> simp [hn, bind, Option.bind] at hof
          rcases hof with ⟨_, _, _, rfl⟩
          exact hn
        obtain ⟨rRes, hrp, hm_r⟩ := ers_resolvePolyTy?_to_resolvePoly? hres
        subst hm_r
        unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp
        simp only [hget, bind, Except.bind, pure, Except.pure] at hrp
        cases hci : resolveConstInt? T pc.bundle ctx.κ.monoEnv c 63 with
        | error _ => simp [hci] at hrp
        | ok mCount =>
          simp only [hci] at hrp
          split at hrp <;> try cases hrp
          cases hre : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv e _ 63 with
          | error _ => simp [hre] at hrp
          | ok rElem =>
            simp only [hre] at hrp
            cases hl : (Ty.Array rElem.ty mCount).layout? T with
            | none => simp [hl] at hrp
            | some lay =>
              cases lay <;> simp [hl] at hrp
              split at hrp <;> try cases hrp
              cases hrl : rElem.pointee.layout <;> simp [hrl] at hrp
              cases hrc : rElem.pointee.unsafe_cells <;> simp [hrc] at hrp
              simp only [Except.ok.injEq] at hrp
              have hm_eq : rRes.ty = .Array rElem.ty mCount := by rw [← hrp]
              have hmc := ers_inst_poly_const_of_constNat_noKind hnat hty'.2 hci
              rw [hm_eq, hmc]
              exact ⟨rElem.ty, rfl⟩
    | _ => cases hdest_m
  | _ => trivial

theorem ers_inst_orderingTransmute_ok_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand} {destTy : MiniRust.LLBC.Reg.Ty}
    {ordPty : PolyTyId} {binExpr : PolyValueExpr} {targetTy : Ty} (ord : Ordering)
    (_hstab : CharonExtPinExprStable sc extHook)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.BinaryOp .Cmp lhsOp rhsOp) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle
      ((MiniRust.LLBC.Reg.Rvalue.BinaryOp .Cmp lhsOp rhsOp).erase) destTy.erase
      (.UnOp (.Cast (.Transmute ordPty)) binExpr))
    (_hty : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase ordPty)
    (_hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv ordPty = .ok targetTy)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer (.Signed .I8)))) :
    let i8v := (@GlobalEnv.evalRelOp (BasicProvenance Unit) .Cmp ord).1
    ∃ oldAl newAl sz bytes raw_val,
      (Ty.Int IntType.I8).layout T = .ret (.Sized sz oldAl) ∧
      targetTy.layout T = .ret (.Sized sz newAl) ∧
      (Ty.Int IntType.I8).encode T i8v = .ret bytes ∧
      OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
      ((emp : IProp GF) ⊢@{IProp GF}
        val_valid T pc.env raw_val targetTy ∗
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }}) ∧
      (∀ fr Ω_out env_out σ_out,
        CharonSimInvPending sc ci TermPost extPin fr Ω_out
          [(.sym σ_out (.scalar (.Integer (.Signed .I8))), .scalar (.Integer (.Signed .I8)), i8v, .Int IntType.I8)] env_out extHook ⊢@{IProp GF}
        CharonSimInvPending sc ci TermPost extPin fr Ω_out
          [(.sym σ_out (.scalar (.Integer (.Signed .I8))), .scalar (.Integer (.Signed .I8)), raw_val, targetTy)] env_out extHook) := by
  exfalso
  simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
  have hsm : checkScalarTyMatchesSym krate sc.ctx.aliasFuel destTy = true := by
    cases hlt : unwrapPatternTy (operandTy lhsOp.erase) <;> cases hrt : unwrapPatternTy (operandTy rhsOp.erase) <;>
      simp [hlt, hrt] at hrvWf
    exact hrvWf.2.1.2
  have hd_eq := checkScalarTyMatchesSym_eq_scalar hsm hdest
  dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, RvalueLowers, checkRvalueLowers] at hrv
  rw [hd_eq] at hrv
  cases hrv

theorem ers_inst_aggregateTransmuteStruct_prepare_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {s₀ s_op : SymId} {Ω Ω_mid : SymState} {o : MiniRust.LLBC.Reg.Operand}
    {ops_tl : List MiniRust.LLBC.Reg.Operand} {τ_op τ₀ : SymTy} {fieldTys_tl : List SymTy}
    {mOp : PolyValueExpr}
    {it₀ : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
    (_fr : StackFrame (BasicMem T)) (_env₁ : SymExecEnv sc.ctx)
    (tref : MiniRust.LLBC.Reg.TypeDeclRef) (_rs : List RegionVar) (_ts : List SymTy) (_cs : List Int)
    (_trs : List SymTraitRef)
    (_v₀ : SymVal) (_mv₀ : MrValue) (_oldTy _targetTy : Ty)
    (destTy : MiniRust.LLBC.Reg.Ty) (_tyId : PolyTyId)
    (_hstab : CharonExtPinExprStable sc extHook)
    (_hbuiltin : tref.builtin = none) (_hnotOp : sc.opaqueAdts.contains tref.id = false)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) (o :: ops_tl)) destTy = true)
    (hnotNorm : ¬ (isNonNullRef ctx.krate tref.erase = false ∧ isLoweredBoxTy ctx.krate destTy.erase = false ∧
      isDynMetadataTy ctx.krate destTy.erase = false))
    (hkrate : ctx.krate = krate.erase) :
    False := by
  simp only [checkRvalAstWf, Bool.and_eq_true, Bool.not_eq_true'] at hrvWf
  obtain ⟨_, ⟨⟨⟨_, hnn⟩, hlb⟩, hdm⟩, _⟩ := hrvWf
  exact hnotNorm ⟨by rw [hkrate]; exact hnn, by rw [hkrate]; exact hlb, by rw [hkrate]; exact hdm⟩

theorem ers_inst_evalZstTailOps_lupd_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {s₀ s_mid s₁ : SymId} {Ω Ω_mid Ω' : SymState}
    {tref : MiniRust.LLBC.Reg.TypeDeclRef} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {o₀ : MiniRust.LLBC.Reg.Operand} {ops_tl : List MiniRust.LLBC.Reg.Operand}
    {v₀ : SymVal} {vs_tl : List SymVal} {τ_op τ₀ : SymTy} {τs_tl : List SymTy}
    {mOp : PolyValueExpr}
    {it₀ : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
    {it_rest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (τs_tl.map sc.ctx.carrier))}
    {destTy : MiniRust.LLBC.Reg.Ty} {tyId : PolyTyId}
    (fr : StackFrame (BasicMem T)) (env₁ : SymExecEnv sc.ctx) (mv₀ : MrValue) (oldTy : Ty)
    (Ψ_rest : (SymExecEnv sc.ctx × rightProdType (τs_tl.map sc.ctx.carrier)) → IProp GF)
    (hstab : CharonExtPinExprStable sc extHook)
    (hbuiltin : tref.builtin = none) (hnotOp : sc.opaqueAdts.contains tref.id = false)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) (o₀ :: ops_tl)) destTy = true)
    (hnotNorm : ¬ (isNonNullRef ctx.krate tref.erase = false ∧ isLoweredBoxTy ctx.krate destTy.erase = false ∧
       isDynMetadataTy ctx.krate destTy.erase = false))
    (hkrate : ctx.krate = krate.erase) :
    CharonSimInvPending sc ci TermPost extPin fr Ω_mid [(v₀, τ_op, mv₀, oldTy)] env₁ extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rest env₁) Ψ_rest -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ env_out tup_rest (tail_triples : List (PendingEntry T)),
        ⌜SymEnvValsAgreeSymOn Ω' env₁ env_out ∧
          tail_triples.map Prod.fst = vs_tl ∧
          tail_triples.map (fun e => e.2.1) = τs_tl ∧
          tail_triples.length = vs_tl.length⌝ ∗
        Ψ_rest (env_out, tup_rest) ∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' ((v₀, τ_op, mv₀, oldTy) :: tail_triples) env_out extHook)) :=
  False.elim (ers_inst_aggregateTransmuteStruct_prepare_p2 fr env₁ tref rs ts cs trs v₀ mv₀ oldTy oldTy
    destTy tyId hstab hbuiltin hnotOp hrvWf hnotNorm hkrate)

theorem ers_inst_aggregateTransmuteStruct_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {o : MiniRust.LLBC.Reg.Operand} {ops_tl : List MiniRust.LLBC.Reg.Operand}
    {τ_op τ₀ : SymTy} {fieldTys_tl : List SymTy} {mOp : PolyValueExpr}
    (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
    (tref : MiniRust.LLBC.Reg.TypeDeclRef) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
    (trs : List SymTraitRef)
    (v₀ : SymVal) (vs_tl : List SymVal) (tail_triples : List (PendingEntry T))
    (mv₀ : MrValue) (oldTy targetTy : Ty)
    (destTy : MiniRust.LLBC.Reg.Ty) (tyId : PolyTyId)
    (raw_val : MrValue)
    (hstab : CharonExtPinExprStable sc extHook)
    (hbuiltin : tref.builtin = none) (hnotOp : sc.opaqueAdts.contains tref.id = false)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Aggregate (.Adt tref none none) (o :: ops_tl)) destTy = true)
    (hnotNorm : ¬ (isNonNullRef ctx.krate tref.erase = false ∧ isLoweredBoxTy ctx.krate destTy.erase = false ∧
       isDynMetadataTy ctx.krate destTy.erase = false))
    (hkrate : ctx.krate = krate.erase) :
    CharonSimInvPending sc ci TermPost extPin fr Ω' ((v₀, τ_op, mv₀, oldTy) :: tail_triples) env' extHook -∗
    val_valid T pc.env raw_val targetTy -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω'
      [(.tuple (v₀ :: vs_tl), .adt tref.id rs ts cs trs, raw_val, targetTy)] env' extHook :=
  False.elim (ers_inst_aggregateTransmuteStruct_prepare_p2 fr env' tref rs ts cs trs v₀ mv₀ oldTy targetTy
    destTy tyId hstab hbuiltin hnotOp hrvWf hnotNorm hkrate)

theorem ers_inst_unsizeArray_lowers_inv
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand}
    {v_op : SymVal} {ρ : RegionVar} {elemTy : SymTy} {len : Nat} {rk : RefKind}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.ref ρ (.array elemTy len) rk))}
    {target destTy : MiniRust.LLBC.Reg.Ty} {umeta : UnsizingMetadata} {path : List Nat}
    {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op
      v_op (.ref ρ (.array elemTy len) rk) Ω₁ it_op)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast (.Unsize target umeta path)) op) destTy = true)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) rk))
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle
      ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast (.Unsize target umeta path)) op).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval) :
    ∃ (tgtPty usizeId : PolyTyId) (pt : PtrType) (mOp : PolyValueExpr) (mLen : PolyConst) (mt : IntType),
      mRval = .BinOp (.ConstructWidePointer tgtPty false) (.UnOp .GetThinPointer mOp)
        (.Constant mLen usizeId) ∧
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty ∧
      OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp ∧
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt) ∧
      pt.metaKind = .ElementCount ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
      (∃ ps, pc.bundle.polyTypes[usizeId]? = some (.Int mt ps)) ∧
      (∀ mv_r, ConstInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mLen (.Int mt) mv_r →
        mv_r = .Constant (.Int (Int.ofNat len)) (.Int mt)) := by
  have hkrate := hwf.hkrate
  have hp8 := hwf.hPtrBytes8
  have hfromPl : ∀ (pl : MiniRust.LLBC.Reg.Place), (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧
      (SymTy.ref ρ (.array elemTy len) rk).eqUpToRegions ty_pl = true) →
      ∃ ρ' elemTy',
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel pl.ty 0).map
          (·.substRegion RegionVar.normalizeSig) = some (.ref ρ' (.array elemTy' len) rk) := by
    intro pl ⟨ty_pl, hpl, heq⟩
    obtain ⟨ρ', inner', rfl, hin⟩ := symTy_eqUpToRegions_ref_right heq
    obtain ⟨elem', rfl, _⟩ := symTy_eqUpToRegions_array_right hin
    exact ⟨ρ', elem', hpl⟩
  simp only [checkRvalAstWf] at hrvWf
  have hpl_arr : ∃ ρ' elemTy',
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (regOperandTy op) 0).map
        (·.substRegion RegionVar.normalizeSig) = some (.ref ρ' (.array elemTy' len) rk) := by
    rcases hop with ⟨n, hn⟩
    cases hn with
    | copy _ _ _ _ _ htyPl _ _ _ _ _ _ => exact hfromPl _ htyPl
    | copyStatic _ _ _ _ _ htyPl _ _ _ => exact hfromPl _ htyPl
    | copyDynStatic _ _ _ _ _ htyPl _ _ _ => exact hfromPl _ htyPl
    | move _ _ _ _ _ _ _ _ _ _ hty _ _ _ =>
      exact hfromPl _ ⟨_, hty, symTy_eqUpToRegions_refl _⟩
    | constRefGlobal _ _ _ ty _ _ _ =>
      exfalso
      simp only [Bool.and_eq_true] at hrvWf
      cases hm : (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel ty 0).map
          (·.substRegion RegionVar.normalizeSig) <;> simp [regOperandTy, hm] at hrvWf
      rename_i τ_c
      cases τ_c <;> simp at hrvWf
      rename_i inner_c _
      cases inner_c <;> simp at hrvWf
  rcases hpl_arr with ⟨ρ', elemTy', hmap_op⟩
  simp only [hmap_op, Bool.and_eq_true, decide_eq_true_eq] at hrvWf
  obtain ⟨⟨⟨⟨⟨_, _⟩, hlt_pow⟩, hop_ref⟩, humeta⟩, hdest_sl⟩ := hrvWf
  have hcan : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true := by
    rw [IntType.usizeTy, _root_.Aeneas.Std.IntType.canRepresent_unsigned_iff hp8]
    exact ⟨Int.natCast_nonneg len, by
      rw [← _root_.Aeneas.Std.int_ofNat_two_pow]; exact Int.ofNat_lt.mpr hlt_pow⟩
  cases hsrc_ty : regOperandTy op <;> rw [hsrc_ty] at hop_ref <;> try cases hop_ref
  rename_i pt_src rk_src reg_src
  cases pt_src <;> simp at hop_ref
  rename_i llbcElem_s lenConst_s
  simp only [Bool.and_eq_true, beq_iff_eq] at hop_ref
  obtain ⟨hnat_s, hk_s⟩ := hop_ref
  have hsrc_ty_er : operandTy op.erase = .Ref (.Array llbcElem_s.erase lenConst_s.erase) rk_src := by
    have := congrArg MiniRust.LLBC.Reg.Ty.erase hsrc_ty
    simpa [regOperandTy_erase, MiniRust.LLBC.Reg.Ty.erase, MiniRust.LLBC.Reg.eraseTy] using this
  cases hdst_ty : destTy <;> rw [hdst_ty] at hdest_sl <;> try cases hdest_sl
  rename_i pt_dst rk_dst reg_dst
  cases pt_dst <;> simp at hdest_sl
  rename_i llbcElem_d
  have hdst_ty_er : destTy.erase = .Ref (.Slice llbcElem_d.erase) rk_dst := by
    simp [hdst_ty, MiniRust.LLBC.Reg.Ty.erase, MiniRust.LLBC.Reg.eraseTy]
  have hnr_src : needsRawPtrWrap krate.erase (operandTy op.erase) = false := by rw [hsrc_ty_er]; rfl
  have hnr_dst : needsRawPtrWrap krate.erase destTy.erase = false := by rw [hdst_ty_er]; rfl
  have hrv' : checkRvalueLowers krate.erase ctx.ptrSize pc.bundle
      ((MiniRust.LLBC.Reg.Rvalue.UnaryOp (.Cast (.Unsize target umeta path)) op).erase) destTy.erase mRval = true := by
    rw [← hkrate]; exact hrv
  dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase, MiniRust.LLBC.Reg.CastKind.erase,
    checkRvalueLowers, checkCastLowers, checkUnsizeLeafLowers] at hrv'
  have hk_src : ∃ iv, lenConst_s.kind = .Integer iv := by
    cases hck : lenConst_s.kind <;> simp [hck] at hk_s
    exact ⟨_, rfl⟩
  have hk_len : ∀ {uLen : MiniRust.LLBC.Reg.ConstExpr},
      (constNatVal? uLen == some len && match uLen.kind with | .Integer _ => true | _ => false) = true →
      constNatVal? uLen = some len ∧ ∃ iv, uLen.kind = .Integer iv := by
    intro uLen hu
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    refine ⟨hu.1, ?_⟩
    cases hck : uLen.kind <;> simp [hck] at hu
    exact ⟨_, rfl⟩
  have hleaf_src : isLeafPtrTy krate.erase (operandTy op.erase) = true := by rw [hsrc_ty_er]; rfl
  have hleaf_dst : isLeafPtrTy krate.erase destTy.erase = true := by rw [hdst_ty_er]; rfl
  simp only [hleaf_src, hleaf_dst, Bool.true_and, hnr_dst, Bool.not_false, ↓reduceIte] at hrv'
  have mkWide : ∀ (tgtPty usizeId : PolyTyId) (mOp : PolyValueExpr) (mLen : PolyConst)
      (cLen : MiniRust.LLBC.Reg.ConstExpr),
      mRval = .BinOp (.ConstructWidePointer tgtPty false) (.UnOp .GetThinPointer mOp)
        (.Constant mLen usizeId) →
      checkTyLowers krate.erase ctx.ptrSize pc.bundle destTy.erase tgtPty = true →
      checkOperandLowers krate.erase ctx.ptrSize pc.bundle op.erase mOp = true →
      isUsizePolyTy ctx.ptrSize pc.bundle usizeId = true →
      checkConstLowers krate.erase ctx.ptrSize pc.bundle cLen.erase mLen = true →
      constNatVal? cLen = some len →
      (∃ iv, cLen.kind = .Integer iv) →
      ∃ (tgtPty' usizeId' : PolyTyId) (pt : PtrType) (mOp' : PolyValueExpr) (mLen' : PolyConst) (mt : IntType),
        mRval = .BinOp (.ConstructWidePointer tgtPty' false) (.UnOp .GetThinPointer mOp')
          (.Constant mLen' usizeId') ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty' ∧
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp' ∧
        resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty' = .ok (.Ptr pt) ∧
        pt.metaKind = .ElementCount ∧
        (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
        (∃ ps, pc.bundle.polyTypes[usizeId']? = some (.Int mt ps)) ∧
        (∀ mv_r, ConstInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mLen' (.Int mt) mv_r →
          mv_r = .Constant (.Int (Int.ofNat len)) (.Int mt)) := by
    intro tgtPty usizeId mOp mLen cLen hm_eq hty_t hop_t husize hconst_l hnat_c hk_c
    have hty_t' : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tgtPty := by rw [hkrate]; exact hty_t
    have hop_t' : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp := by rw [hkrate]; exact hop_t
    have hm_usize : ∃ ps, pc.bundle.polyTypes[usizeId]? = some (.Int (usizeIntTy ctx.ptrSize) ps) :=
      ers_isUsizePolyTy_sound husize
    have hlen_c : ∀ mv_r, ConstInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
        mLen (.Int (usizeIntTy ctx.ptrSize)) mv_r →
        mv_r = .Constant (.Int (Int.ofNat len)) (.Int (usizeIntTy ctx.ptrSize)) := by
      intro mv_r hci
      cases hci with
      | intPlain v_c it_c _ _ =>
        have hc_eq := ers_inst_poly_const_int_of_constNat (T := T) (pc := pc)
          (env := ctx.κ.monoEnv) (ptrSize := ctx.ptrSize) (bundle := pc.bundle)
          hk_c hnat_c hconst_l rfl
        subst hc_eq; rfl
      | intPatterned _ _ _ _ _ => cases (by trivial : False)
    have hres_ex : ∃ pt₀, resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt₀) := by
      have hvi' := hvi; rw [hm_eq] at hvi'
      cases hvi' with
      | binOp _ _ _ _ _ _ _ _ hlow =>
        unfold lowerBinOpExpr? at hlow; dsimp only [Bind.bind, Except.bind] at hlow
        cases hr_p : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty with
        | error _ => rw [hr_p] at hlow; cases hlow
        | ok ty_p =>
          rw [hr_p] at hlow
          cases ty_p <;> first | exact ⟨_, rfl⟩ | (dsimp only at hlow; cases hlow)
    obtain ⟨pt₀, hres_p0⟩ := hres_ex
    obtain ⟨rty, hrp_u, hr_ty0⟩ := ers_resolvePolyTy?_to_resolvePoly? hres_p0
    have hres_p : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok rty.ty := by
      rw [hr_ty0]; exact hres_p0
    have hty_d' : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle
        (.Ref (.Slice llbcElem_d.erase) rk_dst) tgtPty 64 = true := by
      rw [← hdst_ty_er]; exact hty_t
    unfold checkTyLowersAux at hty_d'
    cases hgp : pc.bundle.polyTypes[tgtPty]? with
    | none => rw [hgp] at hty_d'; simp at hty_d'
    | some def_ =>
      rw [hgp] at hty_d'; cases def_ <;> try simp at hty_d'
      · simp [vtablePointeeTraitId?] at hty_d'
      · rename_i mrk slId
        simp only [Bool.and_eq_true, vtablePointeeTraitId?, Option.isNone_none] at hty_d'
        have hsl : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle (.Slice llbcElem_d.erase) slId 63 = true := hty_d'.2
        unfold checkTyLowersAux at hsl
        cases hg_sl : pc.bundle.polyTypes[slId]? with
        | none => rw [hg_sl] at hsl; simp at hsl
        | some def_sl =>
          rw [hg_sl] at hsl; cases def_sl <;> try simp at hsl
          rename_i e_sl
          unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp_u
          simp only [hgp, bind, Except.bind] at hrp_u
          cases hrPt : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv slId true 63 with
          | error _ => simp [hrPt] at hrp_u
          | ok rPt =>
            simp only [hrPt] at hrp_u
            have hpt_sl : rPt.pointee.layout.metaKind = .ElementCount := by
              unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrPt
              simp only [hg_sl, bind, Except.bind] at hrPt
              cases hre_s : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv e_sl true 62 with
              | error _ => simp [hre_s] at hrPt
              | ok rEl =>
                simp only [hre_s] at hrPt
                cases hl_s : (Ty.Slice rEl.ty).layout? T with
                | none => simp [hl_s] at hrPt
                | some lay_s =>
                  cases lay_s <;> simp [hl_s] at hrPt
                  cases hce : rEl.pointee.unsafe_cells <;> simp [hce] at hrPt
                  simp only [Except.ok.injEq] at hrPt
                  have hlay_eq : rPt.pointee.layout = lay_s := by rw [← hrPt]
                  have hlay_sl : ∃ sz_s al_s, lay_s = .Slice sz_s al_s := by
                    cases lay_s <;> try (exfalso; simp at hl_s)
                    · exact ⟨_, _, rfl⟩
                    · exfalso
                      unfold Ty.layout? Ty.layout at hl_s
                      cases hr_el : rEl.ty.layout? T <;> simp [hr_el] at hl_s
                  rcases hlay_sl with ⟨sz_s, al_s, rfl⟩
                  rw [hlay_eq]; rfl
            have hr_ty_eq : rty.ty = .Ptr (.Ref mrk rPt.pointee) := by
              unfold scalarResolved? at hrp_u
              cases hl_r : (Ty.Ptr (.Ref mrk rPt.pointee)).layout? T <;> simp [hl_r] at hrp_u
              have := congrArg ResolvedTy.ty hrp_u; exact this.symm
            exact ⟨tgtPty, usizeId, .Ref mrk rPt.pointee, mOp, mLen, usizeIntTy ctx.ptrSize,
              hm_eq, hty_t', hop_t', by rw [hres_p, hr_ty_eq], hpt_sl, hcan, hm_usize, hlen_c⟩
  cases umeta with
  | VTableUpcast _ => cases humeta
  | VTable _ _ => cases humeta
  | Length uLen =>
    obtain ⟨hnat_u, hk_u⟩ := hk_len humeta
    dsimp only [MiniRust.LLBC.Reg.UnsizingMetadata.erase] at hrv'
    cases mRval with
    | BinOp pop thin metaVal =>
      cases pop with
      | ConstructWidePointer tgtPty fromUser =>
        cases fromUser <;> simp only [Bool.and_eq_true] at hrv'
        obtain ⟨_, ⟨⟨⟨hty_t, hthin⟩, hmeta⟩, _⟩⟩ := hrv'
        cases thin with
        | UnOp u inner =>
          cases u with
          | GetThinPointer =>
            simp only [hnr_src, Bool.not_false, ↓reduceIte] at hthin
            cases metaVal with
            | Constant mLen usizeId =>
              simp only [Bool.and_eq_true] at hmeta
              exact mkWide tgtPty usizeId inner mLen uLen rfl hty_t hthin hmeta.1 hmeta.2 hnat_u hk_u
            | _ => cases hmeta
          | _ => cases hthin
        | _ => cases hthin
      | _ => cases hrv'
    | _ => cases hrv'
  | UnsizeClause _ | CoerceUnsizedClause _ | Unknown =>
    dsimp only [MiniRust.LLBC.Reg.UnsizingMetadata.erase] at hrv'
    cases mRval with
    | BinOp pop thin metaVal =>
      cases pop with
      | ConstructWidePointer tgtPty fromUser =>
        cases fromUser <;> simp only [Bool.and_eq_true] at hrv'
        obtain ⟨_, ⟨⟨⟨hty_t, hthin⟩, hmeta⟩, _⟩⟩ := hrv'
        cases thin with
        | UnOp u inner =>
          cases u with
          | GetThinPointer =>
            simp only [hnr_src, Bool.not_false, ↓reduceIte] at hthin
            cases metaVal with
            | Constant mLen usizeId =>
              rw [hsrc_ty_er] at hmeta
              dsimp only [derefPointeeTy?] at hmeta
              simp only [Bool.and_eq_true] at hmeta
              exact mkWide tgtPty usizeId inner mLen lenConst_s rfl hty_t hthin hmeta.1 hmeta.2 hnat_s hk_src
            | _ => rw [hsrc_ty_er] at hmeta; simp [derefPointeeTy?] at hmeta
          | _ => cases hthin
        | _ => cases hthin
      | _ => cases hrv'
    | _ => cases hrv'

theorem ers_inst_discriminantConcrete_nonEnum_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hcompat : CrateBundleCompat krate.erase sc.opaqueAdts ctx.ptrSize pc.bundle)
    {ptId : PolyTyId} {mPt : Ty}
    (pl : MiniRust.LLBC.Reg.Place) (destTy : MiniRust.LLBC.Reg.Ty)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt)
    (hnotEnum : ∀ variants dt d_m sz al, mPt ≠ .Enum variants dt d_m sz al) :
    False := by
  have hkrate := hwf.hkrate
  simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
  obtain ⟨_, hpl_d⟩ := hrvWf
  cases hpl_ty : pl.ty with
  | Adt ref =>
    rw [hpl_ty] at hpl_d hty
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpl_d
    obtain ⟨⟨⟨⟨hnn, hdm⟩, hbx⟩, hstr⟩, hrest⟩ := hpl_d
    cases hmap : (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt ref) 0).map
        (·.substRegion RegionVar.normalizeSig) with
    | none => rw [hmap] at hrest; cases hrest
    | some τ_pl =>
      rw [hmap] at hrest
      cases τ_pl with
      | adt tid rs ts cs trs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨rfl, htd_m⟩ := hrest
        cases htd_g : (krate.typeDecls[ref.id]?).join with
        | none => rw [htd_g] at htd_m; cases htd_m
        | some td =>
          rw [htd_g] at htd_m
          have htd_er : _root_.MiniRust.LLBC.getTypeDecl? krate.erase ref.id = some td.erase := by
            rw [ers_reg_getTypeDecl?_erase, htd_g]; rfl
          cases hkind : td.kind with
          | Enum vs =>
            cases vs with
            | nil => rw [hkind] at htd_m; cases htd_m
            | cons v0 vs' =>
              have hnn_d : isNonNullRef krate.erase ref.erase = false := hnn
              have hdm_d : isDynMetadataTy krate.erase (.Adt ref.erase) = false := by
                simpa [isDynMetadataTy] using hdm
              have hlb_d : isLoweredBoxTy krate.erase (.Adt ref.erase) = false := by
                have h1 : (ref.erase.builtin == some .Box ||
                    ((_root_.MiniRust.LLBC.getTypeDecl? krate.erase ref.erase.id).map isBoxTypeDecl |>.getD false)) = false := by
                  simpa [MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, htd_g] using hbx
                simp only [isLoweredBoxTy, h1, Bool.false_and]
              have hnotStr : ref.erase.builtin ≠ some .Str := by
                dsimp only [MiniRust.LLBC.Reg.TypeDeclRef.erase]; intro hs; simp [hs] at hstr
              obtain ⟨tArgs, cArgs, trArgs, hget_p⟩ :=
                ers_inst_tyLowers_adt_def hnn_d hlb_d hdm_d hnotStr hty hkrate
              have htd_id : td.erase.id = ref.id := by
                obtain ⟨_, hk⟩ := ers_getTypeDecl?_some_lt htd_er
                exact hcompat.typeDecl_id_eq ref.id td.erase hk
              obtain ⟨rRes, hrp, hm_r⟩ := ers_resolvePolyTy?_to_resolvePoly? hres
              subst hm_r
              cases hadt_find : findAdt? pc.bundle ref.id with
              | error _ =>
                unfold MiniRust.Poly.resolvePoly? getPolyTy? at hrp
                simp only [hget_p, hadt_find, bind, Except.bind, pure, Except.pure] at hrp
                cases hrp
              | ok adt =>
                have hnbox_er : td.erase.isBox = false := by
                  have h1 : (((krate.typeDecls[ref.id]?).join).map (fun td => isBoxTypeDecl td.erase) |>.getD false) = false := by
                    simpa using (Bool.or_eq_false_iff.mp hbx).2
                  simpa [htd_g, isBoxTypeDecl, MiniRust.LLBC.TypeDecl.isBox] using h1
                have hnbox : td.isBox = false := by
                  simpa [MiniRust.LLBC.TypeDecl.isBox, MiniRust.LLBC.Reg.TypeDecl.isBox, MiniRust.LLBC.Reg.TypeDecl.erase] using hnbox_er
                have hnum_er : td.erase.generics.numTypes = td.generics.numTypes := by
                  simp [MiniRust.LLBC.Reg.TypeDecl.erase, MiniRust.LLBC.Reg.GenericParams.erase,
                    MiniRust.LLBC.GenericParams.numTypes, MiniRust.LLBC.Reg.GenericParams.numTypes]
                have hnb_d : (td.erase.isBox && decide (0 < td.erase.generics.numTypes)) = false := by simp [hnbox_er]
                have hnnn_d : ((isNonNullTypeDecl td.erase || isDynMetadataTypeDecl td.erase) &&
                    decide (0 < td.erase.generics.numTypes)) = false := by
                  rw [hnum_er]
                  by_cases hnt0 : 0 < td.generics.numTypes
                  · have hhead : ref.erase.generics.types.head?.isSome = true := by
                      have henum_s := htd_m
                      unfold enumVariantFieldSymTys? at henum_s
                      rw [htd_g] at henum_s
                      have hlen_g : ts.length = td.generics.numTypes := by
                        simp only [Option.isSome] at henum_s
                        cases hst : (rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                            cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses) <;>
                          simp [hst, bind, Option.bind] at henum_s
                        by_contra hne; simp [hne] at hst
                      simp only [Option.map_eq_some_iff] at hmap
                      rcases hmap with ⟨τ₀, hof, hsub⟩
                      obtain ⟨_, ts₀, _, rfl, _, hmap_ts⟩ := substRegion_eq_adt hsub
                      have hbt_tup : (match ref.builtin with | some (.Tuple _) => true | _ => false) = false := by
                        cases hb : ref.builtin <;> try rfl
                        simp only [hb] at hof; simp at hof
                      have hbt_str : (ref.builtin == some .Str) = false := by
                        cases hb : ref.builtin <;> try rfl
                        simp [hb] at hstr
                      have hbx_f : (ref.builtin == some .Box ||
                          ((krate.typeDecls[ref.id]?).join.map (fun td => td.itemMeta.langItem == some "OwnedBox")).getD false) = false := by
                        have hbox_op := (Bool.or_eq_false_iff.mp hbx).1
                        have hbx_td : (td.itemMeta.langItem == some "OwnedBox") = false := by
                          simpa [MiniRust.LLBC.Reg.TypeDecl.isBox] using hnbox
                        simp [htd_g, hbx_td, show (ref.builtin == some .Box) = false from hbox_op]
                      unfold SymTy.ofLLBCTy? at hof
                      simp only [hbt_tup, Bool.false_eq_true, ↓reduceIte, hbt_str, hbx_f] at hof
                      simp only [htd_g, Option.map_some, hkind, bind, Option.bind, pure, Option.pure] at hof
                      cases hm_t : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel ref.generics.types 0 <;>
                        simp [hm_t] at hof
                      rename_i ts_l
                      cases hm_c : mapMOption constIntVal? ref.generics.constGenerics <;> simp [hm_c] at hof
                      cases hm_tr : SymTraitRef.ofLLBCTraitRefList? krate sc.ctx.aliasFuel ref.generics.traitRefs 0 <;>
                        simp [hm_tr] at hof
                      rcases hof with ⟨_, _, hts_eq, _, _⟩
                      have hl_ts : ref.generics.types.length = ts.length := by
                        have h1 := SymTy.ofLLBCTyList?_length hm_t
                        have h2 : ts_l.length = ts.length := by
                          have := congrArg List.length hmap_ts; simp only [List.length_map] at this
                          rw [← this, hts_eq]
                        exact h1.trans h2
                      rw [hlen_g] at hl_ts
                      cases hgt : ref.generics.types with
                      | nil => simp [hgt] at hl_ts; omega
                      | cons _ _ =>
                        simp [MiniRust.LLBC.Reg.TypeDeclRef.erase, MiniRust.LLBC.Reg.GenericArgs.erase, hgt]
                    have h1 : isNonNullTypeDecl td.erase = false := by
                      by_contra h1t
                      have : isNonNullRef krate.erase ref.erase = true := by
                        simp [isNonNullRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, h1t, hhead]
                      rw [this] at hnn_d; cases hnn_d
                    have h2 : isDynMetadataTypeDecl td.erase = false := by
                      by_contra h2t
                      have : isDynMetadataTy krate.erase (.Adt ref.erase) = true := by
                        simp [isDynMetadataTy, isDynMetadataRef, MiniRust.LLBC.Reg.TypeDeclRef.erase, htd_er, h2t, hhead]
                      rw [this] at hdm_d; cases hdm_d
                    simp [h1, h2]
                  · simp [hnt0]
                have hkind_er : td.erase.kind = .Enum (v0.erase :: vs'.map MiniRust.LLBC.Reg.VariantDecl.erase) := by
                  simp [MiniRust.LLBC.Reg.TypeDecl.erase, MiniRust.LLBC.Reg.TypeDeclKind.erase, hkind]
                obtain ⟨hnbox_a, _, _, pvs, hkind_a, _⟩ :=
                  hcompat.enum_compat td.erase (v0.erase :: vs'.map MiniRust.LLBC.Reg.VariantDecl.erase) adt
                    (htd_id.symm ▸ htd_er) hnb_d hnnn_d hkind_er
                    (htd_id.symm ▸ hadt_find)
                have hres' : ctx.κ.resolvePoly? ptId false (63 + 1) = .ok rRes := hrp
                obtain ⟨_, _, _, _, vmap, dt, d_m, sz, al, _, _, he_eq, _⟩ :=
                  ctx.κ.resolvePoly?_enum_inv (getPolyTy?_of_getElem? hget_p) hadt_find hnbox_a hkind_a hres'
                exact hnotEnum vmap dt d_m sz al he_eq
          | _ => rw [hkind] at htd_m; cases htd_m
      | _ => rw [hmap] at hrest; cases hrest
  | _ => rw [hpl_ty] at hpl_d; cases hpl_d

theorem ers_inst_discriminantSym_nonEnum_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hcompat : CrateBundleCompat krate.erase sc.opaqueAdts ctx.ptrSize pc.bundle)
    {ptId : PolyTyId} {mPt : Ty}
    (pl : MiniRust.LLBC.Reg.Place) (destTy : MiniRust.LLBC.Reg.Ty)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt)
    (hnotEnum : ∀ variants dt d_m sz al, mPt ≠ .Enum variants dt d_m sz al) :
    False :=
  ers_inst_discriminantConcrete_nonEnum_p2 hwf hcompat pl destTy hrvWf hty hres hnotEnum

/-- Computable check that `krate.typeDecls` contains no `TypeDeclKind.Alias` declarations
    (true for every showcase crate after Charon type-alias expansion). -/
def checkNoAliasDecls (krate : MiniRust.LLBC.Reg.Crate) : Bool :=
  (List.range krate.typeDecls.size).all fun i =>
    match krate.typeDecls[i]? with
    | some (some td) => !(td.kind matches .Alias _)
    | _ => true

def NoAliasDecls (krate : MiniRust.LLBC.Reg.Crate) : Prop :=
  ∀ (id : TypeDeclId) (td : MiniRust.LLBC.Reg.TypeDecl) (inner : MiniRust.LLBC.Reg.Ty),
    (krate.typeDecls[id]?).join = some td → td.kind ≠ .Alias inner

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem noAliasDecls_of_check {krate : MiniRust.LLBC.Reg.Crate}
    (h : checkNoAliasDecls krate = true) : NoAliasDecls krate := by
  intro id td inner hget hkind
  have hlt : id < krate.typeDecls.size := by
    by_contra hnl
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hnl)] at hget; simp at hget
  have hmem := (List.all_eq_true.mp h) id (List.mem_range.mpr hlt)
  cases hk : krate.typeDecls[id]? with
  | none => rw [hk] at hget; simp at hget
  | some opt =>
    cases opt with
    | none => rw [hk] at hget; simp at hget
    | some td' =>
      rw [hk] at hget; simp only [Option.join_some, Option.some.injEq] at hget; subst hget
      rw [hk] at hmem; dsimp only at hmem; rw [hkind] at hmem; simp at hmem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
mutual
  private theorem ers_ofLLBCTy?_eq_16_ty (krate : MiniRust.LLBC.Reg.Crate) (hno : NoAliasDecls krate)
      (af : Nat) (ty : MiniRust.LLBC.Reg.Ty) (d : Nat) :
      SymTy.ofLLBCTy? krate af ty d = SymTy.ofLLBCTy? krate 16 ty d := by
    cases ty with
    | Scalar _ | Never | TypeVar _ | DynTrait _ _ _ _ | PtrMetadata _ | Error _ =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def]
    | Array elem len =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def, ers_ofLLBCTy?_eq_16_ty krate hno af elem d]
    | Slice elem =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def, ers_ofLLBCTy?_eq_16_ty krate hno af elem d]
    | Ref pointee _ _ =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def, ers_ofLLBCTy?_eq_16_ty krate hno af pointee d]
    | RawPtr pointee _ =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def, ers_ofLLBCTy?_eq_16_ty krate hno af pointee d]
    | FnDef _ => rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def]
    | Pattern base pat =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def, ers_ofLLBCTy?_eq_16_ty krate hno af base d]
    | FnPtr abi req_ty var ins output? br ols =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def]
      dsimp only
      rw [ers_ofLLBCTyList?_eq_16 krate hno af ins (if br > 0 then d + 1 else d),
          ers_ofLLBCOptTy?_eq_16 krate hno af output? (if br > 0 then d + 1 else d)]
    | TraitType tr assocId cs =>
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def,
          ers_ofLLBCTraitRef?_eq_16 krate hno af tr d]
    | Adt tref =>
      rcases tref with ⟨id, ⟨ts, cs, trs, rs⟩, b⟩
      rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTy?.eq_def]
      dsimp only
      split
      · rw [ers_ofLLBCTyList?_eq_16 krate hno af ts d]
      · split
        · rfl
        · split
          · cases ts with
            | nil => rfl
            | cons pt _ => rw [ers_ofLLBCTy?_eq_16_ty krate hno af pt d]
          · cases htd : (krate.typeDecls[id]?).join with
            | none =>
              simp only [Option.map_none]
              rw [ers_ofLLBCTyList?_eq_16 krate hno af ts d,
                  ers_ofLLBCTraitRefList?_eq_16 krate hno af trs d]
            | some td =>
              simp only [Option.map_some]
              cases hkind : td.kind with
              | Alias inner => exact absurd hkind (hno id td inner htd)
              | Struct _ | Enum _ | Union _ | Opaque | Error _ =>
                dsimp only
                rw [ers_ofLLBCTyList?_eq_16 krate hno af ts d,
                    ers_ofLLBCTraitRefList?_eq_16 krate hno af trs d]
  termination_by sizeOf ty
  decreasing_by
    all_goals simp_wf
    all_goals try omega
    all_goals
      first
      | (cases br <;> simp_wf <;> omega)
      | (simp [MiniRust.LLBC.Reg.TypeDeclRef.mk.sizeOf_spec, MiniRust.LLBC.Reg.GenericArgs.mk.sizeOf_spec]; omega)

  private theorem ers_ofLLBCOptTy?_eq_16 (krate : MiniRust.LLBC.Reg.Crate) (hno : NoAliasDecls krate)
      (af : Nat) (opt : Option MiniRust.LLBC.Reg.Ty) (d : Nat) :
      SymTy.ofLLBCOptTy? krate af opt d = SymTy.ofLLBCOptTy? krate 16 opt d := by
    cases opt with
    | none => rfl
    | some ty =>
      rw [SymTy.ofLLBCOptTy?, SymTy.ofLLBCOptTy?]
      exact ers_ofLLBCTy?_eq_16_ty krate hno af ty d
  termination_by sizeOf opt

  private theorem ers_ofLLBCTyList?_eq_16 (krate : MiniRust.LLBC.Reg.Crate) (hno : NoAliasDecls krate)
      (af : Nat) (tys : List MiniRust.LLBC.Reg.Ty) (d : Nat) :
      SymTy.ofLLBCTyList? krate af tys d = SymTy.ofLLBCTyList? krate 16 tys d := by
    cases tys with
    | nil => rfl
    | cons t rest =>
      rw [SymTy.ofLLBCTyList?, SymTy.ofLLBCTyList?,
          ers_ofLLBCTy?_eq_16_ty krate hno af t d,
          ers_ofLLBCTyList?_eq_16 krate hno af rest d]
  termination_by sizeOf tys

  private theorem ers_ofLLBCTraitRef?_eq_16 (krate : MiniRust.LLBC.Reg.Crate) (hno : NoAliasDecls krate)
      (af : Nat) (tr : MiniRust.LLBC.Reg.TraitRef) (d : Nat) :
      SymTraitRef.ofLLBCTraitRef? krate af tr d = SymTraitRef.ofLLBCTraitRef? krate 16 tr d := by
    rcases tr with ⟨k, tid, gs⟩
    cases k with
    | Clause _ | SelfId | Dyn | Unknown _ =>
      rw [SymTraitRef.ofLLBCTraitRef?, SymTraitRef.ofLLBCTraitRef?]
    | ParentClause base cid =>
      rw [SymTraitRef.ofLLBCTraitRef?, SymTraitRef.ofLLBCTraitRef?,
          ers_ofLLBCTraitRef?_eq_16 krate hno af base d]
    | ItemClause base aid cid _ =>
      rw [SymTraitRef.ofLLBCTraitRef?, SymTraitRef.ofLLBCTraitRef?,
          ers_ofLLBCTraitRef?_eq_16 krate hno af base d]
    | TraitImpl impl =>
      rcases impl with ⟨id, ⟨ts, cs, trs, rs⟩⟩
      rw [SymTraitRef.ofLLBCTraitRef?, SymTraitRef.ofLLBCTraitRef?]
      dsimp only
      rw [ers_ofLLBCTyList?_eq_16 krate hno af ts d,
          ers_ofLLBCTraitRefList?_eq_16 krate hno af trs d]
    | BuiltinOrAuto _ _ assocTypes _ =>
      rw [SymTraitRef.ofLLBCTraitRef?, SymTraitRef.ofLLBCTraitRef?,
          ers_ofLLBCAssocTyList?_eq_16 krate hno af assocTypes d]
  termination_by sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals
      first
      | omega
      | (simp [MiniRust.LLBC.Reg.TraitRefKind.TraitImpl.sizeOf_spec, MiniRust.LLBC.Reg.TraitImplRef.mk.sizeOf_spec,
          MiniRust.LLBC.Reg.GenericArgs.mk.sizeOf_spec]; omega)

  private theorem ers_ofLLBCTraitRefList?_eq_16 (krate : MiniRust.LLBC.Reg.Crate) (hno : NoAliasDecls krate)
      (af : Nat) (trs : List MiniRust.LLBC.Reg.TraitRef) (d : Nat) :
      SymTraitRef.ofLLBCTraitRefList? krate af trs d = SymTraitRef.ofLLBCTraitRefList? krate 16 trs d := by
    cases trs with
    | nil => rfl
    | cons tr rest =>
      rw [SymTraitRef.ofLLBCTraitRefList?, SymTraitRef.ofLLBCTraitRefList?,
          ers_ofLLBCTraitRef?_eq_16 krate hno af tr d,
          ers_ofLLBCTraitRefList?_eq_16 krate hno af rest d]
  termination_by sizeOf trs

  private theorem ers_ofLLBCAssocTyList?_eq_16 (krate : MiniRust.LLBC.Reg.Crate) (hno : NoAliasDecls krate)
      (af : Nat) (ats : List (AssocTypeId × MiniRust.LLBC.Reg.Ty)) (d : Nat) :
      SymTraitRef.ofLLBCAssocTyList? krate af ats d = SymTraitRef.ofLLBCAssocTyList? krate 16 ats d := by
    cases ats with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨aid, ty⟩
      rw [SymTraitRef.ofLLBCAssocTyList?, SymTraitRef.ofLLBCAssocTyList?,
          ers_ofLLBCTy?_eq_16_ty krate hno af ty d,
          ers_ofLLBCAssocTyList?_eq_16 krate hno af rest d]
  termination_by sizeOf ats
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_structAdtFields_to_structFieldSymTys
    {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {af : Nat} {fieldTys : List SymTy}
    (hno : NoAliasDecls krate)
    (h : structAdtFields? krate opaqueAdts id rs ts cs trs af = some (none, fieldTys)) :
    structFieldSymTys? krate id rs ts cs trs = some fieldTys := by
  unfold structAdtFields? at h
  simp only [bind, Option.bind, pure, Option.pure] at h
  split at h <;> try cases h
  cases htd : (krate.typeDecls[id]?).join <;> simp [htd] at h
  rename_i td
  split at h <;> try cases h
  split at h <;> try cases h
  cases hkind : td.kind <;> simp [hkind] at h
  rename_i fs
  have h16 : (fs.map (fun f : MiniRust.LLBC.Reg.FieldDecl =>
        SymTy.ofLLBCTy? krate 16 (substLLBCConstsSym cs f.ty) 0)) =
      (fs.map (fun f : MiniRust.LLBC.Reg.FieldDecl =>
        SymTy.ofLLBCTy? krate af (substLLBCConstsSym cs f.ty) 0)) := by
    apply List.map_congr_left; intro f _
    exact (ers_ofLLBCTy?_eq_16_ty krate hno af _ 0).symm
  have hmap_eq : SymTy.ofLLBCTyList? krate 16 (fs.map fun f => substLLBCConstsSym cs f.ty) 0 =
      mapMOptionLocal (fun f : MiniRust.LLBC.Reg.FieldDecl =>
        SymTy.ofLLBCTy? krate af (substLLBCConsts cs f.ty)) fs := by
    clear h
    induction fs with
    | nil => rfl
    | cons f rest ih =>
      simp only [List.map_cons, SymTy.ofLLBCTyList?, mapMOptionLocal, bind, Option.bind, pure, Option.pure]
      have hsubs : substLLBCConstsSym cs f.ty = substLLBCConsts cs f.ty := rfl
      rw [hsubs, ← ers_ofLLBCTy?_eq_16_ty krate hno af (substLLBCConsts cs f.ty) 0]
      cases hty : SymTy.ofLLBCTy? krate af (substLLBCConsts cs f.ty) 0 with
      | none => simp
      | some τ₀ => simp [ih]
  unfold structFieldSymTys?
  simp only [htd, hkind]
  cases hm : mapMOptionLocal (fun f : MiniRust.LLBC.Reg.FieldDecl =>
      SymTy.ofLLBCTy? krate af (substLLBCConsts cs f.ty)) fs with
  | none => rw [hm] at h; simp at h
  | some raw =>
    rw [hm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [hmap_eq, hm]; dsimp only; exact congrArg some h.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_enumAdtVariantFields_to_enumVariantFieldSymTys
    {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {vid : VariantId} {disc : Int}
    {af : Nat} {vd : MiniRust.LLBC.Reg.VariantDecl} {fieldTys : List SymTy}
    (hno : NoAliasDecls krate)
    (h : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid none af = some (vd, fieldTys))
    (hdisc : vd.discriminant.value = disc) :
    enumVariantFieldSymTys? krate id vid disc rs ts cs trs = some fieldTys := by
  unfold enumAdtVariantFields? at h
  simp only [bind, Option.bind, pure, Option.pure] at h
  split at h <;> try cases h
  cases htd : (krate.typeDecls[id]?).join <;> simp [htd] at h
  rename_i td
  split at h <;> try cases h
  split at h <;> try cases h
  cases hkind : td.kind <;> simp [hkind] at h
  rename_i variants
  cases hv : variants[vid]? <;> simp [hv] at h
  rename_i vd'
  have h16 : SymTy.ofLLBCTyList? krate 16
      (vd'.fields.map fun f => substLLBCConstsSym cs f.ty) 0 =
      SymTy.ofLLBCTyList? krate af
      (vd'.fields.map (semSubstLLBCConsts cs ∘ MiniRust.LLBC.Reg.FieldDecl.ty)) 0 := by
    simp only [List.map_map]
    rw [ers_ofLLBCTyList?_eq_16 krate hno af _ 0]
    congr 1; apply List.map_congr_left; intro f _; rfl
  cases hm : SymTy.ofLLBCTyList? krate af
      (vd'.fields.map (semSubstLLBCConsts cs ∘ MiniRust.LLBC.Reg.FieldDecl.ty)) 0 with
  | none => rw [hm] at h; simp at h
  | some raw =>
    rw [hm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    unfold enumVariantFieldSymTys?
    simp only [htd, hkind, hv, hdisc, beq_self_eq_true, ↓reduceIte, h16, hm]

end PureCrateCompatAndFields

end Aeneas.IrisWP
